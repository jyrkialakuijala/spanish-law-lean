#!/usr/bin/env python3
"""Fetch the two lists of acts that the BOE's open-data API offers.

  consolidated   the acts with a consolidated text, state and regional -> .cache/catalogue/consolidated.json
  summaries      the daily summary of every issue since 1 September 1960, sections I, II and III
                 -> .cache/catalogue/summaries/YYYY-MM.jsonl, one line per act

Older issues are not in the API. Resumable: a finished month is kept unless --force; the current month is always
fetched again. A day without an issue answers 404 and is counted, so that a gap cannot pass unseen. For a day on
which the API fails again and again the page of the issue on the web site is read instead. If that fails too, the day is written
to .cache/catalogue/unreadable.txt; generate_findings.py takes it into account.
"""
import argparse
import calendar
import datetime
import html
import json
import re
import sys
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boe import AGENT, CATALOGUE, request  # noqa: E402

FIRST = datetime.date(1960, 9, 1)
PAGE = 5000
UNREADABLE = CATALOGUE / "unreadable.txt"
FAILED: list[str] = []


def consolidated() -> None:
    acts, offset = {}, 0
    while True:
        body = request(f"legislacion-consolidada?limit={PAGE}&offset={offset}", "application/json")
        page = json.loads(body)["data"] if body else []
        acts |= {a["identificador"]: a for a in page}
        if len(page) < PAGE:
            break
        offset += PAGE
    CATALOGUE.mkdir(parents=True, exist_ok=True)
    (CATALOGUE / "consolidated.json").write_text(json.dumps(sorted(acts.values(), key=lambda a: a["identificador"]),
                                                             ensure_ascii=False))
    print(f"{len(acts)} consolidated acts", flush=True)


def listed(x) -> list:
    return x if isinstance(x, list) else [] if x is None else [x]


def items(section: dict) -> list[tuple[str, str, str]]:
    """(department, identifier, title) of every act of a section, however deep the summary nests it."""
    out = []

    def walk(node, department):
        for n in listed(node):
            if not isinstance(n, dict):
                continue
            if "identificador" in n and "titulo" in n:
                out.append((department, n["identificador"], n["titulo"]))
                continue
            for key, value in n.items():
                if isinstance(value, (dict, list)):
                    walk(value, n.get("nombre", "") if key != "epigrafe" and "epigrafe" in n else
                         department or n.get("nombre", ""))
    for d in listed(section.get("departamento")):
        walk({k: v for k, v in d.items() if k in ("epigrafe", "item", "texto")}, d.get("nombre", ""))
    walk({k: v for k, v in section.items() if k == "item"}, "")
    return out


def page_items(date: datetime.date, page: str) -> list[dict]:
    """The acts of the page that the web site shows for a day; the headings carry section and department."""
    out, section, department = [], "", ""
    for m in re.finditer(r'<h3 id="sec\d*([1-5T][A-Z]?)">|<h4>(.*?)</h4>|<li class="dispo">\s*<p>(.*?)</p>(.*?)</ul>', page, re.S):
        if m[1] is not None:  # after the number of the issue, the code of the API: 1, 2A, 2B, 3 …
            section, department = m[1], ""
        elif m[2] is not None:
            department = html.unescape(m[2]).strip()
        elif section and section[0] in "123T" and (found := re.search(r"BOE-[A-Z]-\d{4}-\d+", m[4])):
            out.append({"date": f"{date:%Y%m%d}", "section": section, "department": department, "id": found[0],
                        "title": " ".join(html.unescape(re.sub(r"<[^>]+>", "", m[3])).split())})
    return out


def day_from_page(date: datetime.date) -> list[dict]:
    req = urllib.request.Request(f"https://www.boe.es/boe/dias/{date:%Y/%m/%d}/", headers={"User-Agent": AGENT})
    with urllib.request.urlopen(req, timeout=180) as r:
        return page_items(date, r.read().decode("utf-8", "replace"))


def day(date: datetime.date) -> list[dict] | None:
    try:
        body = request(f"boe/sumario/{date:%Y%m%d}", "application/json", tries=3)
    except urllib.error.HTTPError as e:
        # A failure of one day; an outage or a refusal of the whole service stops the program instead.
        if e.code != 500:
            raise
        try:
            if rows := day_from_page(date):
                print(f"{date}: read from the web page, HTTP {e.code} from the API", flush=True)
                return rows
        except OSError:
            pass
        FAILED.append(f"{date:%Y%m%d}")
        if len(FAILED) > 20:
            raise
        print(f"{date}: the server cannot give this summary (HTTP {e.code})", flush=True)
        return []
    if body is None:
        return None
    out = []
    for issue in listed(json.loads(body)["data"]["sumario"].get("diario")):
        for section in listed(issue.get("seccion")):
            if section["codigo"][0] in "123T":
                out += [{"date": f"{date:%Y%m%d}", "section": section["codigo"], "department": d, "id": i, "title": t}
                        for d, i, t in items(section)]
    return out


def summaries(force: bool) -> None:
    out = CATALOGUE / "summaries"
    out.mkdir(parents=True, exist_ok=True)
    today = datetime.date.today()
    months = [(y, m) for y in range(FIRST.year, today.year + 1) for m in range(1, 13)
              if (FIRST.year, FIRST.month) <= (y, m) <= (today.year, today.month)]
    todo = [(y, m) for y, m in months if force or (y, m) == (today.year, today.month)
            or not (out / f"{y}-{m:02}.jsonl").exists()]
    start = last = time.time()
    acts = 0
    with ThreadPoolExecutor(2) as pool:
        for i, (y, m) in enumerate(todo, 1):
            days = [datetime.date(y, m, d) for d in range(1, calendar.monthrange(y, m)[1] + 1)]
            answers = list(pool.map(day, [d for d in days if FIRST <= d <= today]))
            rows = [r for a in answers for r in a or []]
            none = sum(a is None for a in answers)
            if len(answers) - none < 15 and len(answers) > 27:
                print(f"{y}-{m:02}: only {len(answers) - none} issues", flush=True)
            tmp = out / f"{y}-{m:02}.tmp"
            tmp.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows))
            tmp.rename(out / f"{y}-{m:02}.jsonl")
            month = f"{y}{m:02}"
            known = UNREADABLE.read_text().split() if UNREADABLE.exists() else []
            days_failed = sorted({d for d in known if d[:6] != month} | {d for d in FAILED if d[:6] == month})
            UNREADABLE.write_text("".join(d + "\n" for d in days_failed))
            acts += len(rows)
            if time.time() - last > 60 or i == len(todo):
                last = time.time()
                spent = last - start
                print(f"{i}/{len(todo)} months (to {y}-{m:02}), {acts} acts, {spent:.0f} s, about "
                      f"{spent / i * (len(todo) - i):.0f} s left", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", choices=["consolidated", "summaries"])
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()
    if args.what == "consolidated":
        consolidated()
    else:
        summaries(args.force)


if __name__ == "__main__":
    main()
