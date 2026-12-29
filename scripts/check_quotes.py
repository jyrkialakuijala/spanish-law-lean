#!/usr/bin/env python3
"""Check every quotation in the Lean modules against the official text.

In a Lean comment a citation tag names the act and article, and the quotations «…» after it, up to the
next tag, must be in that article:

    [CC art. 1255] «Los contratantes pueden establecer los pactos, cláusulas y condiciones que tengan por conveniente»

An older wording, which still governs older facts, is cited with a day on which it was in force:

    [L:2006:35@2025-12-31 art. 23] «…»

Acts are named as in article.py. Quotation marks inside a quotation are written “…”. «[…]» inside a quotation stands
for words left out. A number that exists more than once in an act (a decree and the regulation annexed to it) is
matched in any of them. The cited articles are kept in sources/acts/, so the check needs no network and no cache.

  check_quotes.py            check
  check_quotes.py --cache    check against the cache and write nothing
  check_quotes.py --update   first write the cited articles to sources/acts/ from the cache
"""
import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from article import identifier, matches  # noqa: E402
from boe import ROOT, TODAY, articles, load, metadata  # noqa: E402

ACTS = ROOT / "sources" / "acts"
ACT = r"(?:[A-Z]+:\d{4}:\d+|CE|CC|CCOM|LECRIM|LEC|LH|[A-Z]{3,5}-[A-Za-z]-\d{4}-\d+)"
DAY = r"(?:@\d{4}-\d{2}-\d{2})"
TAG = re.compile(rf"\[({ACT}{DAY}?) art\. ([\w.-]+(?:, [\w.-]+)*)\]")
QUOTE = re.compile(r"«([^»]*)»")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def normal(text: str) -> str:
    text = text.replace("⟦", "").replace("⟧", "").replace("’", "'").replace("‘", "'")
    text = re.sub("[«»“”„]", '"', text)
    return re.sub(r"\s+", " ", text).strip()


def citations():
    """(file, line, act, [articles], [quotes]) for every tag."""
    for path in sorted((ROOT / "SpanishLaw").rglob("*.lean")):
        if "Catalogue" in path.parts:
            continue
        source = path.read_text(encoding="utf-8")
        for comment in COMMENT.finditer(source):
            text = comment.group()
            tags = list(TAG.finditer(text))
            first = tags[0].start() if tags else len(text)
            for q in QUOTE.finditer(text[:first]):
                line = source.count("\n", 0, comment.start() + q.start()) + 1
                yield path, line, None, [], [q.group(1)]
            for i, tag in enumerate(tags):
                end = tags[i + 1].start() if i + 1 < len(tags) else len(text)
                line = source.count("\n", 0, comment.start() + tag.start()) + 1
                yield path, line, tag.group(1), tag.group(2).split(", "), QUOTE.findall(text[tag.end():end])


def dated(act: str) -> tuple[str, str]:
    """«L:2006:35@2025-12-31» -> the act and the day whose wording is meant; without a day, today."""
    name, _, day = act.partition("@")
    return name, day or TODAY


def filename(act: str) -> Path:
    return ACTS / (act.replace(":", "_").replace("/", "-") + ".txt")


def update(cited: dict[str, set[str]]) -> None:
    ACTS.mkdir(parents=True, exist_ok=True)
    for act, wanted in sorted(cited.items()):
        name, day = dated(act)
        data = load(identifier(name))
        meta = metadata(data)
        over = [k for k in ("estatus_derogacion", "estatus_anulacion", "vigencia_agotada") if meta.get(k) == "S"]
        parts = [f"# {meta['identificador']} | {meta['titulo']}",
                 f"# as in force on {day}; last update of the source: {meta['fecha_actualizacion'][:8]}"
                 + (f"; NOT IN FORCE: {', '.join(over)}" if over else "")]
        for a in articles(data, day):
            if any(matches(a.label, w) for w in wanted):
                parts.append(f"\n## {a.label} | {a.heading} | from {a.start}{f' | changes {a.next}' if a.next else ''}"
                             f"{' | GONE' if a.gone else ''}\n{a.text}")
        filename(act).write_text("\n".join(parts) + "\n", encoding="utf-8")
    for old in ACTS.glob("*.txt"):
        if old not in {filename(a) for a in cited}:
            print(f"not cited any more: {old.relative_to(ROOT)}")


def usable(gone: bool, following: str, text: str, day: str) -> str:
    """The text of an article for the check; a repealed one, or one whose next version has begun by the day that is meant, is
    replaced, so that no quotation from it can pass."""
    return "NOT IN FORCE" if gone or (following and following <= day) else normal(text)


def stored(act: str) -> list[tuple[str, str]]:
    """(label, text) of the kept articles."""
    path = filename(act)
    if not path.exists():
        return []
    out = []
    for block in path.read_text(encoding="utf-8").split("\n## ")[1:]:
        head, _, body = block.partition("\n")
        later = re.search(r" \| changes (\d{4}-\d\d-\d\d)", head)
        out.append((head.split(" | ")[0], usable(head.endswith("| GONE"), later[1] if later else "", f"{head.split(' | ')[1]} {body}", dated(act)[1])))
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--only", help="report only on files whose path contains this")
    ap.add_argument("--cache", action="store_true", help="read the articles from the cache, not sources/acts/")
    args = ap.parse_args()
    found = list(citations())
    if args.update:
        cited: dict[str, set[str]] = {}
        for _, _, act, arts, _ in found:
            if act:
                cited.setdefault(act, set()).update(arts)
        update(cited)
    texts: dict[str, list[tuple[str, str]]] = {}
    errors = quotes = 0
    for path, line, act, arts, qs in found:
        if args.only and args.only not in str(path):
            continue
        where = f"{path.relative_to(ROOT)}:{line}"
        if act is None:
            print(f"{where}: quotation without a citation tag before it: «{qs[0][:60]}»")
            errors += 1
            continue
        if act not in texts:
            name, day = dated(act)
            texts[act] = stored(act) if not args.cache else [
                (a.label, usable(a.gone, "", f"{a.heading} {a.text}", day)) for a in articles(load(identifier(name)), day)]
        bodies = []
        for art in arts:
            hit = [body for label, body in texts[act] if matches(label, art)]
            if not hit:
                print(f"{where}: {act} art. {art} is not in sources/acts/ (run with --update)")
                errors += 1
            if hit and set(hit) == {"NOT IN FORCE"}:  # an old article and its successor can share a number
                print(f"{where}: {act} art. {art} is no longer in force in this wording")
                errors += 1
            bodies += hit
        for q in qs:
            quotes += 1
            pieces = [normal(p) for p in q.split("[…]")]
            if not any(re.search(".*?".join(map(re.escape, pieces)), b) for b in bodies):
                print(f"{where}: not in {act} art. {', '.join(arts)}: «{normal(q)[:90]}»")
                errors += 1
    print(f"{quotes} quotations, {len({(a, x) for _, _, a, xs, _ in found for x in xs})} articles, "
          f"{len({a for _, _, a, _, _ in found if a})} acts, {errors} errors")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
