#!/usr/bin/env python3
"""Print articles of a consolidated act as in force, from the cache (a missing act is fetched).

  article.py ACT [ARTICLE ...]     ACT is KIND:YEAR:NUMBER, e.g. L:1994:29 (Ley 29/1994), LO:1995:10, RD:2007:1720
  article.py ACT --list            labels and headings only
  article.py ACT --grep REGEX      labels of the articles whose text matches
  article.py ACT 9 --on 2026-06-01 as in force on another day
  article.py --find WORDS          acts whose title contains all the words

Kinds: L Ley, LO Ley Orgánica, RDLEG Real Decreto Legislativo, RDL Real Decreto-ley, RD Real Decreto, D Decreto.
Names of their own: CE Constitution, CC Civil Code, CCOM Commercial Code, LECRIM criminal procedure, LH mortgage act, LEC civil procedure act.
Any other act (regional law, orders, circulars): its BOE identifier, e.g. BOE-A-2015-11430.
ARTICLE is the number as printed («1255», «20-bis»), or da-, dt-, dd-, df- for the additional, transitional,
derogatory and final provisions with their number: da-1, dt-22, dd-unica. A regulation annexed to
the decree that approves it can have the same numbers as the decree: every article with the number is shown.
"""
import argparse
import re
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boe import IDENTIFIER, TODAY, articles, consolidated, load, metadata, slug  # noqa: E402

KINDS = {"L": "Ley", "LO": "Ley Orgánica", "RDLEG": "Real Decreto Legislativo", "RDL": "Real Decreto-ley",
         "RD": "Real Decreto", "D": "Decreto"}
NAMED = {"CE": "BOE-A-1978-31229", "CC": "BOE-A-1889-4763", "CCOM": "BOE-A-1885-6627", "LECRIM": "BOE-A-1882-6036",
         "LH": "BOE-A-1946-2453", "LEC": "BOE-A-2000-323"}


@lru_cache(None)
def index() -> dict[str, list[str]]:
    """KIND:YEAR:NUMBER -> identifiers; acts of the state only, since every region numbers its own laws."""
    codes = {v: k for k, v in KINDS.items()}
    out: dict[str, list[str]] = {}
    for a in consolidated():
        kind = codes.get(a["rango"]["texto"])
        m = re.fullmatch(r"(\d+)/(\d{4})", a.get("numero_oficial") or "")
        if kind and m and a["ambito"]["codigo"] == "1":
            out.setdefault(f"{kind}:{m[2]}:{m[1]}", []).append(a["identificador"])
    return out


def identifier(act: str) -> str:
    if IDENTIFIER.fullmatch(act):
        return act
    if act in NAMED:
        return NAMED[act]
    hits = index().get(act.upper(), [])
    if len(hits) != 1:
        sys.exit(f"{act}: {'not among the consolidated acts' if not hits else 'several acts: ' + ', '.join(hits)}")
    return hits[0]


def matches(label: str, wanted: str) -> bool:
    return label == wanted.lower().replace(".", "")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("act", nargs="?")
    ap.add_argument("article", nargs="*")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--grep")
    ap.add_argument("--on", default=TODAY)
    ap.add_argument("--find", nargs="+")
    ap.add_argument("--no-notes", action="store_true")
    args = ap.parse_args()
    if args.find:
        words = [slug(w) for w in args.find]
        names = {i: k for k, ids in index().items() for i in ids}
        for a in consolidated():
            if all(w in slug(a["titulo"]) for w in words):
                print(names.get(a["identificador"], a["identificador"]), "|", a["titulo"][:220],
                      "| no longer in force" if a["vigencia_agotada"] == "S" else "")
        return
    act = load(identifier(args.act))
    meta = metadata(act)
    arts = articles(act, args.on)
    over = [k for k in ("estatus_derogacion", "estatus_anulacion", "vigencia_agotada") if meta.get(k) == "S"]
    print(f"# {meta['identificador']} | {meta['titulo']} | {len(arts)} provisions{' | NOT IN FORCE: ' + ', '.join(over) if over else ''}")
    for a in arts:
        if args.list:
            print(f"{a.label} | {a.heading}{' | GONE' if a.gone else ''}{f' | changes on {a.next}' if a.next else ''}")
        elif args.grep:
            if re.search(args.grep, " ".join(a.text.split()), re.I):
                print(f"{a.label} | {a.heading}")
        elif not args.article or any(matches(a.label, w) for w in args.article):
            print(f"\n## {a.label} | {a.heading} | in force from {a.start}{f' | CHANGES ON {a.next}' if a.next else ''}"
                  f"{' | GONE' if a.gone else ''}\n{a.text}")
            if a.notes and not args.no_notes:
                print(f"---- NOTES OF THE BOE: {a.notes}")


if __name__ == "__main__":
    main()
