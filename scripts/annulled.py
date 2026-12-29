#!/usr/bin/env python3
"""List cited articles that a court has wholly or partly annulled, where the module does not speak of it.

The BOE goes on printing annulled words. Sometimes it sets them in emphasis (⟦…⟧ in our texts), sometimes only a note tells, so
the marks are no guide: every hit has to be read. The module must say in a comment what the judgment did; a word with
«annul», «unconstitutional» or «court» and the name of the article within 40 lines silences the hit.

  annulled.py [--only PART]     needs the cache of texts
"""
import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from article import identifier, matches  # noqa: E402
from boe import ROOT, articles, load  # noqa: E402
from check_quotes import citations  # noqa: E402

# A judgment, not the renumbering or repeal by the legislator.
JUDGMENT = re.compile(r"(Se declaran? |[Dd]eclarad[ao]s? )[^.]{0,200}?(inconstitucional|nul)[^.]{0,250}", re.S)
KNOWN = re.compile(r"annul|unconstitutional|constitutional court|supreme court", re.I)
LINES_AROUND = 40


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", default="")
    args = ap.parse_args()
    cache: dict[str, list[tuple[str, list[str]]]] = {}
    hits: dict[tuple[str, str, str], tuple[int, list[str]]] = {}
    for path, line, act, arts, _ in citations():
        if act is None or "@" in act or args.only not in str(path):
            continue
        if act not in cache:
            cache[act] = [(a.label, [m[0] for m in JUDGMENT.finditer(a.notes)]) for a in articles(load(identifier(act)))]
        source = path.read_text(encoding="utf-8").splitlines()
        if KNOWN.search("\n".join(source[max(0, line - LINES_AROUND):line + LINES_AROUND])):
            continue
        for label, judgments in cache[act]:
            if judgments and any(matches(label, a) for a in arts):
                hits.setdefault((str(path.relative_to(ROOT)), act, label), (line, judgments))
    for (path, act, label), (line, judgments) in sorted(hits.items()):
        print(f"{path}:{line}: {act} art. {label}: " + " | ".join(" ".join(j.split())[:230] for j in judgments[:3]))
    print(f"{len(hits)} articles to look at")
    sys.exit(1 if hits else 0)


if __name__ == "__main__":
    main()
