"""Show what the modules leave out of the law. Needs the cache.

A module says in its header which articles it goes through and which of them it leaves out, one statement a line:

    COVERS CC 1709-1739
    COVERS L:1992:12 1-31
    LEFT OUT CC 1714, 1715: powers of the agent; no rule on validity or amounts

Every article in force in a covered range must be cited in the module or left out with a reason. Every sentence with an
exception («salvo», «sin perjuicio», «excepto», …) in a cited article must be touched by a quotation, or the article be left out too
(an article may be both cited and left out: the reason then says which part is missing).

  completeness.py MODULE ...     check these modules, e.g. Civil/Agency; exit code 1 if something is passed over
  completeness.py                check all modules that say COVERS, and count the exceptions passed over in the others
"""
import collections
import functools
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_quotes  # noqa: E402
from article import identifier  # noqa: E402
from boe import ROOT, articles, load  # noqa: E402

EXCEPTION = re.compile(r"\b(salvo|excepto|a excepci[oó]n|con excepci[oó]n|exceptu[aá]|exceptúa|no obstante|sin perjuicio|a menos que|"
                       r"no ser[aá]n? (?:de )?aplica|no se aplicar[aá])", re.I)
COVERS = re.compile(rf"^\s*COVERS ({check_quotes.ACT}) (.+)$", re.M)
LEFT_OUT = re.compile(rf"^\s*LEFT OUT ({check_quotes.ACT}) ([\w., -]+?): \S", re.M)


def key(number: str) -> tuple[int, str]:
    m = re.match(r"(\d+)-?(.*)", number)
    return (int(m[1]), m[2]) if m else (0, number)


@functools.lru_cache(None)
def in_force(act: str) -> dict[str, str]:
    """Article number -> text. Numbers that occur twice (a decree and its annexed regulation) are joined."""
    out: dict[str, str] = {}
    for a in articles(load(identifier(act))):
        if not a.gone:
            out[a.label] = (out.get(a.label, "") + " " + check_quotes.normal(a.text)).strip()
    return out


def span(act: str, spec: str) -> list[str]:
    out = []
    for part in re.split(r",\s*", spec.strip()):
        ends = re.fullmatch(r"(\d+)-(\d+)", part)
        out += [n for n in in_force(act) if n[0].isdigit() and int(ends[1]) <= key(n)[0] <= int(ends[2])] if ends else [part]
    return out


def passed_over(path: Path, found: list) -> tuple[list[str], list[str]]:
    """Articles of the covered ranges, and exceptions of the cited articles, on which the module is silent."""
    source = path.read_text()
    quotes = collections.defaultdict(list)
    for file, _, act, arts, qs in found:
        if file == path and act and "@" not in act:  # an older wording does not cover the present one
            for art in arts:
                quotes[act, art.lower()] += [check_quotes.normal(p) for q in qs for p in q.split("[…]")]
    left = {(act, n) for act, spec in LEFT_OUT.findall(source) for n in span(act, spec)}
    missing = [f"{act} art. {n}" for act, spec in COVERS.findall(source) for n in span(act, spec)
               if (act, n) not in quotes and (act, n) not in left]
    silent = []
    for (act, art), qs in quotes.items():
        text = in_force(act).get(art, "")
        spans = [(text.find(q), text.find(q) + len(q)) for q in qs if q and q in text]
        for m in EXCEPTION.finditer(text):
            if (act, art) not in left and not any(a < m.end() and m.start() < b for a, b in spans):
                silent.append(f"{act} art. {art}: … {text[max(0, m.start() - 60):m.end() + 120]} …")
    return missing, silent


def main() -> None:
    found = list(check_quotes.citations())
    names = sys.argv[1:]
    paths = [ROOT / "SpanishLaw" / f"{n}.lean" for n in names] or sorted(
        {f[0] for f in found if "Findings" not in f[0].parts})
    errors = others = 0
    for path in paths:
        declared = COVERS.search(path.read_text())
        missing, silent = passed_over(path, found)
        if names or declared:
            errors += len(missing) + len(silent) + (not declared)
            name = path.relative_to(ROOT / "SpanishLaw")
            if not declared:
                print(f"{name}: no COVERS line")
            for text in missing:
                print(f"{name}: neither cited nor left out: {text}")
            for text in silent:
                print(f"{name}: exception not mentioned: {text}")
        else:
            others += len(silent)
    print(f"{errors} omissions without a word" + (f"; {others} exceptions passed over in modules without COVERS" if not names else ""))
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
