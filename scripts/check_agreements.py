#!/usr/bin/env python3
"""Score the model against the fictional documents in tests/, and check that the theorems behind the verdicts hold.

  check_agreements.py                     score every test
  check_agreements.py seal SET LETTER OUT FILE…   check and shuffle the authors' files; write SET/documents.jsonl with the labels, and
                                          OUT/partN.jsonl without them, 25 documents each, for the matchers
  check_agreements.py join SET FILE…      add the matchers' verdicts to SET/documents.jsonl

A test is a folder with documents.jsonl (text, label with its basis, verdict) and Part*.lean. Every verdict other than not_covered
names theorems, which Lean checks. The verdicts are data written down when the documents were matched: the check shows that
their theorems still hold, not that a new match would end the same. `strict_verdict` counts as not covered where the matcher had to
supply a fact or bridge a gap; `assessed_by_matcher` names a point that the law leaves to a court and the matcher decided.
"""
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
from rng import Rng  # noqa: E402

VERDICTS = ("legal", "illegal", "not_covered")
PART = 25


def read(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def write(path: Path, rows: list[dict]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")


def quote_errors(row: dict) -> list[str]:
    """Quotations of the basis that the official text does not have."""
    from boe import articles, load
    from article import identifier, matches
    from check_quotes import normal
    out = []
    for b in row["basis"]:
        try:
            text = " ".join(normal(f"{a.heading} {a.text}") for a in articles(load(identifier(b["act"]))) if matches(a.label, str(b["article"])))
        except (SystemExit, KeyError, OSError) as e:
            out.append(f"{b['act']}: {e}")
            continue
        for piece in re.split(r"\s*(?:\[…\]|\[\.\.\.\]|…)\s*", b["quote"]):
            if normal(piece).strip(" .") not in text:
                out.append(f"{b['act']} art. {b['article']}: «{piece[:70]}»")
    return out


def seal(target: Path, letter: str, out: Path, files: list[Path]) -> None:
    rows = [r for f in files for r in read(f)]
    for r in rows:
        assert r["label"] in VERDICTS[:2] and r["text"] and r["basis"], r["title"]
        for e in quote_errors(r):
            print(f"{r['title']}: not in the text: {e}")
    Rng(sum(map(ord, letter)) * 1000 + len(rows)).shuffle(rows)
    rows = [{"id": f"{letter}{i:03}"} | r for i, r in enumerate(rows, 1)]
    target.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    write(target / "documents.jsonl", rows)
    for n in range(0, len(rows), PART):
        write(out / f"part{n // PART + 1}.jsonl", [{k: r[k] for k in ("id", "kind", "text")} for r in rows[n:n + PART]])
    print(f"{len(rows)} documents, {sum(r['label'] == 'illegal' for r in rows)} illegal")


def join(target: Path, files: list[Path]) -> None:
    rows = read(target / "documents.jsonl")
    found = {r["id"]: r for f in files for r in read(f)}
    assert set(found) == {r["id"] for r in rows}, set(found) ^ {r["id"] for r in rows}
    for r in rows:
        v = found[r["id"]]
        assert v["verdict"] in VERDICTS and v["strict_verdict"] in VERDICTS, r["id"]
        r |= {"verdict": v["verdict"], "strict_verdict": v["strict_verdict"], "found_clause": v.get("clause"), "reason": v.get("reason", ""),
              "assessed_by_matcher": v.get("assessed_by_matcher", ""), "missing": v.get("missing", ""), "theorems": v.get("theorems", [])}
    write(target / "documents.jsonl", rows)


def tally(rows: list[dict], field: str) -> str:
    n = collections.Counter("not covered" if r[field] == "not_covered" else "right" if r[field] == r["label"] else "wrong" for r in rows)
    return ", ".join(f"{n[k]} {k}" for k in ("right", "wrong", "not covered"))


def check(folder: Path, rows: list[dict]) -> int:
    parts = sorted(folder.glob("Part*.lean"))
    lean = "".join(p.read_text(encoding="utf-8") for p in parts)
    errors = 0
    for r in rows:
        if r["verdict"] != "not_covered" and not r["theorems"]:
            print(f"{r['id']}: a verdict without a theorem")
            errors += 1
        for name in r["theorems"]:
            if not re.search(rf"theorem {re.escape(name)}\b", lean):
                print(f"{r['id']}: no theorem {name}")
                errors += 1
    if re.search(r"\b(sorry|native_decide|axiom)\b", lean):
        print(f"{folder.name}: a forbidden word in the Lean files")
        errors += 1
    for path in parts:
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
        if run.returncode:
            print(f"{path.relative_to(ROOT)}:\n{run.stdout[-2000:]}{run.stderr[-500:]}")
            errors += 1
    return errors


def main() -> None:
    match sys.argv[1:]:
        case ["seal", target, letter, out, *files] if files:
            seal(Path(target), letter, Path(out), [Path(f) for f in files])
        case ["join", target, *files] if files:
            join(Path(target), [Path(f) for f in files])
        case []:
            errors = 0
            for path in sorted((ROOT / "tests").rglob("documents.jsonl")):
                rows = read(path)
                if "verdict" not in rows[0]:
                    continue
                name = str(path.parent.relative_to(ROOT / "tests"))
                print(f"{name}: {len(rows)} documents\n    blind:           {tally(rows, 'verdict')}\n    strict:          {tally(rows, 'strict_verdict')}")
                for label in ("illegal", "legal"):
                    print(f"    the {label + ' ones:':13}{tally([r for r in rows if r['label'] == label], 'verdict')}")
                errors += check(path.parent, rows)
            sys.exit(1 if errors else 0)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
