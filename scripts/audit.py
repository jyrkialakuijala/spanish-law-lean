#!/usr/bin/env python3
"""Check that the library claims nothing unproved.

  * no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` in the Lean code;
  * every module is imported by SpanishLaw.lean or by SpanishLaw/Catalogue/All.lean;
  * every quotation is in the official text (check_quotes.py);
  * with --axioms: every theorem rests on Lean's three standard axioms only (needs a finished build).
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\s", re.M)
AXIOMS = """import Lean
import SpanishLaw
import SpanishLaw.Catalogue.All
import SpanishLaw.Findings.Citations
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name info =>
    if (`SpanishLaw).isPrefixOf name && (info matches .thmInfo _) then acc.push name else acc
  let n := names.size
  for name in names do
    for a in ← liftCoreM (collectAxioms name) do
      unless ok.contains a do throwError "{name} rests on {a}"
  logInfo m!"{n} theorems, standard axioms only"
"""


def code_only(source: str) -> str:
    """The source with comments and string literals blanked, line numbers kept."""
    out, i, depth = [], 0, 0
    while i < len(source):
        two = source[i:i + 2]
        if depth or two == "/-":
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif two == "--":
            while i < len(source) and source[i] != "\n":
                i += 1
        elif source[i] == '"':
            i += 1
            while source[i] != '"':
                if source[i] == "\n":
                    out.append("\n")
                i += 2 if source[i] == "\\" else 1
            i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--axioms", action="store_true")
    args = ap.parse_args()
    errors = 0
    modules = set()
    for path in [ROOT / "SpanishLaw.lean", ROOT / "Main.lean", *sorted((ROOT / "SpanishLaw").rglob("*.lean"))]:
        if path.parent.name == "SpanishLaw" or "SpanishLaw" in path.relative_to(ROOT).parts[:-1]:
            modules.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
        code = code_only(path.read_text(encoding="utf-8"))
        for m in FORBIDDEN.finditer(code):
            print(f"{path.relative_to(ROOT)}:{code.count(chr(10), 0, m.start()) + 1}: {m.group().strip()}")
            errors += 1
    imported = set()
    for root in ("SpanishLaw.lean", "SpanishLaw/Catalogue/All.lean", "SpanishLaw/Findings/Citations.lean"):
        imported |= set(re.findall(r"^import (\S+)", (ROOT / root).read_text(), re.M))
    for m in sorted(modules - imported - {"SpanishLaw", "SpanishLaw.Catalogue.All", "SpanishLaw.Findings.Citations"}):
        print(f"not imported by any root: {m}")
        errors += 1
    quotes = subprocess.run([sys.executable, "-I", str(ROOT / "scripts/check_quotes.py")], capture_output=True, text=True)
    print(quotes.stdout.strip())
    errors += quotes.returncode != 0
    table = subprocess.run([sys.executable, "-I", str(ROOT / "scripts/module_table.py"), "--check"], capture_output=True, text=True)
    if table.returncode:
        print(table.stdout.strip() or table.stderr.strip())
        errors += 1
    if args.axioms:
        run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=AXIOMS, capture_output=True, text=True)
        print(run.stdout.strip())
        errors += "standard axioms only" not in run.stdout
    print("audit passed" if not errors else f"audit: {errors} errors")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
