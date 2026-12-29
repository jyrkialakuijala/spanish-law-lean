#!/usr/bin/env python3
"""Rewrite the table of modules and the list of findings from the Lean sources.

README.md: the text between <!-- modules --> and <!-- /modules -->.
FINDINGS.md: every paragraph marked FINDING in a doc comment, by module.
With --check nothing is written; the exit code is 1 if one of the two is out of date.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIELDS = ["Constitution", "Civil", "Family", "Criminal", "Tax", "Business", "Labour", "Public"]
THEOREM = re.compile(r"^(?:private )?theorem ", re.M)
QUOTE = re.compile(r"«[^»]*»")
FINDING = re.compile(r"\(?FINDING[^:]*:.*?(?=\n\s*\n|-/|\n\s*\(?FINDING)", re.S)


def title(text: str) -> str:
    found = re.search(r"/-!\s*\n# (.+)", text)
    return found[1].strip() if found else ""


def main() -> None:
    rows = ["| Module | Subject | Theorems | Quotations | Findings |", "| :--- | :--- | ---: | ---: | ---: |"]
    pages, total = [], [0, 0, 0]
    for field in FIELDS:
        for path in sorted((ROOT / "SpanishLaw" / field).glob("*.lean")):
            text = path.read_text()
            found = [" ".join(re.sub(r"^\s*(?:--)?\s?", "", m[0], flags=re.M).split()) for m in FINDING.finditer(text)]
            # A finding in parentheses loses the opening one below, so it loses the closing one here.
            found = [f[:-1] if f.startswith("(") and f.endswith(")") else f for f in found]
            row = [len(THEOREM.findall(text)), len(QUOTE.findall(text)), len(found)]
            total = [a + b for a, b in zip(total, row)]
            name = f"{field}/{path.stem}"
            rows.append(f"| [`{name}`](SpanishLaw/{name}.lean) | {title(text)} | " + " | ".join(map(str, row)) + " |")
            if found:
                pages.append(f"## [{name}](SpanishLaw/{name}.lean)\n\n" + "\n".join(
                    "- " + re.sub(r"^\(?FINDING(, )?", lambda m: "" if not m[1] else "*", f, count=1).replace(
                        ":", ":*" if f.lstrip("(").startswith("FINDING,") else "", 1).strip() for f in found) + "\n")
    rows.append("| **All** | | " + " | ".join(f"**{n}**" for n in total) + " |")
    readme = ROOT / "README.md"
    new_readme = (re.sub(r"(?s)<!-- modules -->.*<!-- /modules -->",
                             lambda _: "<!-- modules -->\n" + "\n".join(rows) + "\n<!-- /modules -->", readme.read_text()))
    findings = ROOT / "FINDINGS.md"
    new_findings = (
        "# Findings in the text of the law\n\nCollected from the modules by `scripts/module_table.py`; do not edit "
        "here. A finding is a\nconsequence of the text as read in the module: a gap, a cliff, a conflict or a dead "
        "reference. No\njurist has reviewed them, and courts may already have settled some. Wrong citations between "
        "acts are in\n`results/citations.tsv`.\n\n" + "\n".join(pages))
    if "--check" in sys.argv:
        old = [p.name for p, new in ((readme, new_readme), (findings, new_findings)) if p.read_text() != new]
        if old:
            sys.exit(f"out of date, run scripts/module_table.py: {', '.join(old)}")
        return
    readme.write_text(new_readme)
    findings.write_text(new_findings)
    print(f"{len(rows) - 3} modules, {total[0]} theorems, {total[1]} quotations, {total[2]} findings")


if __name__ == "__main__":
    main()
