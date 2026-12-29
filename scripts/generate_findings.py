#!/usr/bin/env python3
"""Test the citations of .cache/citations.jsonl against the catalogue; write results/citations.tsv and
SpanishLaw/Findings/Citations.lean.

A citation is a fault only if no act of the state or of any region, in any section of the BOE, has the cited kind, number and
date. Citations of acts before the daily summaries begin, and of decrees of the regions, which the BOE does not print, are not tested,
nor citations of acts issued in the 90 days before a summary that the server could not give.
The regions number their laws too, and the BOE never printed some of them. So a law, decree-law or legislative decree that is not found
under its date is a fault only when the words after the citation are those of the title of the act that was probably meant;
otherwise it is «unconfirmed», which claims nothing.
Lean proves the absence from the catalogue of section I and the consolidated acts; the script alone looks through the other sections.
"""
import datetime
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boe import CATALOGUE, ROOT, slug  # noqa: E402
from catalogue import NUMBER, acts  # noqa: E402

OUT = ROOT / "SpanishLaw" / "Findings"
RESULTS = ROOT / "results"
FIRST_YEAR = 1961
# Decrees without «Real» after these years are acts of the regions, of which the BOE prints only laws and decree-laws.
LAST_STATE_DECREE = 1977
UNTESTED_AFTER = {"Decreto", "Decreto Legislativo", "Decreto Foral Legislativo", "Decreto-ley Foral"}


REGIONAL_KINDS = UNTESTED_AFTER | {"Ley", "Ley Foral", "Decreto-ley"}
STATE_KINDS = {"Ley Orgánica", "Real Decreto-ley", "Real Decreto Legislativo", "Real Decreto"}
# An order or a judgment with the same number and date is not the act that was meant.
NORMS = STATE_KINDS | REGIONAL_KINDS
# Words of titles that do not tell one act from another.
COMMON = set("""general generales publica publico publicas publicos comunidad autonoma autonomas autonomo generalitat generalidad junta normas medidas
    regimen aprueba aprobado aprobada texto refundido modificacion modifica modifican reguladora regula regulan espana estado parcial articulo
    desarrollo determinadas urgentes andalucia aragon asturias illes balears baleares canarias cantabria castilla mancha leon cataluna catalunya
    extremadura galicia madrid murcia navarra rioja vasco euskadi valenciana valencia principado region foral gobierno parlamento sobre
    enero febrero marzo abril mayo junio julio agosto septiembre octubre noviembre diciembre presupuestos""".split())
# Above this number a law is hardly a region's.
STATE_NUMBER = 40


REGIONS = [r"andalu", r"arag[oó]n", r"asturia", r"balear", r"canari", r"cantabri", r"castilla y le", r"castilla.la mancha", r"catal[uá]|generalidad de cat",
           r"extreme|extrema", r"galicia|galleg|galega", r"comunidad de madrid", r"murcia", r"navarr|foral", r"rioja", r"vasc|euskadi", r"valencia|\bconsell\b"]


def regions(text: str) -> set[int]:
    return {i for i, r in enumerate(REGIONS) if re.search(r, text, re.I)}


def telling(text: str) -> set[str]:
    return {w for w in slug(text).split("-") if len(w) > 4 and w.isalpha() and w not in COMMON}


def meant(after: str, title: str) -> bool:
    """Whether the words that follow a citation are those of a title."""
    after = re.split(r"[.;)]", after)[0][:-1]
    if regions(after) and regions(title) and not regions(after) & regions(title):
        return False
    said = telling(after)
    common = said & telling(title[len(title.split(", de ")[0]):])
    return len(common) >= 2 or (len(said) == 1 and len(common) == 1)


def quote(s: str) -> str:
    return '"' + re.sub(r"\s+", " ", s).replace("\\", "\\\\").replace('"', '\\"') + '"'


def main() -> None:
    titles = {}
    exact, same_number, same_date, any_kind = set(), defaultdict(set), defaultdict(set), defaultdict(set)
    for a in acts(all_sections=True):
        if not a.number:
            continue
        titles[a.id] = a.title
        m = NUMBER.search(a.title[:60])
        stated = int(m[2]) if m and len(m[2]) == 4 else int(a.date[:4])
        for y in {stated, int(a.date[:4])}:
            exact.add((a.kind, a.number, y, a.date[4:]))
            same_number[a.kind, a.number, y].add((a.date, a.id))
            same_date[a.kind, y, a.date[4:]].add((a.number, a.id))
            if a.kind in NORMS:
                any_kind[a.number, y, a.date[4:]].add((a.kind, a.id))
    path = CATALOGUE / "unreadable.txt"
    unreadable = [datetime.datetime.strptime(d, "%Y%m%d").date() for d in path.read_text().split()] if path.exists() else []
    names = re.findall(r'"([^"]+)"', (ROOT / "SpanishLaw/Catalogue/All.lean").read_text().split("def kindNames")[1].split("]")[0])
    have = {int(p.stem[1:]) for p in (ROOT / "SpanishLaw/Catalogue").glob("Y*.lean")}
    rows, seen, n_acts, n_articles, n_cites, untested = [], set(), 0, 0, 0, 0
    for line in (ROOT / ".cache" / "citations.jsonl").open(encoding="utf-8"):
        act = json.loads(line)
        if act["status"] == 3:
            continue
        n_acts += 1
        n_articles += act["articles"]
        for c in act["citations"]:
            n_cites += 1
            kind, n, y, md = c["kind"], c["number"], c["year"], f"{c['month']:02}{c['day']:02}"
            if y < FIRST_YEAR or (y > LAST_STATE_DECREE and kind in UNTESTED_AFTER):
                untested += 1
                continue
            if (kind, n, y, md) in exact:
                continue
            if c["possible"]:
                issued = datetime.date(y, c["month"], c["day"])
                if any(issued <= d <= issued + datetime.timedelta(90) for d in unreadable):
                    untested += 1
                    continue
            k = (act["id"], c["article"], kind, n, y, md)
            if k in seen:
                continue
            seen.add(k)
            by_title = {x for x in same_date[kind, y, md] if meant(c["after"], titles[x[1]])}
            if any_kind[n, y, md]:
                fault, near = "wrong_kind", any_kind[n, y, md]
            elif len(by_title) == 1 and not any(meant(c["after"], titles[i]) for _, i in same_number[kind, n, y]):
                fault, near = "wrong_number", by_title
            elif same_number[kind, n, y]:
                fault, near = "wrong_date", same_number[kind, n, y]
            elif same_date[kind, y, md]:
                fault, near = "wrong_number", same_date[kind, y, md]
            else:
                fault, near = "missing", set()
            rows.append((fault, act["id"], c["article"], kind, y, md, n, sorted(near), c["context"], c["possible"], c["after"]))
    # One citation with the title settles the others of the same kind, number and date.
    settled = defaultdict(set)
    for _, _, _, kind, y, md, n, near, _, _, after in rows:
        settled[kind, y, md, n] |= {(a, i) for a, i in near if meant(after, titles[i])}
    for i, (fault, act, article, kind, y, md, n, near, context, possible, after) in enumerate(rows):
        if kind in REGIONAL_KINDS:
            sure = settled[kind, y, md, n] or (fault == "wrong_kind" and near) \
                or (fault == "wrong_date" and n >= STATE_NUMBER and len(near) == 1 and set(near))
            rows[i] = (fault, act, article, kind, y, md, n, sorted(sure), context, possible, after) if sure else \
                ("unconfirmed", act, article, kind, y, md, n, near, context, possible, after)
    rows.sort(key=lambda r: (r[4], r[5], r[3], r[6], r[1], r[2]))
    RESULTS.mkdir(exist_ok=True)
    with (RESULTS / "citations.tsv").open("w", encoding="utf-8") as out:
        out.write("fault\tciting_act\tarticle\tcited_kind\tcited_number\tcited_date\tnearest\tcontext\n")
        for fault, act, article, kind, y, md, n, near, context, _, _ in rows:
            out.write("\t".join([fault, act, article, kind, f"{n}/{y}", f"{y}-{md[:2]}-{md[2:]}",
                                 "; ".join(f"{a} {b}" for a, b in near[:6]), re.sub(r"\s+", " ", context)]) + "\n")
    keys, listed = defaultdict(set), defaultdict(list)
    for fault, act, article, kind, y, md, n, near, _, possible, _ in rows:
        if y not in have or kind not in names:
            continue
        key = int(f"{n}{names.index(kind):02}{md}")
        keys[y].add(key)
        if fault not in ("missing", "unconfirmed"):
            listed[y].append(f"⟨{quote(act)}, {quote(article)}, {key}, .{fault.split('_')[1]}⟩")
    counts = Counter(r[0] for r in rows)
    blocks = []
    for y in sorted(keys):
        block = (f"/-- Cited as acts of {y}. -/\ndef keys{y} : List Nat := [{', '.join(map(str, sorted(keys[y])))}]\n\n"
                 f"theorem absent{y} : ∀ k ∈ keys{y}, ∀ e ∈ Catalogue.Y{y}.acts, e / 100000000000 ≠ k :=\n"
                 f"  absent_of_apart 100000000000 (by decide) 20000 _ _ (by decide +kernel) Catalogue.Y{y}.acts_ordered\n"
                 f"    (by decide +kernel)\n")
        if listed[y]:
            block += (f"\ndef errors{y} : List Error := [\n  " + ",\n  ".join(listed[y]) + "]\n\n"
                      f"theorem errors{y}_absent : errors{y}.all (fun x => keys{y}.contains x.cited) = true := by\n"
                      f"  decide +kernel\n")
        blocks.append(block)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "Citations.lean").write_text(f"""import SpanishLaw.Core.Absence
{chr(10).join(f'import SpanishLaw.Catalogue.Y{y}' for y in sorted(keys))}
/-!
# Citations that lead nowhere

Generated by scripts/generate_findings.py. {n_acts} consolidated acts in force, with {n_articles} provisions, cite other acts in full
{n_cites} times; {untested} of these name acts from before {FIRST_YEAR}, decrees of the regions or
acts that may stand in a summary the server could not give, and are not tested. {len(rows)} citations name an act that
the BOE does not have under that kind, number and date: {counts['wrong_date']} with another date, {counts['wrong_kind']} of another kind,
{counts['wrong_number']} with another number, {counts['missing']} without any act near, and {counts['unconfirmed']} that may name a law of a region that the BOE never printed.
The first three point at an existing act and are listed here as errors; the others may also be gaps in the source. Contexts are in results/citations.tsv. For each year the kernel checks that no act of
the catalogue has any of the cited keys.
-/
namespace SpanishLaw.Findings.Citations

open SpanishLaw.Core.Catalogue

/-- What differs from the act that was probably meant. -/
inductive Fault where
  | date | kind | number
  deriving DecidableEq, Repr

/-- `cited` is `NNNNN KK MMDD`, the leading digits of a catalogue entry. -/
structure Error where
  citing : String
  article : String
  cited : Nat
  fault : Fault
  deriving Repr

{chr(10).join(blocks)}
end SpanishLaw.Findings.Citations
""", encoding="utf-8")
    print(f"{n_acts} acts in force, {n_articles} provisions, {n_cites} citations, {untested} not tested, {len(rows)} faults: {dict(counts)}")


if __name__ == "__main__":
    main()
