# Conventions

**What a module is.** One field of one act or code: executable definitions of its rules, and theorems
about them. `SpanishLaw/Constitution/Majorities.lean` and `Parliament.lean` are the model to follow.

**The text decides, not memory.** Spanish law changes monthly. Read every article before formalizing it:

    python3 -I scripts/article.py CC 1255 1281                 # Civil Code
    python3 -I scripts/article.py L:1994:29 --list             # ACT is KIND:YEAR:NUMBER; labels and headings
    python3 -I scripts/article.py RDLEG:2015:2 --grep 'periodo de prueba'
    python3 -I scripts/article.py --find arrendamientos urbanos    # acts by words of the title

Kinds: L, LO, RDLEG, RDL, RD, D; names of their own: CE, CC, CCOM, LECRIM, LH; any other act by its BOE identifier. The
text is the one in force today. `CHANGES ON` announces a later version: the module states the rule of today and
says from when it changes. The notes of the BOE after an article tell about transitional rules, suspended or void
words (⟦…⟧ marks emphasised words) and judgments of the Constitutional Court: read them.

**Quotations are checked.** The doc comment of each definition cites its article and quotes the words it
formalizes: `[CC art. 1255] «…»`. A tag governs the quotations after it up to the next tag; several
articles are written `art. 1, 2-bis`; provisions are `da-1`, `dt-2`, `dd-unica`, `df-3`. `[…]` stands for words
left out, inner quotation marks are written “…”. Copy the words exactly, with accents. The notes of the BOE cannot be quoted. Use
«…» for nothing else, and no quotation without a tag. Check with

    python3 -I scripts/check_quotes.py --cache --only MyModule

An older wording that still governs older facts is cited with a day on which it was in force, and is read with `--on`:
`[L:2006:35@2025-12-31 art. 23] «…»`, `python3 -I scripts/article.py L:2006:35 23 --on 2025-12-31`.

**Annulled words.** The BOE goes on printing words that a court has annulled, and often only a note tells. List the cited
articles with such a judgment that the module does not mention; none may remain:

    python3 -I scripts/annulled.py --only MyModule

**Names** are plain English, Spanish terms of art stay in *italics* in comments. Comments are plain
English, short, and say what the code cannot.

**Modelling.**
- A rule is a `def` returning a `Prop` with a `Decidable` instance, a `Bool`, or a value.
- What a court must assess (good faith, gravity, *justa causa*) is an input, never computed. Use
  `Core.Finding` where "not yet assessed" must not be read as "no".
- State readings and simplifications: "Reading adopted: …", "Not modelled: …". Do not invent a rule to
  fill a gap in the text. No case law, no doctrine, nothing from memory.
- Regional law: the modules formalize the law of the state. Where a region can have a civil law of its own (succession,
  matrimonial property, …) use `Core.CivilLaw` or say so; where the state sets only the basic rules, say that regional law adds to them.
- Money is whole cents (`Nat`), rates are basis points (`Core/Money.lean`); dates and time limits come
  from `Core/Time.lean` and `Core/Terms.lean`. Nothing is computed in floating point.
- No default value may decide a legal question silently. A general rule must not answer where a special law governs.

**Coverage.** The header says which articles the module goes through and what it leaves out, one statement a line
(`COVERS CC 1445-1537`, `LEFT OUT CC 1500: reason`); `python3 -I scripts/completeness.py Civil/Sale` checks it, with every
exception («salvo», «sin perjuicio», «excepto», …) of a cited article.

**Theorems** say something about the law: conservation (shares add up to the estate), monotonicity,
hierarchy, that two rules agree or collide, what happens at a threshold. A `decide` on one example is
welcome as a worked case, never as the only theorem of a module. Defects found in the statute (a dead
reference, an unreachable case, a cliff, a contradiction) are the most valuable result: prove them and
mark the doc comment with `FINDING:`. Then run `python3 -I scripts/module_table.py`, which rewrites
`FINDINGS.md` and the table in `README.md`; the audit fails while they are out of date.

**Proof hygiene.** No `sorry`, `admit`, `native_decide`, no new `axiom`, no Mathlib. `scripts/audit.py`
checks this.
