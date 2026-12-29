import SpanishLaw
import SpanishLaw.Catalogue.All

/-!
# Command line

`lake exe spanish-law` prints the counts of the catalogue; `find YEAR NUMBER` and `search WORD…` look acts up in it; `examples` evaluates
some of the formalized rules.
-/

open SpanishLaw SpanishLaw.Core

namespace SpanishLaw.CommandLine

def two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def isoDay (n : Nat) : String := s!"{n / 10000}-{two (n / 100 % 100)}-{two (n % 100)}"

def statusName : Catalogue.Status → String
  | .unamended => "never amended"
  | .amended => "amended"
  | .ended => "no longer in force"
  | .notConsolidated => "status not in the source"

def describe (year e : Nat) (line : String) : String :=
  let (code, title) := match line.splitOn "\t" with
    | c :: rest => (c, "\t".intercalate rest)
    | [] => ("", "")
  let kind := (SpanishLaw.Catalogue.kindNames[Catalogue.kind e]?).getD "?"
  let region := (SpanishLaw.Catalogue.regionNames[Catalogue.region e]?).getD "?"
  let number := if Catalogue.number e = 0 then "" else s!" {Catalogue.number e}/{year}"
  s!"{kind}{number}, {isoDay (Catalogue.issued year e)} [{region}; {statusName (Catalogue.status e)}; "
    ++ s!"BOE {isoDay (Catalogue.published e)}; {code}]\n    {title}"

def report (wanted : Nat → Nat → String → Bool) (years : List (Nat × List Nat × String)) : IO Nat := do
  let mut n := 0
  for (year, acts, titles) in years do
    for (e, line) in acts.zip (titles.splitOn "\n") do
      if wanted year e line then
        n := n + 1
        if n ≤ 50 then IO.println (describe year e line)
  if n > 50 then IO.println s!"… and {n - 50} more"
  return n

def showCounts : IO Unit := do
  let c := SpanishLaw.Catalogue.yearCounts.foldl Catalogue.Counts.add ⟨0, 0, 0, 0, 0, 0⟩
  IO.println s!"Acts in the catalogue: {c.total}"
  IO.println s!"  with a consolidated text: never amended {c.unamended}, amended {c.amended}, no longer in force {c.ended}"
  IO.println s!"  without one: {c.notConsolidated}"
  IO.println s!"  date in the title later than the publication: {c.tooEarly}"

def showExamples : IO Unit := do
  let d : Date := ⟨2026, 12, 4⟩
  IO.println s!"One month from {d.formatES}: civil limit {(civilExpiry d (.months 1)).formatES}, \
    administrative limit {(adminExpiry .plain d (.months 1)).formatES}"
  IO.println s!"Ten working days from {d.formatES}: {(adminDaysExpiry .plain d 10).formatES} before an authority, \
    {(courtDaysExpiry .plain false d 10).formatES} before a court"
  IO.println s!"A law published on 05/12/2026 is in force from {(Constitution.LawMaking.entryIntoForce ⟨2026, 12, 5⟩ none).formatES}"
  IO.println s!"The Congress must vote on a decree-law of 04/12/2026 by {(Constitution.LawMaking.lastDayOfVote d).formatES}"
  IO.println s!"Eight seats, votes 168000, 104000, 72000, 64000, 40000, 32000: \
    {Constitution.Parliament.dHondt 8 480000 [168000, 104000, 72000, 64000, 40000, 32000]}"

end SpanishLaw.CommandLine

open SpanishLaw.CommandLine in
def main (args : List String) : IO UInt32 := do
  let years := SpanishLaw.Catalogue.years
  match args with
  | [] => showCounts; return 0
  | ["examples"] => showExamples; return 0
  | ["find", y, n] =>
    match y.toNat?, n.toNat? with
    | some y, some n =>
      let hits ← report (fun _ e _ => Catalogue.number e == n) (years.filter (·.1 == y))
      return if hits == 0 then 1 else 0
    | _, _ => IO.eprintln "find YEAR NUMBER"; return 2
  | "search" :: w :: ws =>
    let words := (w :: ws).map String.toLower
    let hits ← report (fun _ _ line => let l := line.toLower; words.all fun w => (l.splitOn w).length > 1) years
    return if hits == 0 then 1 else 0
  | _ => IO.eprintln "usage: spanish-law [find YEAR NUMBER | search WORD… | examples]"; return 2
