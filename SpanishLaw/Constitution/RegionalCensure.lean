import SpanishLaw.Core.Time

/-!
# Motions of censure in the statutes of autonomy

Who may table one, when it is voted, and when its signatories may try again. The motion against the State government is in `Constitution.Majorities`, that against a mayor in `Public.LocalElections`.

COVERS LO:1981:7 35
COVERS LO:1981:8 22
COVERS LO:1982:3 24
COVERS LO:1982:4 33
COVERS LO:1982:5 28
COVERS LO:1982:9 21
COVERS LO:1982:13 35
COVERS LO:1983:3 20
COVERS LO:1995:1 19
COVERS LO:1995:2 19
COVERS LO:2007:1 56
COVERS LO:2007:2 126
COVERS LO:2007:5 50
COVERS LO:2007:14 36
COVERS LO:2011:1 29
COVERS LO:2018:1 55
LEFT OUT LO:1981:7 35: the question of confidence and the caretaker government
LEFT OUT LO:1981:8 22: the same
LEFT OUT LO:1982:3 24: the government and its trial
LEFT OUT LO:1982:4 33: the question of confidence, which leaves the assembly undissolved
LEFT OUT LO:1982:5 28: powers of the president
LEFT OUT LO:1995:1 19: the question of confidence
LEFT OUT LO:1995:2 19: the question of confidence
LEFT OUT LO:2007:1 56: powers of the president
-/

namespace SpanishLaw.Constitution.RegionalCensure

open SpanishLaw.Core

/-- The statutes that set numbers themselves. Those of the Basque Country, Galicia and Catalonia do not, as far as found; the standing orders of their parliaments are not among the texts. -/
inductive Region where
  | andalusia | aragon | asturias | balearics | canaries | cantabria | castillaLaMancha | castillaLeon | extremadura | laRioja | madrid | murcia | navarre | valencia
  deriving DecidableEq, Repr

/-- Least share of members who sign, in per cent.
    [LO:2007:2 art. 126] «Ésta habrá de ser propuesta, al menos, por una cuarta parte de los parlamentarios»
    [LO:1982:5 art. 28] «propuesta como mínimo por la quinta parte de los Diputados y Diputadas»
    [LO:1982:13 art. 35] «deberá ser propuesta, al menos, por una quinta parte del número de miembros del Parlamento»
    [LO:2007:5 art. 50] «al menos, por un quince por ciento de los Diputados y Diputadas»
    [LO:1981:7 art. 35] «al menos por un quince por ciento de los miembros de la Junta»
    [LO:2007:1 art. 56] «como mínimo, por un quince por ciento de los Diputados»
    [LO:2018:1 art. 55] «al menos, por el quince por ciento de los miembros del Parlamento»
    [LO:1981:8 art. 22] «al menos, por un 15 por 100 de los Diputados y Diputadas»
    [LO:1982:9 art. 21] «al menos por el 15 por 100 de los Diputados»
    [LO:2007:14 art. 36] «al menos, por el 15 por 100 de los Procuradores»
    [LO:2011:1 art. 29] «al menos, por un quince por ciento de los miembros de la Cámara»
    [LO:1982:3 art. 24] «al menos, por el 15 por 100 de los Diputados»
    [LO:1983:3 art. 20] «al menos, por un 15 por 100 de los Diputados»
    [LO:1982:4 art. 33] «por el quince por ciento, al menos, de los Diputados regionales» -/
def Region.percentToTable : Region → Nat
  | .andalusia => 25 | .valencia => 20 | .navarre => 20 | _ => 15

def maySign (r : Region) (members signatories : Nat) : Bool := decide (r.percentToTable * members ≤ 100 * signatories)

/-- Adoption, everywhere by the absolute majority; the motion must name a candidate, who then becomes president.
    [LO:2007:2 art. 126] «mediante la adopción por mayoría absoluta de la moción de censura» «habrá de incluir un candidato o candidata a la Presidencia de la Junta» «el candidato incluido en aquélla se entenderá investido de la confianza de la Cámara» -/
def adopted (members yes : Nat) : Bool := decide (members < 2 * yes)

/-- Whoever has the votes to win has also the signatures to table it. -/
theorem winners_can_table (r : Region) (m y : Nat) (h : adopted m y = true) : maySign r m y = true := by
  simp only [adopted, maySign, decide_eq_true_eq] at *; cases r <;> simp only [Region.percentToTable] <;> omega

/-- In a parliament of 109 members in Andalusia 28 must sign; in one of 65 in Extremadura 10. -/
theorem signatures : maySign .andalusia 109 27 = false ∧ maySign .andalusia 109 28 = true ∧ maySign .extremadura 65 9 = false ∧ maySign .extremadura 65 10 = true := by decide

/-- Days that must pass between tabling and the vote, where the statute itself says so.
    [LO:2007:2 art. 126] «no podrá ser votada hasta que transcurran cinco días desde su presentación»
    [LO:1981:7 art. 35] «no podrá ser votada hasta que transcurran cinco días desde su presentación. En los dos primeros días de dicho plazo podrán presentarse mociones alternativas.»
    [LO:1981:8 art. 22] «no podrá ser votada hasta que transcurran cinco días desde su presentación» «Durante los dos primeros días de la tramitación de la moción de censura podrán presentarse mociones alternativas.»
    [LO:1982:9 art. 21] «no podrá ser votada hasta que transcurran cinco días desde su presentación. En los dos primeros días de dicho plazo podrán presentarse mociones alternativas.»
    [LO:2011:1 art. 29] «No podrá ser votada una moción de censura hasta que transcurran cinco días desde su presentación. En los dos primeros días de dicho plazo podrán presentarse mociones alternativas.»
    [LO:1982:4 art. 33] «no podrá ser votada hasta que transcurran cinco días desde su presentación, pudiendo, en los dos primeros días de dicho plazo, presentarse mociones alternativas»
    [LO:1982:3 art. 24] «no podrá ser votada hasta que transcurran cinco días desde su presentación, pudiendo, en este plazo, presentarse mociones alternativas»
    [LO:1983:3 art. 20] «no podrá ser votada hasta que concurran cinco días desde su presentación»
    [LO:1982:5 art. 28] «no podrá ser votada hasta cinco días después de su presentación. Durante los dos primeros días de este plazo podrán presentarse propuestas alternativas.» -/
def Region.waitingDays : Region → Option Nat
  | .aragon | .balearics | .canaries | .castillaLeon | .navarre => none
  | _ => some 5

/-- Days for a rival motion, where the statute has them: two of the five, in La Rioja all five; Andalusia and Madrid say nothing. -/
def Region.rivalDays : Region → Option Nat
  | .laRioja => some 5
  | .andalusia | .madrid => none
  | r => r.waitingDays.map fun _ => 2

/-- First day on which the vote may be held. Reading adopted: calendar days, all five between the tabling and the vote; the statutes do not say how days run, and the standing orders may. In Valencia the vote is barred only "until five days after", so the fifth day itself will do. -/
def firstVote (r : Region) (tabled : Date) : Option Date := r.waitingDays.map fun n => tabled.addDays (if r = .valencia then n else n + 1)

theorem vote_in_madrid : firstVote .madrid ⟨2026, 3, 2⟩ = some ⟨2026, 3, 8⟩ ∧ firstVote .aragon ⟨2026, 3, 2⟩ = none := by decide

/-- How long the signatories of a rejected motion must wait.
    [LO:2007:2 art. 126] «sus signatarios no podrán presentar otra durante el mismo período de sesiones»
    [LO:2018:1 art. 55] «no podrán presentar otra durante el mismo período de sesiones»
    [LO:1983:3 art. 20] «sus signatarios no podrán presentar otra durante el mismo período de sesiones»
    [LO:1982:13 art. 35] «sus signatarios no podrán presentar otra durante el mismo período de sesiones»
    [LO:1982:5 art. 28] «los signatarios de ésta no podrán presentar otra durante el mismo período de sesiones»
    [LO:2007:1 art. 56] «los que la hayan firmado no podrán presentar otra durante el mismo periodo de sesiones»
    [LO:2007:5 art. 50] «sus signatarios no podrán suscribir otra hasta transcurrido un año desde la fecha de la votación»
    [LO:1982:9 art. 21] «hasta que hubiere transcurrido un año desde la fecha de votación de la primera»
    [LO:2007:14 art. 36] «mientras no transcurra un año desde la presentación de aquélla, dentro de la misma legislatura»
    [LO:2011:1 art. 29] «no podrán impulsar otra hasta transcurrido un año desde la presentación de aquella»
    [LO:1981:7 art. 35] «mientras no transcurra un año desde aquélla dentro de la misma legislatura»
    [LO:1981:8 art. 22] «mientras no transcurra un año desde aquélla, dentro de la misma legislatura»
    [LO:1982:4 art. 33] «en el plazo de un año desde aquella, dentro de la misma legislatura»
    [LO:1982:3 art. 24] «ninguno de los signatarios podrá presentar otra en el plazo de seis meses» -/
inductive Wait where
  | samePeriodOfSessions
  | yearFromVote
  | yearFromTabling
  /-- A year from "that one": the statute does not say whether from tabling or vote. -/
  | yearFromMotion
  /-- Six months, with no word on the start. -/
  | sixMonths
  deriving DecidableEq, Repr
def Region.wait : Region → Wait
  | .andalusia | .canaries | .madrid | .navarre | .valencia | .balearics => .samePeriodOfSessions
  | .aragon | .castillaLaMancha => .yearFromVote
  | .castillaLeon | .extremadura => .yearFromTabling
  | .asturias | .cantabria | .murcia => .yearFromMotion
  | .laRioja => .sixMonths

/-- Whether a new legislature frees the signatories. Aragon, Castile-La Mancha and La Rioja do not say so. -/
def Region.endsWithLegislature : Region → Bool
  | .aragon | .castillaLaMancha | .laRioja => false
  | _ => true

/-- May they table another? `none`: the statute leaves the start of the term open and the two readings differ. -/
def mayTableAgain (r : Region) (tabled voted today : Date) (samePeriod sameLegislature : Bool) : Option Bool :=
  if r.endsWithLegislature && !sameLegislature then some true else
  let both (a b : Bool) : Option Bool := if a = b then some a else none
  match r.wait with
  | .samePeriodOfSessions => some (!samePeriod)
  | .yearFromVote => some (decide (voted.addYears 1 < today))
  | .yearFromTabling => some (decide (tabled.addYears 1 < today))
  | .yearFromMotion => both (decide (tabled.addYears 1 < today)) (decide (voted.addYears 1 < today))
  | .sixMonths => both (decide (tabled.addMonths 6 < today)) (decide (voted.addMonths 6 < today))

/-- A motion rejected on 9 March 2026. After the summer it can be tried again in Madrid and La Rioja, not in Aragon. -/
theorem again_in_the_autumn :
    mayTableAgain .madrid ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2026, 9, 15⟩ false true = some true ∧
    mayTableAgain .laRioja ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2026, 9, 15⟩ false true = some true ∧
    mayTableAgain .aragon ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2026, 9, 15⟩ false true = some false := by decide

/-- FINDING: in Asturias, Cantabria and Murcia (a year "from that one") and in La Rioja (six months) the statute does not tell whether the wait begins with the tabling or with the vote, and in the days between the two anniversaries it gives no answer. -/
theorem open_week : ∀ r ∈ [Region.asturias, .cantabria, .murcia], mayTableAgain r ⟨2026, 3, 2⟩ ⟨2026, 3, 9⟩ ⟨2027, 3, 5⟩ false true = none := by decide

/-- FINDING: in Aragon and Castile-La Mancha, whose statutes do not end the wait with the legislature, whoever signed a motion that failed shortly before an election is still barred in the new parliament; in the other places with a wait of a year only within the same legislature. (Reading by the words; the standing orders are not among the texts.) -/
theorem bar_survives_election : mayTableAgain .aragon ⟨2027, 2, 1⟩ ⟨2027, 2, 8⟩ ⟨2027, 7, 1⟩ false false = some false ∧ mayTableAgain .murcia ⟨2027, 2, 1⟩ ⟨2027, 2, 8⟩ ⟨2027, 7, 1⟩ false false = some true := by decide

/-- Ceuta and Melilla follow the rules for mayors: the absolute majority must already sign. (Judgments of the Constitutional Court annulled the second and third paragraphs of letter a of article 197, on motions with the votes of councillors who left their group, not the sentence quoted.)
    [LO:1995:1 art. 19] «La moción deberá ser suscrita, discutida y votada de acuerdo con lo establecido en el artículo 197 de la Ley Orgánica de Régimen Electoral General.» «habrá de incluir un candidato a la Presidencia de la ciudad, de entre los miembros de la Asamblea»
    [LO:1995:2 art. 19] «La moción de censura deberá ser suscrita, discutida y votada de acuerdo con lo establecido en el artículo 197 de la Ley Orgánica de Régimen Electoral General.»
    [LO:1985:5 art. 197] «La moción de censura deberá ser propuesta, al menos, por la mayoría absoluta del número legal de miembros de la Corporación» -/
def maySignInCity (members signatories : Nat) : Bool := decide (members < 2 * signatories)

/-- There a member may sign one motion in the whole mandate, and nobody frees him by waiting; a motion that failed on the form of the signatures is not counted. The assembly meets by itself for the vote on the tenth working day, not after five days.
    [LO:1985:5 art. 197] «Ningún concejal puede firmar durante su mandato más de una moción de censura. A dichos efectos no se tomarán en consideración aquellas mociones que no hubiesen sido tramitadas por no reunir los requisitos previstos en la letra b) del apartado 1 de este artículo.» «quedando el Pleno automáticamente convocado para las doce horas del décimo día hábil siguiente al de su registro» -/
def maySignAgainInCity (signedInThisMandate processed : Bool) : Bool := !(signedInThisMandate && processed)

/-- With 25 members, four can table it by the usual share of the regions; in Ceuta thirteen must. -/
theorem city_needs_more : maySign .murcia 25 4 = true ∧ maySignInCity 25 12 = false ∧ maySignInCity 25 13 = true := by decide

end SpanishLaw.Constitution.RegionalCensure
