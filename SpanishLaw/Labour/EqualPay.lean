import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Pay transparency between women and men

Real Decreto 902/2020 in the wording in force from 19 November 2026 (Real Decreto-ley 39/2026): register, audit, right to be told, report on the pay gap. The duty of equal pay itself is in `Wages`.

COVERS RD:2020:902 1-13, dt-unica, dt-2
LEFT OUT RD:2020:902 1, 2, 3, 4, 5, 8, 9: purpose, how posts are valued, contents of register and audit
LEFT OUT RD:2020:902 6, 7: groups of posts of equal value, shorter life of an audit
LEFT OUT RD:2020:902 dt-unica: audits came in step by step with the plans, by 2022; see `EqualityPlans.graceUntil`
LEFT OUT RDLEG:2015:2 28: the duty of equal pay; see `Wages`
CHANGES ON 2027-06-08 RD:2020:902 dt-2: first report of the pay gap by firms of 150 workers or more
-/

namespace SpanishLaw.Labour.EqualPay

open SpanishLaw.Core

/-! ## Gap -/

/-- The gap in basis points of the men's average; negative if women earn more. `none` without men's pay.
    [RD:2020:902 art. 2-bis] «la diferencia entre las retribuciones medias de las mujeres y de los hombres que trabajan para una misma empresa, expresada como un porcentaje de las retribuciones medias de los trabajadores de sexo masculino, tanto en cómputo anual como por
    hora de trabajo» -/
def gapBps (women men : NatCents) : Option Int := if men = 0 then none else some (((men : Int) - women) * 10000 / men)

/-- Whether the register must hold a justification: the average of one sex above that of the other, in a firm of fifty or more; and, in a firm with a pay audit (`hasAudit`, that is, with an equality plan), also the median. Reading adopted for a firm below fifty with a voluntary plan: it must justify from 25 per cent, as the article on firms with an audit names no size.
    Nothing to compare if one sex is not there at all.
    [RD:2020:902 art. 6] «Las empresas que lleven a cabo auditorías retributivas» «tendrán un registro retributivo con las siguientes peculiaridades respecto del artículo 5.2»
    [RD:2020:902 art. 6] «cuando la media aritmética o la mediana de las retribuciones totales en la empresa de las personas trabajadoras de un sexo sea superior a las del otro en, al menos, un veinticinco por ciento o en un cinco por ciento en empresas de cien o más
    personas trabajadoras»
    [RDLEG:2015:2 art. 28] «Cuando en una empresa con al menos cincuenta personas trabajadoras, el promedio de las retribuciones de las personas de un sexo sea superior al promedio de las del otro en un veinticinco por ciento o más» -/
def above (percent : Nat) (a b : NatCents) : Bool := decide (0 < a) && decide (0 < b) && (decide ((100 + percent) * b ≤ 100 * a) || decide ((100 + percent) * a ≤ 100 * b))

def justificationNeeded (workers : Nat) (hasAudit : Bool) (averageWomen averageMen medianWomen medianMen : NatCents) : Bool :=
  let percent := if 100 ≤ workers then 5 else 25
  ((decide (50 ≤ workers) || hasAudit) && above percent averageWomen averageMen) || (hasAudit && above percent medianWomen medianMen)

/-- The measure is taken from the lower pay for the justification and from the men's pay for the gap. Men 125 and women 100 are 25 per cent apart in the first and 20 in the second. -/
theorem two_yardsticks : above 25 12500 10000 = true ∧ gapBps 10000 12500 = some 2000 := by decide

/-- A justification in the register does not answer a claim.
    [RD:2020:902 art. 12] «sin que pueda aplicarse para descartar la existencia de indicios de discriminación» -/
def justificationDefeatsSigns (_written : Bool) : Bool := false

/-! ## Register and audit -/

/-- Every firm keeps a register, managers included; the size plays no part.
    [RD:2020:902 art. 5] «todas las empresas deben tener un registro retributivo de toda su plantilla, incluido el personal directivo y los altos cargos» «deberán conservarse por la empresa durante un plazo de cuatro años» «con una antelación de al menos diez días» -/
def registerNeeded (_workers : Nat) : Bool := true
def consultRepresentativesBy (drawnUp : Date) : Date := drawnUp.addDays (-10)
def keepRegisterUntil (made : Date) : Date := made.addYears 4

/-- What a worker sees: the whole goes to the representatives; without them, only the differences in per cent.
    [RD:2020:902 art. 5] «la información que se facilitará por parte de la empresa se limitará a las diferencias porcentuales que existieran en las retribuciones promediadas de hombres y mujeres» «independientemente del derecho de esta última a conocer su contenido
    íntegro» -/
inductive Access where
  | wholeRegister | percentagesOnly
  deriving DecidableEq, Repr
def access (askedByRepresentatives : Bool) : Access := if askedByRepresentatives then .wholeRegister else .percentagesOnly

/-- An audit is part of the equality plan, whether the plan is due or voluntary; unjustified differences found must be mended within six months.
    [RD:2020:902 art. 7] «Las empresas que elaboren un plan de igualdad deberán incluir en el mismo una auditoría retributiva» «tendrá la vigencia del plan de igualdad del que forma parte, salvo que se determine otra inferior en el mismo»
    [RD:2020:902 art. 8] «estas diferencias se subsanen en un plazo razonable, que en ningún caso puede ser superior a seis meses» -/
def auditNeeded (hasPlan : Bool) : Bool := hasPlan

/-- Latest day to mend; the reasonable time may be shorter.
    [RD:2020:902 art. 11] «la empresa deberá corregirlas en un plazo razonable, que en ningún caso podrá ser superior a seis meses» -/
def mendBy (found : Date) : Date := found.addMonths 6

/-! ## Right to be told -/

inductive Asker where
  | worker | representatives | institute
  /-- somebody who left the firm on that day -/
  | formerWorker (left : Date)
  deriving DecidableEq, Repr

/-- Once a year, or when changes justify it.
    [RD:2020:902 art. 10] «una vez al año o cuando se produzcan cambios que lo justifiquen, directamente por la persona trabajadora, así como a través de la representación legal de las personas trabajadoras y, en su caso, a través de Instituto de las Mujeres» «siempre que la
    solicitud se formule en el plazo de un año desde la fecha del cese» -/
def mayAsk (a : Asker) (asked : Date) (alreadyAskedThisYear changesJustify : Bool) : Bool :=
  (!alreadyAskedThisYear || changesJustify) && match a with
    | .formerWorker l => decide (asked ≤ l.addYears 1)
    | _ => true

/-- Last day for the answer; the time must be reasonable and may so be shorter.
    [RD:2020:902 art. 10] «dentro de un plazo razonable y, en todo caso, en los dos meses siguientes a la fecha de la recepción de la primera solicitud» -/
def answerDue (received : Date) : Date := received.addMonths 2

/-- Last day for clarifications: fifteen days from the request for them, and never after the two months from the first request, which cover them too. `none`: the request for clarification came when the two months were over; the two rules cannot both be kept.
    [RD:2020:902 art. 10] «recibir una respuesta motivada en el plazo de quince días desde la recepción de la solicitud de aclaración» «deberá facilitar la información, aclaraciones o detalles solicitados por escrito dentro de un plazo razonable y, en todo caso, en los dos meses siguientes a la fecha de la recepción de la primera solicitud» -/
def clarificationDue (firstReceived clarificationReceived : Date) : Option Date :=
  if clarificationReceived ≤ answerDue firstReceived then some (Date.min (clarificationReceived.addDays 15) (answerDue firstReceived)) else none

/-- FINDING: the two months of article 10.4 run from the first request also for clarifications. If the firm answers on their last day and the worker asks the next day what the figures mean, the outer limit is already over, while article 10.2 gives fifteen days. -/
theorem clarification_after_the_end : answerDue ⟨2027, 1, 10⟩ = ⟨2027, 3, 10⟩ ∧ clarificationDue ⟨2027, 1, 10⟩ ⟨2027, 3, 11⟩ = none ∧ clarificationDue ⟨2027, 1, 10⟩ ⟨2027, 3, 1⟩ = some ⟨2027, 3, 10⟩ := by decide

/-- The firm may ask that figures about others be used only to claim equal pay; one's own pay is free to tell.
    [RD:2020:902 art. 10] «información distinta de la relativa a su propia persona que esta información sea utilizada exclusivamente para fines relacionados con el ejercicio de su derecho a la igualdad retributiva» -/
def mayTell (ownPay toClaimEqualPay firmAskedForLimit : Bool) : Bool := ownPay || toClaimEqualPay || !firmAskedForLimit

/-- A clause that forbids a worker to tell what he earns is void.
    [RDLEG:2015:2 art. 28] «Se entenderán nulas y sin efectos todas las cláusulas contractuales que impidan a las personas trabajadoras la divulgación de información sobre su retribución.» -/
def secrecyClauseValid (coversOwnPay : Bool) : Bool := !coversOwnPay

/-- What every firm must tell unasked: the criteria for pay and pay levels, and from fifty workers on those for progression too, if there is any. Criteria set by the collective agreement may be told by pointing to its articles.
    [RD:2020:902 art. 3] «Las empresas pondrán a disposición de su personal y de su representación legal, de manera comprensible y asegurando el fácil acceso, los criterios que utilizan» «mediante la remisión expresa a los preceptos específicos del convenio» «Las empresas de cincuenta o más personas trabajadoras deberán poner a disposición información sobre los criterios de
    progresión retributiva, de estar prevista su aplicación»
    [RD:2020:902 art. 10] «Las empresas informarán, al menos una vez al año, a todo su personal del derecho a solicitar y recibir la información» -/
def progressionCriteriaTold (workers : Nat) (progressionForeseen : Bool) : Bool := decide (50 ≤ workers) && progressionForeseen

/-! ## Report on the gap -/

/-- Years between reports.
    [RD:2020:902 art. 11] «Las empresas de 50 o más personas trabajadoras deberán facilitar a la Comisión» «La información anterior se facilitará anualmente, respecto del año natural anterior, en las empresas con 250 o más personas trabajadoras; o cada tres años, respecto de
    los tres años anteriores, en las empresas de entre 50 y 249 personas trabajadoras.» -/
def reportEveryYears (workers : Nat) : Option Nat := if 250 ≤ workers then some 1 else if 50 ≤ workers then some 3 else none

/-- First report: before this day.
    [RD:2020:902 art. dt-2] «Antes del 8 de junio de 2027, respecto de las empresas que ocupen a 150 personas trabajadoras o más. b) Antes del 8 de junio de 2031, respecto de las empresas que ocupen entre 50 y 149 personas trabajadoras.» -/
def firstReportBefore (workers : Nat) : Option Date := if 150 ≤ workers then some ⟨2027, 6, 8⟩ else if 50 ≤ workers then some ⟨2031, 6, 8⟩ else none

/-- A firm of 50 to 149 has to inform every three years by article 11, and in a first report only by June 2031, four and a half years after the rule began. -/
theorem small_firms_start_late (w : Nat) (h : 50 ≤ w) (k : w < 150) : reportEveryYears w = some 3 ∧ firstReportBefore w = some ⟨2031, 6, 8⟩ := by
  unfold reportEveryYears firstReportBefore
  constructor
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_left h]

/-- Whoever must report must have begun by a date, and the other way round. -/
theorem report_and_start_agree (w : Nat) : (reportEveryYears w).isSome = (firstReportBefore w).isSome := by
  unfold reportEveryYears firstReportBefore
  repeat' split
  all_goals first | rfl | omega

/-- Part-time work: pay in proportion only where its nature asks for it and a rule says so.
    [RD:2020:902 art. 13] «el principio de proporcionalidad en las retribuciones percibidas resultará de aplicación cuando lo exijan la finalidad o naturaleza de estas y así se establezca por una disposición legal, reglamentaria o por convenio colectivo» -/
def mayBeProportional (natureAsksIt ruleOrAgreementSaysSo : Bool) : Bool := natureAsksIt && ruleOrAgreementSaysSo

/-! ## Worked cases -/

example : justificationNeeded 120 true (euros 20000) (euros 21000) (euros 20000) (euros 20000) = true ∧ justificationNeeded 99 true (euros 20000) (euros 21000) (euros 20000) (euros 20000) = false := by decide
/-- Only the medians are apart: it matters because the firm has an audit. -/
example : justificationNeeded 60 true (euros 20000) (euros 21000) (euros 16000) (euros 20000) = true ∧ justificationNeeded 60 false (euros 20000) (euros 21000) (euros 16000) (euros 20000) = false := by decide
/-- No women in the firm: nothing to justify. -/
example : justificationNeeded 60 true 0 (euros 21000) 0 (euros 20000) = false := by decide
example : mayAsk (.formerWorker ⟨2026, 12, 1⟩) ⟨2027, 12, 1⟩ false false = true ∧ mayAsk (.formerWorker ⟨2026, 12, 1⟩) ⟨2027, 12, 2⟩ false false = false := by decide
example : answerDue ⟨2026, 12, 31⟩ = ⟨2027, 2, 28⟩ := by decide
example : consultRepresentativesBy ⟨2027, 1, 20⟩ = ⟨2027, 1, 10⟩ := by decide

end SpanishLaw.Labour.EqualPay
