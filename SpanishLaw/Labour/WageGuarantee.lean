import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Wage guarantee fund (*Fondo de Garantía Salarial*)

What the fund pays when the employer is insolvent, and until when it can be asked for.

COVERS RDLEG:2015:2 33
LEFT OUT RDLEG:2015:2 33: firms with activity in several states of the European Union (art. 33.9 and 33.10)
LEFT OUT RDLEG:2015:2 33: contributions to the fund, its part in proceedings
LEFT OUT RDLEG:2015:2 33: what the creditors' list must show in insolvency proceedings (first rule of art. 33.3)

`dailyCap` is twice the daily minimum wage with its share of the extra payments. The article does not say how that share is
computed for a day, so it is an input.
-/

namespace SpanishLaw.Labour.WageGuarantee

open SpanishLaw.Core

/-- When the fund pays. [RDLEG:2015:2 art. 33] «el importe de los salarios pendientes de pago a causa de insolvencia o concurso del empresario»
    «cuando, instada la ejecución en la forma establecida por la Ley 36/2011, de 10 de octubre, Reguladora de la Jurisdicción Social, no se consiga
    satisfacción de los créditos laborales» An employer who just does not pay is not enough. -/
def intervenes (declaredInsolvent insolvencyProceedings : Bool) : Bool := declaredInsolvent || insolvencyProceedings

/-- How a debt was acknowledged. -/
inductive Title where
  | judgmentOrOrder
  | judicialConciliation
  /-- Before the office of conciliation, before any case. -/
  | conciliationOutOfCourt
  | administrativeDecision
  | none
  deriving DecidableEq, Repr

/-- Whether the acknowledgement opens the fund, for wages and for compensation: a settlement out of court is enough for the wages and not for the
    compensation. [RDLEG:2015:2 art. 33] «la cantidad reconocida como tal en acto de conciliación o en resolución judicial» «indemnizaciones
    reconocidas como consecuencia de sentencia, auto, acto de conciliación judicial o resolución administrativa» -/
def Title.forWages : Title → Bool
  | .judgmentOrOrder | .judicialConciliation | .conciliationOutOfCourt => true
  | _ => false

def Title.forCompensation : Title → Bool
  | .judgmentOrOrder | .judicialConciliation | .administrativeDecision => true
  | _ => false

theorem settlement_out_of_court : Title.conciliationOutOfCourt.forWages = true ∧ Title.conciliationOutOfCourt.forCompensation = false := by decide

/-- Wages paid by the fund; the debt must be acknowledged (`Title.forWages`). [RDLEG:2015:2 art. 33] «sin que pueda el Fondo abonar, por
    uno u otro concepto, conjunta o separadamente, un importe superior a la cantidad resultante de multiplicar el doble del salario mínimo
    interprofesional diario, incluyendo la parte proporcional de las pagas extraordinarias, por el número de días de salario pendiente de pago, con
    un máximo de ciento veinte días» Wages due during the dismissal case count within the same maximum. -/
def wages (owed : NatCents) (daysUnpaid : Nat) (dailyCap : NatCents) : NatCents := min owed (dailyCap * min daysUnpaid 120)

/-- Why the compensation is owed. -/
inductive Ground where
  /-- Unfair dismissal (art. 56) or an end for the employer's breach (art. 50). -/
  | unfairOrBreach
  /-- Collective or objective dismissal, transfer to another place (arts. 51, 52, 40.1). -/
  | objective
  /-- Rescission after a substantial change (art. 41.3). -/
  | substantialChange
  /-- Household employee (art. 11.2 of Real Decreto 1620/2011). -/
  | household
  /-- End of a fixed-term contract. -/
  | fixedTerm
  deriving DecidableEq, Repr

/-- Longest sum in months of pay. [RDLEG:2015:2 art. 33] «En todos los casos, con el límite máximo de una anualidad, excepto en el supuesto del
    artículo 41.3 de esta norma, en que el límite máximo será de 9 mensualidades y en el del artículo 11.2 del Real Decreto 1620/2011, de 14 de
    noviembre, en que el límite será de 6 mensualidades» -/
def Ground.maxMonths : Ground → Nat
  | .substantialChange => 9
  | .household => 6
  | _ => 12

/-- Days of pay for each year on which the fund counts; `none`: the compensation owed, as it is. [RDLEG:2015:2 art. 33] «El importe de la
    indemnización, a los solos efectos de abono por el Fondo de Garantía Salarial para los casos de despido o extinción de los contratos conforme a
    los artículos 50 y 56, se calculará sobre la base de treinta días por año de servicio, con el límite fijado en el párrafo anterior.» In
    insolvency proceedings: «se calcularán sobre la base de veinte días por año de servicio, con el límite máximo de una anualidad» -/
def Ground.daysPerYear (g : Ground) (insolvencyProceedings : Bool) : Option Nat :=
  if insolvencyProceedings then some 20 else match g with
    | .unfairOrBreach => some 30
    | _ => none

/-- Pay of one day for this purpose. [RDLEG:2015:2 art. 33] «sin que el salario diario, base del cálculo, pueda exceder del doble del salario mínimo
    interprofesional, incluyendo la parte proporcional de las pagas extraordinarias» -/
def dayBase (dailyPay dailyCap : NatCents) : NatCents := min dailyPay dailyCap

/-- Compensation paid by the fund, if the title is good (`Title.forCompensation`). `owed`: the sum acknowledged; `paidByEmployer`: what the employer
    has already paid. [RDLEG:2015:2 art. 33] «el límite de la prestación indemnizatoria a cargo del Fondo se reducirá en la cantidad ya percibida por
    aquellos» This stands among the rules for insolvency proceedings only, so the limit is not reduced in the other cases. A month is taken as the
    twelfth part of 365 days, and a year of service in proportion to its months. Reading adopted: the fund never pays more than is still owed. -/
def compensation (g : Ground) (insolvencyProceedings : Bool) (owed paidByEmployer dailyPay dailyCap : NatCents) (months : Nat) : NatCents :=
  let day := dayBase dailyPay dailyCap
  let ceiling := day * 365 * (if insolvencyProceedings then 12 else g.maxMonths) / 12
  let computed := match g.daysPerYear insolvencyProceedings with
    | some d => day * d * months / 12
    | none => owed
  min (owed - paidByEmployer) (min computed ceiling - if insolvencyProceedings then paidByEmployer else 0)

/-- 13 200 € owed, 3 000 € paid by the employer: the fund adds 10 200 € without insolvency proceedings and 5 000 € in them. -/
theorem part_paid : compensation .unfairOrBreach false (euros 13200) (euros 3000) 5000 9500 96 = euros 10200 ∧
    compensation .unfairOrBreach true (euros 13200) (euros 3000) 5000 9500 96 = euros 5000 := by decide

/-- The fund never pays more than a year of capped pay. -/
theorem at_most_a_year (g : Ground) (i : Bool) (o p d c : NatCents) (m : Nat) : compensation g i o p d c m ≤ c * 365 := by
  have h1 : dayBase d c ≤ c := Nat.min_le_right _ _
  have h2 : (if i then 12 else g.maxMonths) ≤ 12 := by split <;> cases g <;> decide
  have h3 : dayBase d c * 365 * (if i then 12 else g.maxMonths) / 12 ≤ c * 365 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right 365 h1) h2
    calc _ ≤ c * 365 * 12 / 12 := Nat.div_le_div_right this
      _ = c * 365 := Nat.mul_div_cancel _ (by decide)
  unfold compensation
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.min_le_right _ _) h3))

/-- FINDING: the same dismissal is worth a third less with the fund if the employer is in insolvency proceedings than if a court has found him
    insolvent: twenty days for each year against thirty, whatever the judgment awarded. Eight years at 50 € a day: 12 000 € against 8 000 €, and 13
    200 € were owed. -/
theorem insolvency_proceedings_cost :
    compensation .unfairOrBreach false (euros 13200) 0 5000 9500 96 = euros 12000 ∧
    compensation .unfairOrBreach true (euros 13200) 0 5000 9500 96 = euros 8000 := by decide

/-- Wages for 150 days at 60 €: 120 days are paid. -/
theorem wages_example : wages (euros 9000) 150 9500 = euros 9000 ∧ wages (euros 15000) 150 9500 = euros 11400 := by decide

/-- Last day to ask. [RDLEG:2015:2 art. 33] «prescribirá al año de la fecha del acto de conciliación, sentencia, auto o resolución de la autoridad
    laboral en que se reconozca la deuda por salarios o se fijen las indemnizaciones» `restarts`: day of the last act that interrupts the limitation:
    «Tal plazo se interrumpirá por el ejercicio de las acciones ejecutivas o de reconocimiento del crédito en procedimiento concursal y por las demás
    formas legales de interrupción de la prescripción.» -/
def askBy (acknowledged : Date) (restarts : Option Date) : Date := civilExpiry ((restarts.getD acknowledged).max acknowledged) (.years 1)

/-- Answer of the fund to a complete application. -/
inductive Answer where
  | granted | refused
  /-- Granted by silence, within the limits of the article and only to a lawful beneficiary. -/
  | bySilence
  | pending
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 33] «el órgano competente dictará resolución en el plazo máximo de tres meses contados desde la presentación en forma de la
    solicitud» «Transcurrido dicho plazo sin que haya recaído resolución expresa, el solicitante podrá entender estimada por silencio administrativo
    la solicitud de reconocimiento de las obligaciones con cargo al Fondo, sin que en ningún caso pueda obtenerse por silencio el reconocimiento de
    obligaciones en favor de personas que no puedan ser legalmente beneficiarias o por cuantía superior a la que resulte por aplicación de los
    límites previstos» «La resolución expresa posterior al vencimiento del plazo solo podrá dictarse de ser confirmatoria del reconocimiento de la
    obligación, en favor de personas que puedan ser legalmente beneficiarias y dentro de los límites previstos en los apartados anteriores.» A late
    refusal therefore counts for nothing. -/
def answer (p : Place) (applied today : Date) (decision : Option (Date × Bool)) : Answer :=
  let last := adminExpiry p applied (.months 3)
  match decision with
  | some (d, grant) =>
      if d ≤ last then (if d ≤ today then (if grant then .granted else .refused) else .pending)
      else if last < today then (if grant && decide (d ≤ today) then .granted else .bySilence) else .pending
  | none => if last < today then .bySilence else .pending

/-- Last day to sue over the decision of the fund. `notified`: day on which it was notified; without it the time runs from the day on which the
    application counts as granted. [RDLEG:2015:2 art. 33] «en el plazo de dos meses contados desde el día siguiente al de la notificación si el acto
    fuera expreso; si no lo fuera, dicho plazo se contará a partir del día siguiente a aquel en que deba entenderse estimada la solicitud» Reading
    adopted: from date to date, calendar months; the granting day is the first after the three months. -/
def sueBy (p : Place) (applied : Date) (notified : Option Date) : Date :=
  civilExpiry (notified.getD ((adminExpiry p applied (.months 3)).addDays 1)) (.months 2)

/-- What a grant by silence is worth. -/
def silenceWorth (asked limit : NatCents) (lawfulBeneficiary : Bool) : NatCents := if lawfulBeneficiary then min asked limit else 0

/-- Asked on 10 February 2027; a refusal of 1 June changes nothing, one of 5 May does. -/
theorem silence_example :
    answer .plain ⟨2027, 2, 10⟩ ⟨2027, 6, 2⟩ (some (⟨2027, 6, 1⟩, false)) = .bySilence ∧
    answer .plain ⟨2027, 2, 10⟩ ⟨2027, 6, 2⟩ (some (⟨2027, 5, 5⟩, false)) = .refused ∧
    answer .plain ⟨2027, 2, 10⟩ ⟨2027, 5, 10⟩ none = .pending := by decide

end SpanishLaw.Labour.WageGuarantee
