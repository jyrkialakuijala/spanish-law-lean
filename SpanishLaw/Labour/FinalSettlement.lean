import SpanishLaw.Labour.Wages
import SpanishLaw.Labour.Severance

/-!
# What is owed when a contract of employment ends, and what signing the receipt (*finiquito*) does

The items of the last pay: days worked since the last pay, parts of the extra payments, holidays not taken, compensation. Then the draft, the signature, payment in instalments and the effect of the receipt.
THE STATUTE DOES NOT SAY HOW HOLIDAYS NOT TAKEN ARE PAID: art. 38 only forbids to replace them by money, without an exception for the end of the contract. Other acts take for granted that they are paid then:
the social security act charges contributions on them and makes the unemployment benefit wait for them. The compensation for each kind of end is in `Dismissal`, the time to claim in `Limitation`.

COVERS RDLEG:2015:2 29, 31, 38, 49
COVERS RDLEG:2015:8 147, 268
COVERS CC 1157, 1169
LEFT OUT RDLEG:2015:2 26: what else is wage, pay in kind, supplements, see `Wages`
LEFT OUT RDLEG:2000:5 7, 22: the other offences, see `LabourSanctions`
LEFT OUT RDLEG:2015:5 50: holidays of civil servants, see `Public/CivilService`
LEFT OUT RDLEG:2015:2 29: advances, forms and commission, see `Wages`
LEFT OUT RDLEG:2015:2 31: extra payments spread over the months, see `Wages.mayProrate`
LEFT OUT RDLEG:2015:2 38: dates of the holidays, and holidays kept by sickness, see `RestAndHolidays`
LEFT OUT RDLEG:2015:2 49: grounds for the end and their compensation, see `Dismissal`
LEFT OUT RDLEG:2015:8 147: wages by the day that include holidays by law, and the other items of the base
LEFT OUT RDLEG:2015:8 268: times to ask for the benefit, see `Unemployment`
-/

namespace SpanishLaw.Labour.FinalSettlement

open SpanishLaw.Core

/-! ## Holidays not taken -/

/-- Whether money can take the place of holidays not taken.
    While the contract runs: no. [RDLEG:2015:2 art. 38] «El periodo de vacaciones anuales retribuidas, no sustituible por compensación económica»
    At its end the Statute is silent, and the social security act speaks of them as paid: [RDLEG:2015:8 art. 147] «Las percepciones correspondientes a vacaciones anuales devengadas y no disfrutadas y que sean retribuidas a la finalización de la relación laboral serán objeto de liquidación y cotización complementaria»
    [RDLEG:2000:5 art. 22] «No proceder dentro del plazo reglamentario al alta y cotización por los salarios de tramitación y por las vacaciones devengadas y no disfrutadas antes de la extinción de la relación laboral.»
    Reading adopted: they are paid at the end, for the holidays are paid ones and can no longer be taken. `RestAndHolidays.moneyForHolidays` keeps to the letter of art. 38 and answers `none`. For civil servants an act says it expressly:
    [RDLEG:2015:5 art. 50] «en los casos de conclusión de la relación de servicios de los funcionarios públicos por causas ajenas a la voluntad de estos, tendrán derecho a solicitar el abono de una compensación económica por las vacaciones devengadas y no disfrutadas» -/
def holidaysPaidInMoney (contractEnded : Bool) : Bool := contractEnded

/-- Articles on the pay for holidays not taken: whether they say that it is owed. The first one does, for civil servants only. -/
def saysItIsOwed : String → Bool
  | "RDLEG:2015:5 art. 50" => true
  | _ => false

/-- FINDING: three acts deal with the pay for holidays not taken (contributions on it, a fine if these are not paid, the wait for unemployment benefit) and none grants it to an employee; the Statute forbids to replace holidays by money and forgets the end of the contract. The claim rests on a reading. -/
theorem no_act_grants_it : ∀ a ∈ ["RDLEG:2015:2 art. 38", "RDLEG:2015:8 art. 147", "RDLEG:2015:8 art. 268", "RDLEG:2000:5 art. 22"], saysItIsOwed a = false := by decide

/-- Holidays earned and not taken, in hundredths of a day. `daysOfService`: from 1 January, or the later first day, to the end; `yearly`: calendar days for a whole year, thirty at least ([RDLEG:2015:2 art. 38] «En ningún caso la duración será inferior a treinta días naturales.»); `taken`: whole days.
    Reading adopted: a part of a year gives a part of the holidays; no text of the Statute says so. The year is counted with 365 days, and days taken too many give nothing back here: whether they can be deducted no text says. -/
def untakenHundredths (yearly daysOfService taken : Nat) : Nat := 100 * yearly * min daysOfService 365 / 365 - 100 * taken

/-- Pay for them: the pay of a day is the 365th part of the yearly pay with the extra payments, as for the compensation (`Severance`); no text fixes it, a collective agreement can. -/
def holidayPay (annualPay : NatCents) (hundredths : Nat) : NatCents := annualPay * hundredths / 36500

/-- Contract ended on 30 June (181 days), ten days taken, 21,900 euros a year: 4.87 days, 292.20 euros. -/
theorem holiday_example : untakenHundredths 30 181 10 = 487 ∧ holidayPay (euros 21900) 487 = 29220 := by decide

/-- Whoever has taken all has nothing to come. -/
theorem all_taken (y d t : Nat) (h : y ≤ t) : untakenHundredths y d t = 0 := by
  unfold untakenHundredths
  have a : 100 * y * min d 365 / 365 ≤ 100 * y := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 365]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  omega

/-- The days of these holidays put off the benefit, whether or not the employer pays them; it runs from that day only if it is asked for in the fifteen days after them (`Unemployment`). [RDLEG:2015:8 art. 268] «la situación legal de desempleo y el nacimiento del derecho a las prestaciones se producirá una vez transcurrido dicho período» «El citado período deberá constar en el certificado de empresa a estos efectos.» They are days of contribution, in one block after the end: [RDLEG:2015:8 art. 147] «comprenderán los días de duración de las vacaciones, aun cuando alcancen también el siguiente mes natural o se inicie una nueva relación laboral durante los mismos» -/
def benefitFrom (lastDay : Date) (untakenDays : Nat) : Date := (lastDay.addDays 1).addDays untakenDays

/-! ## The items together -/

structure Items where
  monthly : NatCents
  /-- Days of the last month, of thirty, not yet paid. -/
  daysOfMonth : Nat
  /-- Each extra payment, and days run of the period in which each is earned (of 365), for those not spread over the months. -/
  extras : List (NatCents × Nat)
  annualPay : NatCents
  untakenHundredths : Nat
  /-- By the kind of end: `Dismissal`, `Severance`. -/
  compensation : NatCents
  /-- Wages of earlier months still owed. Costs to be refunded and other sums that are no wage come on top and are not here. -/
  arrears : NatCents
  deriving DecidableEq, Repr

/-- Parts of the extra payments. [RDLEG:2015:2 art. 31] «El trabajador tiene derecho a dos gratificaciones extraordinarias al año» Reading adopted: earned day by day over the year before each payment; the agreement can fix another period, and the Statute says nothing of a contract that ends in between. -/
def Items.extraParts (i : Items) : NatCents := (i.extras.map fun e => e.1 * min e.2 365 / 365).sum

/-- The whole sum, before taxes and contributions of the worker. The month is counted with thirty days (reading adopted). -/
def Items.total (i : Items) : NatCents :=
  i.monthly * i.daysOfMonth / 30 + i.extraParts + holidayPay i.annualPay i.untakenHundredths + i.compensation + i.arrears

/-- Part that is wage: late, it bears ten per cent (`Wages.lateInterest`), which the compensation does not. [RDLEG:2015:2 art. 26] «No tendrán la consideración de salario» «las indemnizaciones correspondientes a traslados, suspensiones o despidos» [RDLEG:2015:2 art. 29] «El interés por mora en el pago del salario será el diez por ciento de lo adeudado.» -/
def Items.wagePart (i : Items) : NatCents := i.total - i.compensation

/-- Worker with 1,500 euros a month and two extra payments of the same, 21,000 a year, who leaves on 30 June 2026 after half a month unpaid; ten days of holiday left; no compensation because it was the worker's own decision. -/
def example_ : Items := ⟨euros 1500, 15, [(euros 1500, 181)], euros 21000, 1000, 0, 0⟩
theorem total_example : example_.extraParts = 74383 ∧ example_.total = 75000 + 74383 + 57534 ∧ example_.wagePart = example_.total := by decide

/-- Leaving by one's own will costs the compensation, never the rest. -/
theorem resignation_keeps_the_rest (i : Items) : ({ i with compensation := 0 } : Items).total = i.wagePart := by
  simp only [Items.wagePart, Items.total, Items.extraParts, Nat.add_zero]
  rw [Nat.add_right_comm _ i.compensation i.arrears, Nat.add_sub_cancel]

/-! ## Draft, signature, payment -/

/-- Whether the employer kept to the form. [RDLEG:2015:2 art. 49] «El empresario, con ocasión de la extinción del contrato, al comunicar a los trabajadores la denuncia, o, en su caso, el preaviso de la extinción del mismo, deberá acompañar una propuesta del documento de liquidación de las cantidades adeudadas.»
    «El trabajador podrá solicitar la presencia de un representante legal de los trabajadores en el momento de proceder a la firma del recibo del finiquito, haciéndose constar en el mismo el hecho de su firma en presencia de un representante legal de los trabajadores, o bien que el trabajador no ha hecho uso de esta posibilidad.» «Si el empresario impidiese la presencia del representante en el momento de la firma, el trabajador podrá hacerlo constar en el propio recibo, a los efectos oportunos.» -/
structure Signing where
  draftWithNotice : Bool
  askedForRepresentative : Bool
  representativePresent : Bool
  /-- The receipt says that he was there, or that the worker did not ask for him. -/
  statedInReceipt : Bool
  deriving DecidableEq, Repr
def Signing.inOrder (s : Signing) : Bool := s.draftWithNotice && s.statedInReceipt && (!s.askedForRepresentative || s.representativePresent)

/-- Art. 49.2 names no consequence for the validity of the receipt when the draft or the representative was missing: only that the worker may note it. The one sanction is a fine for a serious offence of the employer. `none`: the effect on the receipt is not in the text. [RDLEG:2000:5 art. 7] «El incumplimiento de las obligaciones establecidas en materia de tramitación de los recibos de finiquito.» -/
def receiptVoidForForm (s : Signing) : Option Bool := if s.inOrder then some false else none
/-- FINDING: for a receipt signed without draft and without the representative asked for, the act names no effect. -/
theorem no_effect_named : receiptVoidForForm ⟨false, true, false, false⟩ = none := by decide

/-- When the sums are due. The Statute has no day of its own for the last pay, but the period of the wage cannot be longer than a month: [RDLEG:2015:2 art. 29] «se harán puntual y documentalmente en la fecha y lugar convenidos o conforme a los usos y costumbres» Reading adopted: `agreed`, else the day of the end, since nothing is left to wait for. -/
def dueOn (ended : Date) (agreed : Option Date) : Date := agreed.getD ended

/-- Whether the employer can pay in instalments: only if the worker agrees. The Statute says nothing on it. [CC art. 1169] «A menos que el contrato expresamente lo autorice, no podrá compelerse al acreedor a recibir parcialmente las prestaciones en que consista la obligación.» What is certain must be paid while the rest is in dispute, if the worker asks: «podrá exigir el acreedor y hacer el deudor el pago de la primera sin esperar a que se liquide la segunda» -/
def instalmentsAllowed (workerAgrees : Bool) : Bool := workerAgrees
def dueNow (certain _inDispute : NatCents) : NatCents := certain

/-- An agreement on instalments: what is open on a day. A receipt signed for the whole when only a part was paid does not pay the rest: [CC art. 1157] «No se entenderá pagada una deuda sino cuando completamente se hubiese entregado la cosa» -/
def open_ (total : NatCents) (paid : List NatCents) : NatCents := total - paid.sum
theorem first_instalment_does_not_settle : open_ (euros 3000) [euros 1000] = euros 2000 ∧ open_ (euros 3000) [euros 1000, euros 1000, euros 1000] = 0 := by decide

/-! ## Effect of the receipt -/

/-- What the paper that the worker signed says. -/
inductive Receipt where
  /-- *Received the sum of ...* -/
  | sumReceived
  /-- *... and has nothing more to claim*. -/
  | nothingMoreToClaim
  /-- *Not in agreement*, or a like reserve. -/
  | withReserve
  deriving DecidableEq, Repr

/-- What the worker may later claim. -/
inductive LaterClaim where
  /-- Sums that mandatory law gives, or a collective agreement as rights that cannot be given up, and that were not paid. -/
  | mandatoryRight
  /-- Sums above the minimum, from the contract, in dispute at the signature. -/
  | contractualInDispute
  /-- That the dismissal was unlawful. -/
  | challengeDismissal
  deriving DecidableEq, Repr

/-- Whether the claim is still open after the signature; `none`: for the court. The Statute gives the receipt no effect. What it says is a limit: [RDLEG:2015:2 art. 3] «Los trabajadores no podrán disponer válidamente, antes o después de su adquisición, de los derechos que tengan reconocidos por disposiciones legales de derecho necesario. Tampoco podrán disponer válidamente de los derechos reconocidos como indisponibles por convenio colectivo.»
    Reading adopted: words without a dispute settled bind to nothing beyond the sum: a settlement needs that each side gives something, [CC art. 1809] «dando, prometiendo o reteniendo cada una alguna cosa» Whether the end of the contract was accepted by the signature is a question of intention: [CC art. 1281] «Si los términos de un contrato son claros y no dejan duda sobre la intención de los contratantes, se estará al sentido literal de sus cláusulas.» The times to claim go on running (`Limitation`): a year for sums, twenty working days for the dismissal. -/
def Receipt.leavesOpen (r : Receipt) (c : LaterClaim) : Option Bool :=
  match r, c with
  | .sumReceived, _ | .withReserve, _ | _, .mandatoryRight => some true
  | .nothingMoreToClaim, _ => none

/-- No formula takes away what mandatory law gives. -/
theorem minimum_survives_every_receipt (r : Receipt) : r.leavesOpen .mandatoryRight = some true := by cases r <;> rfl
/-- A reserve keeps everything open. -/
theorem reserve_keeps_all (c : LaterClaim) : Receipt.withReserve.leavesOpen c = some true := by cases c <;> rfl

end SpanishLaw.Labour.FinalSettlement
