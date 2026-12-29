import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# General Tax Act: paying late, interest, surcharges, periods for payment, limitation

What a taxpayer pays who files or pays late, until when a notified tax can be paid, and when the rights of the administration and
of the taxpayer lapse. Who else is liable is in `TaxLiability`, procedures and appeals in `TaxProcedures`, penalties in `TaxPenalties`.

COVERS L:2003:58 26, 27, 28, 62, 65-70, 161
LEFT OUT L:2003:58 26: par. 2, letters a), c), d), e), f) (list of cases); par. 5, new assessment after an annulled one
LEFT OUT L:2003:58 27: par. 2, interest on assessments made after a late declaration; par. 3, not paid when filed, which is in `executivePeriodStarts`
LEFT OUT L:2003:58 28: par. 6, claims of other States
LEFT OUT L:2003:58 62: pars. 4, 6, 7, 8 and 9: stamped paper, claims of other States, customs, suspension against the refund of another person
LEFT OUT L:2003:58 65: pars. 3, 5 and 6: security, enforcement while a request is pending, claims of other States
LEFT OUT L:2003:58 66-bis: par. 2, scope of an inspection, and par. 3, duty to hand in old returns
LEFT OUT L:2003:58 67: par. 1, start for refunds, and two taxes that exclude each other; the start day is an input for these rights
LEFT OUT L:2003:58 68: pars. 2 to 5, acts that interrupt for the other rights; par. 7, restart after insolvency and courts, whose day is an input; par. 9
LEFT OUT L:2003:58 161: par. 2, insolvency
-/

namespace SpanishLaw.Tax.GeneralTax

open SpanishLaw.Core

/-! ## Interest for late payment -/

/-- Interest rates in millionths, since the statutory rate has four decimals of a percent: 40625 is 4.0625 per cent. -/
abbrev Millionths := Nat

/-- [L:2003:58 art. 26] «El interés de demora será el interés legal del dinero vigente a lo largo del período en el que aquél resulte
    exigible, incrementado en un 25 por ciento, salvo que la Ley de Presupuestos Generales del Estado establezca otro diferente. No
    obstante, en los supuestos de aplazamiento, fraccionamiento o suspensión de deudas garantizadas en su totalidad mediante aval
    solidario de entidad de crédito o sociedad de garantía recíproca o mediante certificado de seguro de caución, el interés de demora
    exigible será el interés legal.»
    The legal interest of the year is an input. `budgetRate` is another rate set by a budget act. -/
def defaultRate (legal : Millionths) (budgetRate : Option Millionths) (bankGuaranteed : Bool) : Millionths :=
  if bankGuaranteed then legal else budgetRate.getD (legal * 125 / 100)

/-- Rates fixed for 2023, the last ones that a budget act states.
    [L:2022:31 art. da-42] «este queda establecido en el 3,25 por ciento hasta el 31 de diciembre del año 2023» «el interés de demora a que se
    refiere al artículo 26.6 de la Ley 58/2003, de 17 de diciembre, General Tributaria, será el 4,0625 por ciento»
    For later days no figure is given here: the rate must be put in. The texts at hand hold no later budget act and no decree-law that fixes or extends these
    rates. Whether they go on with the budget is a question of [CE art. 134] «se considerarán automáticamente prorrogados los Presupuestos del ejercicio
    anterior hasta la aprobación de los nuevos», against the end day that the provision itself names; see `SpanishLaw.Civil.Interest`. -/
def legal2023 : Millionths := 32500
def default2023 : Millionths := 40625

/-- The rate that the budget act names is the one that the General Tax Act would give without it. -/
theorem budget_rate_agrees : defaultRate legal2023 none false = default2023 := by decide

theorem guarantee_never_dearer (legal : Millionths) : defaultRate legal none true ≤ defaultRate legal none false := by
  have h : legal ≤ legal * 125 / 100 := by have : (legal : Nat) = legal := rfl; dsimp only [Millionths] at *; omega
  simpa [defaultRate] using h

/-- Interest of a number of days, rounded down to the cent. How many days the year counts is not said by the article and is an input.
    [L:2003:58 art. 26] «El interés de demora se calculará sobre el importe no ingresado en plazo o sobre la cuantía de la devolución
    cobrada improcedentemente, y resultará exigible durante el tiempo al que se extienda el retraso del obligado, salvo lo dispuesto en el
    apartado siguiente.» «La exigencia del interés de demora tributario no requiere la previa intimación de la Administración ni la
    concurrencia de un retraso culpable en el obligado.» -/
def interest (amount : NatCents) (rate : Millionths) (days daysInYear : Nat) : NatCents :=
  amount * rate * days / (1000000 * daysInYear)

/-- What the administration was late to decide. -/
inductive LateDecision where
  | assessment | setOffRequest
  /-- An appeal; `suspended`: enforcement of the act was suspended. -/
  | appeal (suspended : Bool)
  | deferralRequest
  deriving DecidableEq, Repr

/-- Whether interest stops when the administration itself lets the time limit pass, until it decides or the implied decision is appealed.
    [L:2003:58 art. 26] «No se exigirán intereses de demora desde el momento en que la Administración tributaria incumpla por causa imputable
    a la misma alguno de los plazos fijados en esta ley para resolver hasta que se dicte dicha resolución o se interponga recurso contra
    la resolución presunta.» «siempre que, en este último caso, se haya acordado la suspensión del acto recurrido. Lo dispuesto en este
    apartado no se aplicará al incumplimiento del plazo para resolver las solicitudes de aplazamiento o fraccionamiento del pago.» -/
def interestStops : LateDecision → Bool
  | .assessment | .setOffRequest => true
  | .appeal suspended => suspended
  | .deferralRequest => false

/-! ## Filing late without being asked -/

/-- Complete months between the last day for filing and the day of filing, counted up to twelve. Reading adopted: a month is complete on
    the day with the same number (deadline 20 April, one month complete on 20 May). -/
def completeMonths (deadline filed : Date) : Nat :=
  (List.range 12).countP fun n => decide (deadline.addMonths (n + 1) ≤ filed)

/-- Surcharge for a return filed late without a prior request.
    [L:2003:58 art. 27] «El recargo será un porcentaje igual al 1 por ciento más otro 1 por ciento adicional por cada mes completo de retraso con
    que se presente la autoliquidación o declaración respecto al término del plazo establecido para la presentación e ingreso.» «Si la
    presentación de la autoliquidación o declaración se efectúa una vez transcurridos 12 meses desde el término del plazo establecido para la
    presentación, el recargo será del 15 por ciento y excluirá las sanciones que hubieran podido exigirse.» -/
def lateFilingBps (deadline filed : Date) : Nat :=
  if filed ≤ deadline then 0
  else if filed ≤ deadline.addMonths 12 then 100 + 100 * completeMonths deadline filed
  else 1500

/-- First day for which interest is due beside the surcharge, if any.
    [L:2003:58 art. 27] «En estos casos, se exigirán los intereses de demora por el período transcurrido desde el día siguiente al término de los
    12 meses posteriores a la finalización del plazo establecido para la presentación hasta el momento en que la autoliquidación o
    declaración se haya presentado.» «excluirá las sanciones que hubieran podido exigirse y los intereses de demora devengados hasta la
    presentación de la autoliquidación o declaración» -/
def lateFilingInterestFrom (deadline filed : Date) : Option Date :=
  if deadline.addMonths 12 < filed then some ((deadline.addMonths 12).addDays 1) else none

theorem completeMonths_le (deadline filed : Date) : completeMonths deadline filed ≤ 12 := by
  have := List.countP_le_length (p := fun n => decide (deadline.addMonths (n + 1) ≤ filed)) (l := List.range 12)
  simpa [completeMonths] using this

/-- Whoever files later never has a lower surcharge, and it never exceeds fifteen per cent. -/
theorem later_never_cheaper (deadline a b : Date) (h : a ≤ b) :
    lateFilingBps deadline a ≤ lateFilingBps deadline b ∧ lateFilingBps deadline b ≤ 1500 := by
  have m : completeMonths deadline a ≤ completeMonths deadline b := by
    unfold completeMonths
    apply List.countP_mono_left
    intro x _ hx
    simp only [decide_eq_true_eq] at *
    exact Date.le_trans hx h
  have ca := completeMonths_le deadline a
  have cb := completeMonths_le deadline b
  unfold lateFilingBps
  by_cases h1 : b ≤ deadline
  · have h2 : a ≤ deadline := Date.le_trans h h1
    simp [h1, h2]
  · by_cases h3 : b ≤ deadline.addMonths 12
    · have h4 : a ≤ deadline.addMonths 12 := Date.le_trans h h3
      simp only [h1, h3, h4, ite_true, ite_false]
      constructor
      · split <;> omega
      · omega
    · simp only [h1, h3, ite_false]
      refine ⟨?_, Nat.le_refl _⟩
      split
      · omega
      · split <;> omega

/-- The step after twelve months: on the last day of the twelfth month 13 per cent without interest, the next day 15 per cent and
    interest begins. There is no fourteen per cent. -/
theorem step_after_a_year :
    lateFilingBps ⟨2025, 7, 21⟩ ⟨2025, 7, 22⟩ = 100 ∧
    lateFilingBps ⟨2025, 7, 21⟩ ⟨2025, 8, 21⟩ = 200 ∧
    lateFilingBps ⟨2025, 7, 21⟩ ⟨2026, 7, 21⟩ = 1300 ∧
    lateFilingInterestFrom ⟨2025, 7, 21⟩ ⟨2026, 7, 21⟩ = none ∧
    lateFilingBps ⟨2025, 7, 21⟩ ⟨2026, 7, 22⟩ = 1500 ∧
    lateFilingInterestFrom ⟨2025, 7, 21⟩ ⟨2026, 7, 22⟩ = some ⟨2026, 7, 22⟩ := by decide

/-- Facts that decide whether the surcharge replaces penalties. -/
structure LateReturn where
  /-- An act of the administration on this debt of which the taxpayer had formal knowledge came first. -/
  priorRequest : Bool
  /-- The late self-assessment names the period and contains only its data. -/
  namesPeriod : Bool
  /-- Repairs in other periods what the administration corrected in one, and all four conditions of art. 27.2 hold. -/
  followsRegularization : Bool
  deriving DecidableEq, Repr

inductive LateRegime where
  /-- Surcharge of art. 27, no penalty. -/
  | surcharge
  /-- Neither surcharge nor penalty. -/
  | exempt
  /-- The surcharge does not apply: penalties are possible, see `TaxPenalties`. -/
  | penalties
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 27] «se considera requerimiento previo cualquier actuación administrativa realizada con conocimiento formal del obligado
    tributario conducente al reconocimiento, regularización, comprobación, inspección, aseguramiento o liquidación de la deuda tributaria»
    «Para que pueda ser aplicable lo dispuesto en este artículo, las autoliquidaciones extemporáneas deberán identificar expresamente el
    período impositivo de liquidación al que se refieren y deberán contener únicamente los datos relativos a dicho período.»
    «No obstante lo anterior, no se exigirán los recargos de este apartado si el obligado tributario regulariza, mediante la presentación de
    una declaración o autoliquidación correspondiente a otros períodos del mismo concepto impositivo, unos hechos o circunstancias
    idénticos a los regularizados por la Administración» -/
def LateReturn.regime (r : LateReturn) : LateRegime :=
  if r.priorRequest || !r.namesPeriod then .penalties
  else if r.followsRegularization then .exempt
  else .surcharge

/-- The four conditions for no surcharge at all.
    [L:2003:58 art. 27] «a) Que la declaración o autoliquidación se presente en el plazo de seis meses a contar desde el día siguiente a aquél en que la
    liquidación se notifique o se entienda notificada. b) Que se produzca el completo reconocimiento y pago de las cantidades
    resultantes de la declaración o autoliquidación en los términos previstos en el apartado 5 de este artículo. c) Que no se presente
    solicitud de rectificación de la declaración o autoliquidación, ni se interponga recurso o reclamación contra la liquidación dictada por la
    Administración. d) Que de la regularización efectuada por la Administración no derive la imposición de una sanción.» -/
def surchargeWaived (p : Place) (assessmentNotified filed : Date) (paidInFull challenged penaltyFollowed : Bool) : Bool :=
  decide (filed ≤ adminExpiry p assessmentNotified (.months 6)) && paidInFull && !challenged && !penaltyFollowed

/-- What remains of the surcharge when the rest of it and the debt are paid in time.
    [L:2003:58 art. 27] «El importe de los recargos a que se refiere el apartado 2 anterior se reducirá en el 25 por ciento siempre que se realice el
    ingreso total del importe restante del recargo en el plazo del apartado 2 del artículo 62 de esta Ley abierto con la notificación de la
    liquidación de dicho recargo y siempre que se realice el ingreso total del importe de la deuda resultante de la autoliquidación
    extemporánea o de la liquidación practicada por la Administración derivada de la declaración extemporánea, al tiempo de su presentación o
    en el plazo del apartado 2 del artículo 62 de esta Ley» The other way is payment on the days of a deferral with a bank guarantee,
    asked for when filing. -/
def surchargeToPay (surcharge : NatCents) (restPaidInTime debtPaidInTimeOrGuaranteedDeferral : Bool) : NatCents :=
  if restPaidInTime && debtPaidInTimeOrGuaranteedDeferral then surcharge - surcharge * 25 / 100 else surcharge

theorem reduction_never_harms (s : NatCents) (a b : Bool) : surchargeToPay s a b ≤ s := by
  unfold surchargeToPay; split
  · exact Nat.sub_le _ _
  · exact Nat.le_refl _

/-! ## Periods for payment -/

/-- The day `day` of the month that comes `months` months after that of `d`. -/
def dayInLaterMonth (d : Date) (months day : Nat) : Date :=
  { (⟨d.year, d.month, 1⟩ : Date).addMonths months with day := day }

/-- Last day of voluntary payment of a tax assessed by the administration.
    [L:2003:58 art. 62] «a) Si la notificación de la liquidación se realiza entre los días uno y 15 de cada mes, desde la fecha de recepción de la
    notificación hasta el día 20 del mes posterior o, si éste no fuera hábil, hasta el inmediato hábil siguiente. b) Si la
    notificación de la liquidación se realiza entre los días 16 y último de cada mes, desde la fecha de recepción de la notificación
    hasta el día cinco del segundo mes posterior o, si éste no fuera hábil, hasta el inmediato hábil siguiente.» -/
def voluntaryDeadline (p : Place) (notified : Date) : Date :=
  rollForward p.adminDay searchDays
    (if notified.day ≤ 15 then dayInLaterMonth notified 1 20 else dayInLaterMonth notified 2 5)

/-- Last day of payment once the enforcement order (*providencia de apremio*) has been notified.
    [L:2003:58 art. 62] «a) Si la notificación de la providencia se realiza entre los días uno y 15 de cada mes, desde la fecha de recepción de la
    notificación hasta el día 20 de dicho mes o, si éste no fuera hábil, hasta el inmediato hábil siguiente. b) Si la notificación de
    la providencia se realiza entre los días 16 y último de cada mes, desde la fecha de recepción de la notificación hasta el día cinco del
    mes siguiente o, si éste no fuera hábil, hasta el inmediato hábil siguiente.» -/
def enforcementDeadline (p : Place) (notified : Date) : Date :=
  rollForward p.adminDay searchDays
    (if notified.day ≤ 15 then dayInLaterMonth notified 0 20 else dayInLaterMonth notified 1 5)

/-- Debts collected each year from a list (such as local taxes by receipt), unless their own rules or the administration set another period.
    [L:2003:58 art. 62] «El pago en período voluntario de las deudas de notificación colectiva y periódica que no tengan establecido otro plazo en sus
    normas reguladoras deberá efectuarse en el período comprendido entre el día uno de septiembre y el 20 de noviembre o, si éste no fuera
    hábil, hasta el inmediato hábil siguiente. La Administración tributaria competente podrá modificar el plazo señalado en el párrafo anterior
    siempre que dicho plazo no sea inferior a dos meses.» -/
def periodicDebtDeadline (p : Place) (year : Int) : Date := rollForward p.adminDay searchDays ⟨year, 11, 20⟩

/-- One day decides over half a month: notified on the 15th or on the 16th of September 2026. After an order five days are left. -/
theorem fifteenth_or_sixteenth :
    voluntaryDeadline .plain ⟨2026, 9, 15⟩ = ⟨2026, 10, 20⟩ ∧
    voluntaryDeadline .plain ⟨2026, 9, 16⟩ = ⟨2026, 11, 5⟩ ∧
    enforcementDeadline .plain ⟨2026, 9, 15⟩ = ⟨2026, 9, 21⟩ ∧
    enforcementDeadline .plain ⟨2026, 9, 16⟩ = ⟨2026, 10, 5⟩ := by decide

/-! ## Enforcement -/

/-- The day on which the enforcement period begins for a debt assessed by the administration.
    [L:2003:58 art. 161] «a) En el caso de deudas liquidadas por la Administración tributaria, el día siguiente al del vencimiento del plazo establecido
    para su ingreso en el artículo 62 de esta ley. b) En el caso de deudas a ingresar mediante autoliquidación presentada sin realizar el ingreso,
    al día siguiente de la finalización del plazo que establezca la normativa de cada tributo para dicho ingreso o, si éste ya hubiere
    concluido, el día siguiente a la presentación de la autoliquidación.» `filedUnpaid` is the day of filing of a self-assessment. -/
def executivePeriodStarts (paymentDeadline : Date) (filedUnpaid : Option Date) : Date :=
  match filedUnpaid with
  | none => paymentDeadline.addDays 1
  | some f => (Date.max paymentDeadline f).addDays 1

/-- What keeps the enforcement period from beginning, if done in the voluntary period.
    [L:2003:58 art. 161] «La presentación de una solicitud de aplazamiento, fraccionamiento o compensación en período voluntario impedirá el inicio del
    período ejecutivo durante la tramitación de dichos expedientes.» «La interposición de un recurso o reclamación en tiempo y forma contra
    una sanción impedirá el inicio del período ejecutivo hasta que la sanción sea firme en vía administrativa y haya finalizado el plazo para el
    ingreso voluntario del pago.» An appeal against the tax itself does not, unless enforcement is suspended (`TaxProcedures`).
    A second request does not help: [L:2003:58 art. 161] «las solicitudes a las que se refiere el párrafo anterior así como las solicitudes de suspensión y pago en especie no
    impedirán el inicio del periodo ejecutivo cuando anteriormente se hubiera denegado, respecto de la misma deuda tributaria, otra solicitud previa de
    aplazamiento, fraccionamiento, compensación, suspensión o pago en especie en periodo voluntario habiéndose abierto otro plazo de ingreso sin que se hubiera
    producido el mismo.» `refusedBefore`: this has happened for the same debt. -/
inductive Obstacle where
  | deferralRequest | setOffRequest | appealAgainstPenalty | appealAgainstTax
  deriving DecidableEq, Repr

def Obstacle.keepsOff (refusedBefore : Bool) : Obstacle → Bool
  | .deferralRequest | .setOffRequest => !refusedBefore
  | .appealAgainstPenalty => true
  | .appealAgainstTax => false

/-- Asking for instalments again and again does not keep the surcharges off. -/
theorem second_request_too_weak :
    Obstacle.keepsOff false .deferralRequest = true ∧ Obstacle.keepsOff true .deferralRequest = false ∧ Obstacle.keepsOff true .appealAgainstPenalty = true := by decide

inductive ExecutiveSurcharge where
  /-- *recargo ejecutivo* -/
  | executive
  /-- *recargo de apremio reducido* -/
  | reduced
  /-- *recargo de apremio ordinario* -/
  | ordinary
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 28] «El recargo ejecutivo será del cinco por ciento» «El recargo de apremio reducido será del 10 por ciento» «El recargo de
    apremio ordinario será del 20 por ciento» They exclude one another: «Dichos recargos son incompatibles entre sí y se calculan sobre la
    totalidad de la deuda no ingresada en período voluntario.» -/
def ExecutiveSurcharge.bps : ExecutiveSurcharge → BasisPoints
  | .executive => 500
  | .reduced => 1000
  | .ordinary => 2000

/-- Whether interest since the beginning of the enforcement period is due as well.
    [L:2003:58 art. 28] «El recargo de apremio ordinario es compatible con los intereses de demora. Cuando resulte exigible el recargo ejecutivo o el
    recargo de apremio reducido no se exigirán los intereses de demora devengados desde el inicio del período ejecutivo.» -/
def ExecutiveSurcharge.withInterest : ExecutiveSurcharge → Bool
  | .ordinary => true
  | _ => false

/-- Which surcharge falls due on a debt not paid in the voluntary period. `order` is the day on which the enforcement order was notified,
    `paid` the day on which the whole debt was paid, `surchargePaid` whether the reduced surcharge was paid with it.
    [L:2003:58 art. 28] «se aplicará cuando se satisfaga la totalidad de la deuda no ingresada en periodo voluntario antes de la notificación de la
    providencia de apremio» «se aplicará cuando se satisfaga la totalidad de la deuda no ingresada en periodo voluntario y el propio recargo
    antes de la finalización del plazo previsto en el apartado 5 del artículo 62 de esta ley para las deudas apremiadas» «será aplicable
    cuando no concurran las circunstancias a las que se refieren los apartados 2 y 3 de este artículo» -/
def executiveSurcharge (p : Place) (order : Option Date) (paid : Option Date) (surchargePaid : Bool) : ExecutiveSurcharge :=
  match order, paid with
  | _, none => .ordinary
  | none, some _ => .executive
  | some o, some d =>
      if d < o then .executive
      else if d ≤ enforcementDeadline p o && surchargePaid then .reduced
      else .ordinary

/-- Paying before the order is notified is never dearer than paying after it, whatever the days. -/
theorem before_the_order_is_cheapest (p : Place) (o d : Date) (s : Bool) (h : d < o) (e : Option Date) :
    (executiveSurcharge p (some o) (some d) s).bps ≤ (executiveSurcharge p (some o) e s).bps := by
  have : executiveSurcharge p (some o) (some d) s = .executive := by simp [executiveSurcharge, h]
  rw [this]
  cases executiveSurcharge p (some o) e s <;> decide

/-- Whoever pays the debt in time after the order but forgets the surcharge of ten per cent owes twenty and interest. -/
theorem forgotten_surcharge :
    executiveSurcharge .plain (some ⟨2026, 9, 16⟩) (some ⟨2026, 10, 5⟩) true = .reduced ∧
    executiveSurcharge .plain (some ⟨2026, 9, 16⟩) (some ⟨2026, 10, 5⟩) false = .ordinary ∧
    executiveSurcharge .plain (some ⟨2026, 9, 16⟩) (some ⟨2026, 10, 6⟩) true = .ordinary := by decide

/-! ## Deferral and payment by instalments -/

/-- Debts for which a deferral can or cannot be asked. -/
inductive DebtKind where
  | stampedPaper | withholdings | claimAgainstEstate | stateAidRecovery | lostAppealAfterSuspension
  /-- A tax that has to be passed on; `customerPaid = false`: it is duly shown that the customers did not pay it. -/
  | passedOn (customerPaid : Bool)
  | corporateInstalments
  /-- Payments on account in the VAT scheme with a yearly return. -/
  | vatYearlyScheme
  | other
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 65] «No podrán ser objeto de aplazamiento o fraccionamiento las siguientes deudas tributarias: a) Aquellas cuya exacción se realice por
    medio de efectos timbrados. b) Las correspondientes a obligaciones tributarias que deban cumplir el retenedor o el obligado a realizar
    ingresos a cuenta. c) En caso de concurso del obligado tributario, las que, de acuerdo con la legislación concursal, tengan la
    consideración de créditos contra la masa. d) Las resultantes de la ejecución de decisiones de recuperación de ayudas de Estado
    reguladas en el título VII de esta Ley. e) Las resultantes de la ejecución de resoluciones firmes total o parcialmente desestimatorias
    dictadas en un recurso o reclamación económico-administrativa o en un recurso contencioso-administrativo que previamente hayan sido
    objeto de suspensión durante la tramitación de dichos recursos o reclamaciones. f) Las derivadas de tributos que deban ser legalmente
    repercutidos salvo que se justifique debidamente que las cuotas repercutidas no han sido efectivamente pagadas. g) Las
    correspondientes a obligaciones tributarias que deba cumplir el obligado a realizar pagos fraccionados del Impuesto sobre Sociedades.»
    From 1 January 2027 letter f) names the payments on account of the VAT scheme with a yearly return too; before that day no letter speaks of them and the
    answer is `none`. The request is «objeto de inadmisión» in all these cases. The other condition: «cuando su situación económico-financiera le impida, de forma
    transitoria, efectuar el pago en los plazos establecidos». -/
def deferrable (k : DebtKind) (on : Date) : Option Bool :=
  match k with
  | .passedOn customerPaid => some !customerPaid
  | .vatYearlyScheme => if on < ⟨2027, 1, 1⟩ then none else some false
  | .other => some true
  | _ => some false

theorem yearly_scheme_changes :
    deferrable .vatYearlyScheme ⟨2026, 12, 31⟩ = none ∧ deferrable .vatYearlyScheme ⟨2027, 1, 1⟩ = some false := by decide

/-! ## Limitation -/

/-- Rights that lapse. [L:2003:58 art. 66] «a) El derecho de la Administración para determinar la deuda tributaria mediante la oportuna liquidación.
    b) El derecho de la Administración para exigir el pago de las deudas tributarias liquidadas y autoliquidadas. c) El derecho a solicitar
    las devoluciones derivadas de la normativa de cada tributo, las devoluciones de ingresos indebidos y el reembolso del coste de las
    garantías. d) El derecho a obtener las devoluciones derivadas de la normativa de cada tributo, las devoluciones de ingresos indebidos
    y el reembolso del coste de las garantías.» -/
inductive LapsingRight where
  | assess | collect | askRefund | obtainRefund
  /-- Begin to check losses, quotas or deductions carried forward (art. 66 bis). -/
  | checkCarriedForward
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 66] «Prescribirán a los cuatro años los siguientes derechos» [L:2003:58 art. 66-bis] «prescribirá a los diez años a contar desde el día
    siguiente a aquel en que finalice el plazo reglamentario establecido para presentar la declaración o autoliquidación correspondiente al
    ejercicio o periodo impositivo en que se generó el derecho a compensar dichas bases o cuotas o a aplicar dichas deducciones»
    «La prescripción de derechos establecida en el artículo 66 de esta Ley no afectará al derecho de la Administración para realizar
    comprobaciones e investigaciones conforme al artículo 115 de esta Ley, salvo lo dispuesto en el apartado siguiente.» -/
def LapsingRight.years : LapsingRight → Nat
  | .checkCarriedForward => 10
  | _ => 4

/-- Last day before the term runs: the period for filing, or for voluntary payment, ends on `lastDay`. For taxes collected by receipt without a
    return the term runs from the day of accrual itself.
    [L:2003:58 art. 67] «En el caso a), desde el día siguiente a aquel en que finalice el plazo reglamentario para presentar la correspondiente
    declaración o autoliquidación.» «En los tributos de cobro periódico por recibo, cuando para determinar la deuda tributaria mediante la
    oportuna liquidación no sea necesaria la presentación de declaración o autoliquidación, el plazo de prescripción comenzará el día de devengo
    del tributo.» «En el caso b), desde el día siguiente a aquel en que finalice el plazo de pago en período voluntario, sin perjuicio de lo
    dispuesto en el apartado 2 de este artículo.» -/
def dayBeforeFirst (lastDay : Date) : Date := lastDay
def dayBeforeFirstOfReceipt (accrual : Date) : Date := accrual.addDays (-1)

/-- The same day for claims against persons liable. Joint: `event` is the day of the facts that make them liable. Subsidiary: from the last act of collection
    notified to the principal debtor or a joint person liable.
    [L:2003:58 art. 67] «El plazo de prescripción para exigir la obligación de pago a los responsables solidarios comenzará a contarse desde el día siguiente a la
    finalización del plazo de pago en periodo voluntario del deudor principal. No obstante, en el caso de que los hechos que constituyan el presupuesto de la
    responsabilidad se produzcan con posterioridad al plazo fijado en el párrafo anterior, dicho plazo de prescripción se iniciará a partir del momento en que
    tales hechos hubieran tenido lugar. Tratándose de responsables subsidiarios, el plazo de prescripción comenzará a computarse desde la notificación de la
    última actuación recaudatoria practicada al deudor principal o a cualquiera de los responsables solidarios.» -/
def dayBeforeFirstJoint (debtorsLastDay event : Date) : Date := Date.max debtorsLastDay event
def dayBeforeFirstSubsidiary (lastCollectionActNotified : Date) : Date := lastCollectionActNotified

/-- The debtor had until 5 March 2022; whoever bought the business in June 2024 can be reached until June 2028. -/
theorem later_facts_later_lapse :
    civilExpiry (dayBeforeFirstJoint ⟨2022, 3, 5⟩ ⟨2024, 6, 10⟩) (.years 4) = ⟨2028, 6, 10⟩ ∧
    civilExpiry (dayBeforeFirstJoint ⟨2022, 3, 5⟩ ⟨2021, 6, 10⟩) (.years 4) = ⟨2026, 3, 5⟩ := by decide

/-- Last day on which the right can still be used, without interruption. -/
def limitationEnds (r : LapsingRight) (dayBefore : Date) : Date := civilExpiry dayBefore (.years r.years)

/-- An act that interrupts, and the day from which the term runs anew. Without a court they are the same day.
    [L:2003:58 art. 68] «a) Por cualquier acción de la Administración tributaria, realizada con conocimiento formal del obligado tributario, conducente al
    reconocimiento, regularización, comprobación, inspección, aseguramiento y liquidación de todos o parte de los elementos de la obligación
    tributaria que proceda» «c) Por cualquier actuación fehaciente del obligado tributario conducente a la liquidación o autoliquidación de la
    deuda tributaria.» «Producida la interrupción, se iniciará de nuevo el cómputo del plazo de prescripción, salvo lo establecido en el
    apartado siguiente.» -/
structure Interruption where
  on : Date
  restart : Date
  deriving DecidableEq, Repr

/-- End of the term with interruptions in order of time. One that comes when the term has ended changes nothing. -/
def limitationEndsWith (r : LapsingRight) : Date → List Interruption → Date
  | dayBefore, [] => limitationEnds r dayBefore
  | dayBefore, i :: is =>
      if i.on ≤ limitationEnds r dayBefore then limitationEndsWith r i.restart is else limitationEndsWith r dayBefore is

/-- A debt that has lapsed is not revived by a later act, however many come. -/
theorem lapsed_stays_lapsed (r : LapsingRight) (d : Date) (is : List Interruption)
    (h : ∀ i ∈ is, limitationEnds r d < i.on) : limitationEndsWith r d is = limitationEnds r d := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      have h1 : ¬ i.on ≤ limitationEnds r d := Int.not_le.mpr (h i (by simp))
      simp only [limitationEndsWith, h1, ite_false]
      exact ih fun j hj => h j (by simp [hj])

/-- An interruption that restarts the term later never shortens it. -/
theorem interruption_never_shortens (r : LapsingRight) (d : Date) (i : Interruption)
    (hd : Real d) (hi : Real i.restart) (h : d ≤ i.restart) :
    limitationEnds r d ≤ limitationEndsWith r d [i] := by
  simp only [limitationEndsWith]
  split
  · exact addMonths_mono_start d i.restart hd hi h _
  · exact Date.le_refl _

/-- Losses carried forward can be questioned long after the tax of their own year has lapsed. -/
theorem carried_forward_outlives (d : Date) (h : Real d) :
    limitationEnds .assess d < limitationEnds .checkCarriedForward d :=
  addMonths_strict d h (by decide)

/-- Income tax of 2021, to be filed by 30 June 2022: it lapses at the end of 30 June 2026. An inspection notified on that day interrupts, one
    notified on the next day comes too late. -/
theorem last_day_of_four_years :
    limitationEnds .assess ⟨2022, 6, 30⟩ = ⟨2026, 6, 30⟩ ∧
    limitationEndsWith .assess ⟨2022, 6, 30⟩ [⟨⟨2026, 6, 30⟩, ⟨2026, 6, 30⟩⟩] = ⟨2030, 6, 30⟩ ∧
    limitationEndsWith .assess ⟨2022, 6, 30⟩ [⟨⟨2026, 7, 1⟩, ⟨2026, 7, 1⟩⟩] = ⟨2026, 6, 30⟩ ∧
    limitationEnds .assess (dayBeforeFirstOfReceipt ⟨2022, 1, 1⟩) = ⟨2025, 12, 31⟩ := by decide

/-- Whom an interruption reaches. [L:2003:58 art. 68] «Interrumpido el plazo de prescripción para un obligado tributario, dicho efecto se extiende a todos los
    demás obligados, incluidos los responsables. No obstante, si la obligación es mancomunada y solo se reclama a uno de los obligados
    tributarios la parte que le corresponde, el plazo no se interrumpe para los demás.» -/
def interruptionReachesOthers (dividedObligation onlyOwnPartClaimed : Bool) : Bool := !(dividedObligation && onlyOwnPartClaimed)

/-- Lapse is applied without being pleaded, even after payment, and frees everybody.
    [L:2003:58 art. 69] «La prescripción se aplicará de oficio, incluso en los casos en que se haya pagado la deuda tributaria, sin necesidad de que la invoque o
    excepcione el obligado tributario.» «La prescripción ganada extingue la deuda tributaria.» «La prescripción ganada aprovecha por igual a todos
    los obligados al pago de la deuda tributaria salvo lo dispuesto en el apartado 8 del artículo anterior.» -/
def debtExtinct (r : LapsingRight) (dayBefore : Date) (is : List Interruption) (on : Date) : Bool :=
  (r == .assess || r == .collect) && decide (limitationEndsWith r dayBefore is < on)

/-- Until when books and invoices have to be kept and shown. `ownTax` is the end of limitation for one's own tax, `commercial` the end of the
    commercial term, which this act only refers to.
    [L:2003:58 art. 70] «Salvo lo dispuesto en los apartados siguientes, las obligaciones formales vinculadas a otras obligaciones tributarias del propio
    obligado sólo podrán exigirse mientras no haya expirado el plazo de prescripción del derecho para determinar estas últimas.» «A efectos del
    cumplimiento de las obligaciones tributarias de otras personas o entidades, las obligaciones de conservación y suministro de información
    previstas en los párrafos d), e) y f) del apartado 2 del artículo 29 de esta ley deberán cumplirse en el plazo previsto en la normativa
    mercantil o en el plazo de exigencia de sus propias obligaciones formales al que se refiere el apartado anterior, si este último fuese
    superior.» For data that work on in later periods the duty lasts as long as those: «La obligación de justificar la procedencia de los datos que
    tengan su origen en operaciones realizadas en períodos impositivos prescritos se mantendrá durante el plazo de prescripción del derecho para
    determinar las deudas tributarias afectadas por la operación correspondiente». -/
def recordsKeptUntil (forTaxOfOthers : Bool) (ownTax commercial : Date) (affectedLater : Option Date) : Date :=
  let base := if forTaxOfOthers then Date.max commercial ownTax else ownTax
  match affectedLater with
  | none => base
  | some d => Date.max base d

/-- The duty for the taxes of others is never shorter than that for one's own. -/
theorem others_at_least_as_long (o c : Date) (l : Option Date) :
    recordsKeptUntil false o c none ≤ recordsKeptUntil true o c l := by
  unfold recordsKeptUntil
  cases l with
  | none => simp only [Bool.false_eq_true, ite_false, ite_true]; exact Date.le_max_right _ _
  | some d =>
      simp only [Bool.false_eq_true, ite_false, ite_true]
      exact Date.le_trans (Date.le_max_right c o) (Date.le_max_left _ _)

end SpanishLaw.Tax.GeneralTax
