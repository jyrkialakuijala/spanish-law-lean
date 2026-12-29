import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Enforcing a labour judgment

Act 36/2011: until when, going back to work after an unfair or void dismissal, and what can be had while an appeal is pending.

COVERS L:2011:36 239, 243, 246, 251, 278-284, 286, 287, 289-301, 303
LEFT OUT L:2011:36 43: the matters for which August counts; see `LabourProcedure`
LEFT OUT L:2011:36 246, 283, 284: what a settlement may contain, hearing, sanction of the employer who hinders a representative
LEFT OUT L:2011:36 239, 251, 280, 287: conduct of the enforcement
LEFT OUT L:2011:36 291, 293, 295, 296, 298, 301: settlement of advances, benefits paid once, advances when the wages of art. 297 do not apply
LEFT OUT L:2011:36 278, 282, 286, 297: worker to blame for the delay, coercive measures, precautionary measures
LEFT OUT L:2011:36 243: benefits advanced by the managing body
LEFT OUT L:2011:36 294, 303: unemployment and administrative acts
-/

namespace SpanishLaw.Labour.LabourEnforcement

open SpanishLaw.Core

/-! ## Until when -/

inductive Order where
  | money | periodicBenefit | toDo
  deriving DecidableEq, Repr

/-- Money: one year in every case, but for periodic social security benefits, which keep the time of the right itself. Other orders: the time of the right enforced. Going back to work has its own times, below. `spanOfTheRight` is `none` if the right never lapses; then the answer is `none` too: no last day.
    [L:2011:36 art. 243] «el plazo para instar la ejecución será igual al fijado en las leyes sustantivas para el ejercicio de la acción tendente al reconocimiento del derecho cuya ejecución se pretenda» «En todo caso, el plazo para reclamar el cumplimiento de las obligaciones de entregar sumas de dinero será de un año.» «No obstante, cuando se trate del pago de
    prestaciones periódicas de la Seguridad Social, el plazo para instar la ejecución será el mismo que el fijado en las leyes sustantivas» «o será imprescriptible si dicho derecho tuviese este carácter en tales leyes»
    [L:2011:36 art. 239] «desde que la obligación declarada en el título ejecutivo fuese exigible» -/
def Order.enforceBy (from_ : Date) (spanOfTheRight : Option Span) : Order → Option Date
  | .money => some (civilExpiry from_ (.years 1))
  | _ => spanOfTheRight.map (civilExpiry from_)

/-- A right that lapses in three years gives way to one year once it is a sum in a judgment. -/
theorem sums_have_one_year : Order.money.enforceBy ⟨2027, 3, 1⟩ (some (.years 3)) = some ⟨2028, 3, 1⟩ := by decide

/-- Once begun, enforcement can be taken up again at any time until all is fulfilled.
    [L:2011:36 art. 243] «Iniciada la ejecución, podrá reiniciarse en cualquier momento mientras no esté cumplida en su integridad la obligación que se ejecute, incluso si las actuaciones hubieren sido archivadas por declaración de insolvencia provisional del ejecutado.» -/
def mayResume (begun allFulfilled : Bool) : Bool := begun && !allFulfilled

/-- No costs of enforcement for who pays all, with the interest, within twenty days from the day the judgment is final, the title is formed or the debt falls due (`from_`). `augustCounts`: the matter is one of those for which August and Christmas count, also in enforcement.
    [L:2011:36 art. 239] «dentro del plazo de los veinte días siguientes a la fecha de firmeza de la sentencia o resolución judicial ejecutable o desde que el título haya quedado constituido o, en su caso, desde que la obligación declarada en el título ejecutivo fuese exigible, no se le impondrán las costas de la ejecución que se hubiere instado»
    [L:2011:36 art. 43] «tanto en el proceso declarativo como en trámite de recurso o de ejecución» -/
def enforcementCostFree (p : Place) (augustCounts : Bool) (from_ paidAll : Date) : Bool := decide (paidAll ≤ courtDaysExpiry p augustCounts from_ 20)

/-- What a judgment gave the worker cannot be waived. A settlement during enforcement binds only if all the parties affected signed it and the court approved it.
    [L:2011:36 art. 246] «Se prohíbe la renuncia de los derechos reconocidos por sentencias favorables al trabajador, sin perjuicio de la posibilidad de transacción dentro de los límites legalmente establecidos.» «suscrito por todas las partes afectadas en la ejecución y sometido a homologación judicial para su validez» -/
inductive GivingUp where
  | waiver
  | settlement (signedByAll approvedByCourt : Bool)
  deriving DecidableEq, Repr
def GivingUp.binds : GivingUp → Bool
  | .waiver => false
  | .settlement s a => s && a

/-- Interest can go up by two points after three months of a debtor without diligence.
    [L:2011:36 art. 251] «transcurridos tres meses del despacho de la ejecución sin que el ejecutado cumpliere en su integridad la obligación, si se apreciase falta de diligencia en el cumplimiento de la ejecutoria, se hubiere incumplido la obligación de manifestar bienes o se hubieren ocultado elementos patrimoniales trascendentes en dicha manifestación, podrá
    incrementarse el interés legal a abonar en dos puntos» -/
def extraInterestAllowed (ordered today : Date) (lackOfDiligenceOrHidden : Bool) : Bool := decide (ordered.addMonths 3 < today) && lackOfDiligenceOrHidden

/-- A public body has two months from the day the judgment is final, or less if the judgment says so.
    [L:2011:36 art. 287] «dentro del plazo de dos meses a partir de su firmeza» «ésta podrá fijar un plazo inferior» -/
def publicBodyMustComplyBy (final : Date) (shorter : Option Date) : Date := match shorter with
  | some s => Date.min s (final.addMonths 2)
  | none => final.addMonths 2

/-! ## Going back to work -/

/-- How the days of arts. 278, 279 and 283 are counted. The text does not say: they are partly acts outside the court, and all those of art. 279 are periods of prescription. Every function below that depends on it gives an answer only where both counts agree. As it is a dismissal, August counts among the working days. -/
inductive DayCount where
  | calendar | working
  deriving DecidableEq, Repr
def DayCount.after (c : DayCount) (p : Place) (d : Date) (n : Nat) : Date := match c with
  | .calendar => d.addDays n
  | .working => courtDaysExpiry p true d n
def agreed {α : Type} [DecidableEq α] (f : DayCount → α) : Option α := if f .calendar = f .working then some (f .calendar) else none

/-- The employer who chose to take the worker back writes to him within ten days of the notice of the judgment, with a date at least three days after the letter.
    [L:2011:36 art. 278] «deberá comunicar por escrito al trabajador, dentro de los diez días siguientes a aquel en que se le notifique la sentencia, la fecha de su reincorporación al trabajo, para efectuarla en un plazo no inferior a los tres días siguientes al de la recepción del escrito» Reading adopted: work may start again on the third day after the letter came. -/
def recallBy (c : DayCount) (p : Place) (judgmentNotified : Date) : Date := c.after p judgmentNotified 10
def recallValid (p : Place) (judgmentNotified written received start : Date) : Option Bool :=
  agreed fun c => decide (written ≤ recallBy c p judgmentNotified) && decide (c.after p received 3 ≤ start)

/-- What went wrong, with the day from which the worker's time runs.
    [L:2011:36 art. 279] «Dentro de los veinte días siguientes a la fecha señalada para proceder a la readmisión, cuando ésta no se hubiere efectuado.» «Dentro de los veinte días siguientes a aquel en el que expire el de los diez días a que se refiere el artículo anterior, cuando no se hubiera señalado fecha» «Dentro de los veinte días siguientes a la fecha en la que la
    readmisión tuvo lugar, cuando ésta se considerase irregular.» «No obstante, y sin perjuicio de que no se devenguen los salarios correspondientes a los días transcurridos entre el último de cada uno de los plazos señalados» «y aquél en el que se solicite la ejecución del fallo, la acción para instar esta última habrá de ejercitarse dentro de los tres meses siguientes a la firmeza de la sentencia» «Todos los plazos establecidos en este artículo son de prescripción.» -/
inductive Failure where
  | dateGivenButNotTakenBack (date : Date)
  | noDateGiven (judgmentNotified : Date)
  | wronglyTakenBack (on : Date)
  deriving DecidableEq, Repr
def Failure.runsFrom (c : DayCount) (p : Place) : Failure → Date
  | .dateGivenButNotTakenBack d => d
  | .noDateGiven n => recallBy c p n
  | .wronglyTakenBack d => d
def Failure.askWithoutLossBy (c : DayCount) (p : Place) (f : Failure) : Date := c.after p (f.runsFrom c p) 20
def lastDayToAsk (final : Date) : Date := civilExpiry final (.months 3)

inductive Late where
  | allWages
  /-- the wages between the end of the twenty days and the request are lost -/
  | wagesOfTheDelayLost
  | tooLate
  deriving DecidableEq, Repr
def askedOn (p : Place) (f : Failure) (final asked : Date) : Option Late :=
  if lastDayToAsk final < asked then some .tooLate
  else agreed fun c => if asked ≤ f.askWithoutLossBy c p then Late.allWages else .wagesOfTheDelayLost

/-- Representatives who chose to go back, and void dismissals: the court orders the return within three days; if it fails, or on other terms than before, the worker asks for the order to be enforced to the letter within twenty days after the third. `none` where the two counts differ.
    [L:2011:36 art. 283] «si el empresario no procediera a la readmisión o lo hiciera en condiciones distintas a las que regían antes de producirse el despido, el trabajador podrá acudir ante el Juzgado de lo Social, solicitando la ejecución regular del fallo, dentro de los veinte días siguientes al tercero que, como plazo máximo para la reincorporación, dispone el artículo precedente» -/
def askedReturnToTheLetterInTime (p : Place) (employerOrdered asked : Date) : Option Bool :=
  agreed fun c => decide (asked ≤ c.after p (c.after p employerOrdered 3) 20)

/-- If the employer still does not obey, wage and contributions go on until he takes the worker back in due form.
    [L:2011:36 art. 284] «Que el trabajador continúe percibiendo su salario con la misma periodicidad y cuantía que la declarada en la sentencia» «hasta la fecha de la readmisión en debida forma» «Que el trabajador continúe en alta y con cotización en la Seguridad Social» -/
def wageGoesOn (orderedBackToTheLetter takenBackInDueForm : Bool) : Bool := orderedBackToTheLetter && !takenBackInDueForm

/-- After the hearing the judge ends the contract, with the compensation of an unfair dismissal counted to that day, wages, and an extra sum that he may add, given here at its highest.
    [L:2011:36 art. 281] «Declarará extinguida la relación laboral en la fecha de dicha resolución.» «podrá fijar una indemnización adicional de hasta quince días de salario por año de servicio y un máximo de doce mensualidades» «se computará, como tiempo de servicio el transcurrido hasta la fecha del auto» «los salarios dejados de percibir desde la fecha de la notificación de la
    sentencia que por primera vez declare la improcedencia» «salvo en los casos donde no resulte acreditada ninguna de las dos circunstancias alegadas» Reading adopted: a month of pay is thirty days of it. -/
def extraMax (dailyWage : NatCents) (monthsOfService : Nat) : NatCents := min (15 * dailyWage * monthsOfService / 12) (360 * dailyWage)

theorem extra_grows_to_a_ceiling (w : NatCents) (a b : Nat) (h : a ≤ b) : extraMax w a ≤ extraMax w b := by
  unfold extraMax
  have : 15 * w * a / 12 ≤ 15 * w * b / 12 := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  dsimp only [NatCents] at *
  omega

inductive Dismissed where
  | unfair | unfairRepresentativeWhoChoseWork | void | voidByHarassment
  deriving DecidableEq, Repr
inductive Ending where
  | backToTheLetter | contractEndedWithMoney
  deriving DecidableEq, Repr

/-- What enforcement leads to when the employer does not take the worker back. To the letter: a representative who chose to go back, and any void dismissal; but not if going back is impossible. A victim of harassment or gender violence may choose to end the contract. A representative who does not choose is taken to have chosen to go back.
    [RDLEG:2015:2 art. 56] «De no efectuar la opción, se entenderá que lo hace por la readmisión. Cuando la opción, expresa o presunta, sea en favor de la readmisión, esta será obligada.»
    [L:2011:36 art. 282] «El trabajador despedido fuera delegado de personal, miembro del comité de empresa o delegado sindical y, declarada la improcedencia del despido, optare por la readmisión.» «Declare la nulidad del despido.» «reponga al trabajador en su puesto en el plazo de tres días»
    [L:2011:36 art. 286] «cuando se acreditase la imposibilidad de readmitir al trabajador por cese o cierre de la empresa obligada o cualquier otra causa de imposibilidad material o legal» «nulidad del despido por acoso laboral, sexual o por razón de sexo o de violencia de género en el trabajo, la víctima del acoso podrá optar por extinguir la relación laboral» -/
def Dismissed.enforcement (impossible victimChoosesEnd : Bool) : Dismissed → Ending
  | .unfair => .contractEndedWithMoney
  | .unfairRepresentativeWhoChoseWork | .void => if impossible then .contractEndedWithMoney else .backToTheLetter
  | .voidByHarassment => if impossible || victimChoosesEnd then .contractEndedWithMoney else .backToTheLetter

/-- The employer who chose to take the worker back and then does not is never made to: the way ends in money, with wages and at most the extra sum on top. -/
theorem recall_is_not_forced (i v : Bool) : Dismissed.unfair.enforcement i v = .contractEndedWithMoney := rfl

/-! ## While the appeal is pending -/

/-- Advance on a sum won against the employer: at most half of it in all, and in a year at most twice the minimum wage with extra payments (`minimumWageYear`, an input).
    [L:2011:36 art. 289] «El anticipo alcanzará, como máximo total, hasta el 50 por ciento del importe de la cantidad reconocida en la sentencia» «La cantidad no podrá exceder anualmente del doble del salario mínimo interprofesional fijado para trabajadores mayores de dieciocho años, incluida la parte proporcional de gratificaciones extraordinarias» -/
def advanceThisYear (judgment alreadyAdvanced minimumWageYear : NatCents) : NatCents := min (judgment / 2 - alreadyAdvanced) (2 * minimumWageYear)

theorem advance_never_above_half (j a m : NatCents) (h : a ≤ j / 2) : a + advanceThisYear j a m ≤ j / 2 := by
  unfold advanceThisYear; dsimp only [NatCents] at *; omega

inductive Payer where
  | sumPaidIn | state
  deriving DecidableEq, Repr

/-- Who pays the advance: out of the money paid in for the appeal, or the State if none had to be.
    [L:2011:36 art. 290] «con cargo a aquélla, garantizándose por el Estado la devolución al empresario» «De no haber sido preceptivo consignar para recurrir, el anticipo se abonará al trabajador directamente por el Estado.» -/
def advancePayer (consignmentWasDue : Bool) : Payer := if consignmentWasDue then .sumPaidIn else .state

inductive Judgment where
  | fair | unfairReturnChosen | unfairCompensationChosen | void
  deriving DecidableEq, Repr

/-- After an unfair dismissal with return to work, or a void one, the employer pays the wage during the appeal, whether or not he lets the worker work. If the compensation was chosen there is no wage.
    [L:2011:36 art. 297] «éste vendrá obligado, mientras dure la tramitación del recurso, a satisfacer al recurrido la misma retribución que venía percibiendo con anterioridad a producirse aquellos hechos y continuará el trabajador prestando servicios, a menos que el empresario prefiera hacer el abono aludido sin compensación alguna» «La misma obligación tendrá el empresario si la sentencia
    hubiera declarado la nulidad del despido» «y la opción, correspondiente al trabajador, se hubiera producido en favor de la readmisión»
    [L:2011:36 art. 299] «El incumplimiento injustificado por parte del trabajador del requerimiento empresarial de reanudación de la prestación de servicios acarreará la pérdida definitiva de los salarios» -/
def Judgment.wageDuringAppeal (workerRefusedToComeBack : Bool) : Judgment → Bool
  | .unfairReturnChosen | .void => !workerRefusedToComeBack
  | _ => false

inductive Had where
  | wageDuringAppeal | advanceOnASum | periodicBenefit
  deriving DecidableEq, Repr

/-- What the worker had while the appeal was pending, and whether he gives it back if he loses in the end.
    [L:2011:36 art. 300] «éste no vendrá obligado al reintegro de los salarios percibidos durante el período de ejecución provisional y conservará el derecho a que se le abonen los devengados durante la tramitación del recurso y que no hubiere aún percibido»
    [L:2011:36 art. 292] «el trabajador resultare deudor en todo o en parte de la cantidad anticipada, habrá de reintegrar esta cantidad al empresario»
    [L:2011:36 art. 294] «no estará obligado al reintegro de las cantidades percibidas durante el período de ejecución provisional» -/
def Had.givenBackIfReversed : Had → Bool
  | .advanceOnASum => true
  | _ => false

/-- Only the advance on a sum is at the worker's risk. -/
theorem only_advances_come_back (h : Had) : h.givenBackIfReversed = true ↔ h = .advanceOnASum := by cases h <;> decide

inductive Kind where
  | collectiveDispute | collectiveAgreementChallenged | fundamentalRights | other
  deriving DecidableEq, Repr

/-- Judgments that bind from the day they are given, appeal or not.
    [L:2011:36 art. 303] «Las sentencias que recaigan en los procesos de conflictos colectivos, en los de impugnación de los convenios colectivos y en los de tutela de la libertad sindical y demás derechos fundamentales y libertades públicas, serán ejecutivas desde que se dicten» «sin perjuicio de las limitaciones que pudieran acordarse para evitar o paliar perjuicios de imposible o
    difícil reparación» -/
def Kind.bindsAtOnce : Kind → Bool
  | .other => false
  | _ => true

/-- A worker who won the end of his contract for the employer's breach may stay or stop while the employer appeals; he says it within five days of knowing of the appeal.
    [L:2011:36 art. 303] «el trabajador podrá optar entre continuar prestando servicios o cesar en la prestación en cumplimiento de la sentencia, quedando en este último caso en situación de desempleo involuntario» «dentro del plazo de cinco días desde la notificación de que la empresa ha recurrido» «Si el trabajador no se reincorporase quedará extinguido definitivamente el contrato» -/
def chooseToStopBy (p : Place) (toldOfAppeal : Date) : Date := courtDaysExpiry p true toldOfAppeal 5

/-! ## Worked cases -/

/-- With a minimum wage of 16,576 euros a year, an assumed figure. -/
example : advanceThisYear (euros 40000) 0 (euros 16576) = euros 20000 ∧ advanceThisYear (euros 100000) 0 (euros 16576) = euros 33152 := by decide
/-- Judgment notified on Monday 1 March 2027 and no date given: the ten days end on the 11th or the 15th. A letter of the 12th is in doubt. -/
example : recallBy .working .plain ⟨2027, 3, 1⟩ = ⟨2027, 3, 15⟩ ∧ recallBy .calendar .plain ⟨2027, 3, 1⟩ = ⟨2027, 3, 11⟩ := by decide +kernel
example : recallValid .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 8⟩ ⟨2027, 3, 9⟩ ⟨2027, 3, 15⟩ = some true ∧ recallValid .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 12⟩ ⟨2027, 3, 12⟩ ⟨2027, 3, 22⟩ = none := by decide +kernel
example : extraMax (euros 80) 120 = euros 12000 ∧ extraMax (euros 80) 360 = euros 28800 := by decide
example : askedOn .plain (.wronglyTakenBack ⟨2027, 5, 3⟩) ⟨2027, 4, 1⟩ ⟨2027, 6, 20⟩ = some .wagesOfTheDelayLost := by decide +kernel
example : askedOn .plain (.wronglyTakenBack ⟨2027, 5, 3⟩) ⟨2027, 4, 1⟩ ⟨2027, 5, 26⟩ = none := by decide +kernel
example : askedOn .plain (.wronglyTakenBack ⟨2027, 5, 3⟩) ⟨2027, 4, 1⟩ ⟨2027, 7, 2⟩ = some .tooLate := by decide +kernel

end SpanishLaw.Labour.LabourEnforcement
