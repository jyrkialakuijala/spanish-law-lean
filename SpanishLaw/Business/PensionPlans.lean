import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Pension plans

The ombudsman of the members, advertising and statements are in `Business/PensionPlanInformation`.
Contribution limits and what to do with an excess, when money may be taken out, the ten-year rule, days to pay and to move a plan, fee caps, who may sell plans and how.

COVERS RDLEG:2002:1 5-8, 26-bis, 35-36, da-4, dt-7
COVERS RD:2004:304 6, 8-11, 35, 48, 50, 84, dt-7
LEFT OUT RDLEG:2002:1 6, 7: contents of the rules in detail, control committees of work and associated plans
LEFT OUT RDLEG:2002:1 5, 8: ends of plans, defined benefits, plans of employers in detail
LEFT OUT RDLEG:2002:1 26-bis: agreements between manager and distributor
LEFT OUT RDLEG:2002:1 35, 36: the full lists of infringements and fines
LEFT OUT RDLEG:2002:1 da-4: form of the benefits for disabled persons
LEFT OUT RDLEG:2002:1 da-7: withdrawal when the home is sold by force: the period of four years from the law of 2013 has run out
LEFT OUT RD:2004:304 6: contributions of promoters above the limit for a deficit; the order between several plans of the same kind, on which the text is silent
LEFT OUT RD:2004:304 8, 9, 10, 11: medical and unemployment papers, return to work, partial retirement, disability
LEFT OUT RD:2004:304 10-bis: whether a part taken out comes from before 2007 (tax)
LEFT OUT RD:2004:304 dt-7: the same as the transitional provision of the law
LEFT OUT RD:2004:304 35: suspended members, defined benefits
LEFT OUT RD:2004:304 48, 50: full contents of papers, transfers between plans of the same fund
LEFT OUT RD:2004:304 84: fees in funds of funds and private equity, notice to the authority
-/

namespace SpanishLaw.Business.PensionPlans

open SpanishLaw.Core

/-! ## Contributions of a year -/

structure YearContributions where
  /-- To individual and associated plans. -/
  individual : NatCents
  /-- By the employer. -/
  employer : NatCents
  /-- By the worker to the same work plan. -/
  workerToWorkPlan : NatCents
  /-- By a self-employed person to a sector or simplified plan, or to the plan that he promotes. -/
  selfEmployed : NatCents
  /-- More than 60 000 euros of full work income from the contributing employer. -/
  highPay : Bool
  deriving DecidableEq, Repr

/-- Greatest contribution of the worker that goes on top, by the contribution of the employer. [RDLEG:2002:1 art. 5] «El resultado de multiplicar la contribución empresarial por 2,5» [RDLEG:2002:1 art. 5] «1.250 euros, más el resultado de multiplicar por 0,25 la diferencia entre la contribución empresarial y 500 euros» [RDLEG:2002:1 art. 5] «No obstante, en todo caso se aplicará el multiplicador 1 cuando el trabajador obtenga en el ejercicio rendimientos íntegros del trabajo superiores a 60.000 euros» -/
def workerTopUp (employer : NatCents) (highPay : Bool) : NatCents :=
  if highPay then employer
  else if employer ≤ euros 500 then employer * 5 / 2
  else if employer ≤ euros 1500 then euros 1250 + (employer - euros 500) / 4
  else employer

/-- The increase. [RDLEG:2002:1 art. 5] «En 8.500 euros anuales, siempre que tal incremento provenga de contribuciones empresariales» [RDLEG:2002:1 art. 5] «En 4.250 euros anuales» [RDLEG:2002:1 art. 5] «será de 8.500 euros anuales» -/
def increase (y : YearContributions) : NatCents :=
  min (euros 8500) (y.employer + min y.workerToWorkPlan (workerTopUp y.employer y.highPay) + min y.selfEmployed (euros 4250))

def YearContributions.total (y : YearContributions) : NatCents := y.individual + y.employer + y.workerToWorkPlan + y.selfEmployed

/-- [RDLEG:2002:1 art. 5] «no podrá exceder de 1.500 euros» All plans of one person together. -/
def limit (y : YearContributions) : NatCents := euros 1500 + increase y

def excess (y : YearContributions) : NatCents := y.total - limit y

/-- The manager must refuse what goes over. [RD:2004:304 art. 6] «no aceptar aportaciones superiores a los límites establecidos» -/
def contributionAcceptable (y : YearContributions) : Bool := decide (y.total ≤ limit y)

/-- An excess is taken back before 30 June of the next year. [RD:2004:304 art. 6] «podrán ser retirados antes del 30 de junio del año siguiente» -/
def excessBackInTime (yearOfExcess : Nat) (back : Date) : Bool := decide (back < ⟨yearOfExcess + 1, 6, 30⟩)

/-- [RDLEG:2002:1 art. 36] «será sancionada con una multa equivalente al 50 por ciento de dicho exceso» It always falls on whoever paid in; [RDLEG:2002:1 art. 36] «Dicha sanción será impuesta, en todo caso, a quien realice la aportación, sea o no partícipe, si bien el partícipe quedará exonerado cuando se hubiera realizado sin su conocimiento» -/
def fine (over : NatCents) (backInTime paidIn memberWithoutKnowledge : Bool) : NatCents := if backInTime || !paidIn || memberWithoutKnowledge then 0 else over / 2

/-- What is paid back: the sum put in; a gain stays with the fund, a loss falls on the member. [RD:2004:304 art. 6] «acrecerá al patrimonio del fondo de pensiones si fuese positiva, y será de cuenta del partícipe si resultase negativa» -/
def refund (over : NatCents) : NatCents := over

/-- What each contribution gives back when the year goes over the limit. -/
structure Returned where
  individual : NatCents
  selfEmployed : NatCents
  workerToWorkPlan : NatCents
  employer : NatCents
  deriving DecidableEq, Repr

def Returned.total (r : Returned) : NatCents := r.individual + r.selfEmployed + r.workerToWorkPlan + r.employer

/-- The order in which an excess of `over` is taken back: the individual and associated plans first, then what a self-employed person paid to a simplified work plan, then what the worker paid to the work plan, the employer last.
    [RD:2004:304 art. 6] «En el supuesto de excesos por concurrencia de aportaciones del promotor y del partícipe a un plan de empleo, se devolverán en primer lugar las aportaciones del partícipe.» «habrán de ser retiradas en primer lugar las aportaciones realizadas al plan individual o asociado» «En el caso de concurrencia en un mismo ejercicio de aportaciones a un plan de empleo con aportaciones de trabajadores autónomos a planes de empleo simplificados, habrán de ser retiradas en primer lugar las aportaciones realizadas por el trabajador autónomo al plan de pensiones de empleo simplificado.»
    Reading adopted: the three rules are written for two kinds of contribution each; this is the one order that keeps all three, a simplified work plan being a work plan. For `selfEmployed` the third rule speaks of simplified plans only.
    The employer's part within the rules of the plan and the limits stays: «En todo caso, serán irrevocables las aportaciones efectuadas por el promotor ajustadas a las condiciones estipuladas en las especificaciones del plan de pensiones y a los límites establecidos en la Ley.» So `employer` is more than 0 only where he alone goes over. -/
def takenBack (y : YearContributions) (over : NatCents) : Returned :=
  let i := min over y.individual
  let s := min (over - i) y.selfEmployed
  let w := min (over - i - s) y.workerToWorkPlan
  ⟨i, s, w, min (over - i - s - w) y.employer⟩

/-- The parts make up the whole excess. -/
theorem taken_back_adds_up (y : YearContributions) : (takenBack y (excess y)).total = excess y := by
  have h : excess y ≤ y.total := Nat.sub_le _ _
  generalize excess y = e at *
  simp only [takenBack, Returned.total, YearContributions.total] at *
  unfold NatCents at *
  omega

/-- While a contribution of the member is left in, the employer gets nothing back. -/
theorem employer_last (y : YearContributions) (over : NatCents) (h : over ≤ y.individual + y.selfEmployed + y.workerToWorkPlan) : (takenBack y over).employer = 0 := by
  simp only [takenBack]
  unfold NatCents at *
  omega

/-- The contributions of the year after the refund. -/
def afterRefund (y : YearContributions) (r : Returned) : YearContributions :=
  { y with individual := y.individual - r.individual, selfEmployed := y.selfEmployed - r.selfEmployed, workerToWorkPlan := y.workerToWorkPlan - r.workerToWorkPlan, employer := y.employer - r.employer }

/-- FINDING (it rests on counting the increase for own business only while that money is in the plan): the order can take back what gave the higher limit. The employer pays 400 euros, the worker 3 500 to the same plan and 1 000 as a
    self-employed person to a simplified plan: 1 000 over. The rule takes back the 1 000 of the simplified plan first, and with it goes the increase for them; what is left is again 1 000 over. -/
theorem refund_order_lowers_the_limit :
    excess ⟨0, euros 400, euros 3500, euros 1000, false⟩ = euros 1000 ∧ takenBack ⟨0, euros 400, euros 3500, euros 1000, false⟩ (euros 1000) = ⟨0, euros 1000, 0, 0⟩ ∧
    excess (afterRefund ⟨0, euros 400, euros 3500, euros 1000, false⟩ ⟨0, euros 1000, 0, 0⟩) = euros 1000 := by decide

/-- 1 500 euros in an individual plan, 400 of the employer and 1 300 of the worker to the work plan: 300 over, all from the individual plan. -/
theorem individual_plan_first : takenBack ⟨euros 1500, euros 400, euros 1300, 0, false⟩ (euros 300) = ⟨euros 300, 0, 0, 0⟩ ∧ excess ⟨euros 1500, euros 400, euros 1300, 0, false⟩ = euros 300 := by decide

/-- If the vested right in the plan does not cover the refund, the rest comes from the other plans to which the member paid in that year (or those to which the rights were moved). `rights`: vested rights in those plans, in the order in which they are used, which the text leaves open.
    [RD:2004:304 art. 6] «Si el derecho consolidado resultase insuficiente para la devolución, y el partícipe hubiera realizado aportaciones a otros planes de pensiones en el ejercicio en que se produjo el exceso, procederá la devolución del restante aplicando las reglas anteriores con cargo a los derechos consolidados en dichos planes o a los que los derechos se hubieran movilizado en su caso.» -/
def refundCovered (over : NatCents) (rights : List NatCents) : NatCents := min over rights.sum

/-- For disabled persons (65 per cent physical or sensory, 33 mental, or by judgment). [RDLEG:2002:1 art. da-4] «no podrán rebasar la cantidad de 24.250 euros» [RDLEG:2002:1 art. da-4] «no podrán rebasar la cantidad de 10.000 euros» -/
def disabledLimitsKept (own : NatCents) (byRelatives : List NatCents) : Bool := byRelatives.all (fun c => decide (c ≤ euros 10000)) && decide (own + byRelatives.sum ≤ euros 24250)

/-! ## Taking the money out -/

inductive System where
  | individualOrAssociated
  /-- Plan of an employer; `planAllows`: commitment and rules of the plan allow early withdrawal. -/
  | employment (planAllows : Bool)
  deriving DecidableEq, Repr

inductive Event where
  | retirement
  /-- Early benefit at sixty: no work, no pension right yet, foreseen by the plan. -/
  | earlyAtSixty (age : Nat) (stoppedAllWork noPensionRightYet planForesees : Bool)
  | disability
  | death
  | severeDependency
  /-- Early payment of the retirement benefit at any age after a dismissal for objective or collective reasons, or the death, retirement or end of the employer. [RD:2004:304 art. 8] «cualquiera que sea su edad, extinga su relación laboral y pase a situación legal de desempleo» -/
  | dismissal (legallyUnemployed forThoseReasons planForesees : Bool)
  /-- [RD:2004:304 art. 9] «enfermedad grave» and foreseen by the plan; [RD:2004:304 art. 9] «en tanto no den lugar a la percepción por el partícipe de una prestación por incapacidad permanente» -/
  | graveIllness (certified incomeReduced noDisabilityPension planForesees : Bool)
  /-- Without contributory benefits, inscribed as looking for work, foreseen by the plan; an employee must be legally unemployed, a self-employed person must have been inscribed as such and have stopped. [RD:2004:304 art. 9] «si concurren los requisitos establecidos en los párrafos b) y c) anteriores» -/
  | longUnemployment (legallyUnemployedOrBusinessEnded noContributoryBenefit inscribed planForesees : Bool)
  /-- Contributions with ten years of age. -/
  | tenYears
  /-- Any other wish or need of the member. -/
  | none
  deriving DecidableEq, Repr

/-- Contributions of up to the end of 2015 are free since 2025; later ones after ten years. [RDLEG:2002:1 art. dt-7] «serán disponibles a partir del 1 de enero de 2025» [RDLEG:2002:1 art. 8] «con al menos diez años de antigüedad» -/
def freeFrom (contributed : Date) : Date := if contributed ≤ ⟨2015, 12, 31⟩ then ⟨2025, 1, 1⟩ else civilExpiry contributed (.years 10)

/-- Whether a contribution (with its yield) may be paid out. [RDLEG:2002:1 art. 8] «Los partícipes sólo podrán hacer efectivos sus derechos consolidados en los supuestos de desempleo de larga duración o de enfermedad grave.» [RD:2004:304 art. 9] «siempre que lo contemplen expresamente las especificaciones del plan» [RD:2004:304 art. 9] «Estar inscrito en el momento de la solicitud como demandante de empleo»
    [RD:2004:304 art. 8] «a partir de los 60 años de edad» [RDLEG:2002:1 art. 8] «si así lo permite el compromiso y lo prevén las especificaciones del plan» -/
def payable (s : System) (e : Event) (contributed today : Date) : Bool :=
  match e with
  | .retirement | .disability | .death | .severeDependency => true
  | .earlyAtSixty age stopped noRight plan => decide (60 ≤ age) && stopped && noRight && plan
  | .dismissal u reason p => u && reason && p
  | .graveIllness c r n p => c && r && n && p
  | .longUnemployment u n i p => u && n && i && p
  | .tenYears => decide (freeFrom contributed ≤ today) && match s with
      | .individualOrAssociated => true
      | .employment allows => allows
  | .none => false

/-- Days to pay a capital at once, or rights taken early. A work or associated plan with a defined retirement benefit may lengthen it in its rules. Reading adopted: working days are counted as in administrative law. [RD:2004:304 art. 10] «dentro del plazo máximo de 7 días hábiles» [RD:2004:304 art. 10] «podrán extender dicho plazo hasta un máximo de 30 días hábiles cuando así se justifique» -/
def payBy (p : Place) (papersGiven : Date) (definedBenefitDays : Option Nat) : Date := adminDaysExpiry p papersGiven (max 7 (min 30 (definedBenefitDays.getD 7)))

/-- Written notice that the right is recognised. [RD:2004:304 art. 10] «dentro del plazo máximo de quince días hábiles» -/
def recognitionBy (p : Place) (papersGiven : Date) : Date := adminDaysExpiry p papersGiven 15

/-- Whether contributions may go on while the money is drawn; `none` where the text only says that the same contingency cannot be paid for and drawn at once. [RD:2004:304 art. 11] «será incompatible con la realización de aportaciones a cualquier plan de pensiones, salvo las que resulten obligatorias o vinculadas a las del promotor de un plan de empleo» [RD:2004:304 art. 11] «será compatible con la realización de aportaciones»
    Retirement: [RD:2004:304 art. 11] «las aportaciones sólo podrán destinarse a las contingencias de fallecimiento y dependencia» but in flexible, active or partial retirement (`stillWorking`) also for retirement: [RD:2004:304 art. 11] «que podrá simultanear con el cobro de prestaciones»
    Disability and dismissal, only once all is paid or the payments are suspended: [RD:2004:304 art. 11] «una vez que hubiere percibido aquella íntegramente o suspendido el cobro asignando expresamente el remanente a otras contingencias susceptibles de acaecer» Contributions of the employer are outside this function. -/
def mayContributeMeanwhile (e : Event) (compulsory onlyForDeathOrDependency stillWorking : Bool) : Option Bool :=
  match e with
  | .graveIllness .. | .longUnemployment .. => some compulsory
  | .retirement => some (onlyForDeathOrDependency || stillWorking)
  | .earlyAtSixty .. => some onlyForDeathOrDependency
  | .disability | .dismissal .. => some false
  | .tenYears | .none => some true
  | .death | .severeDependency => Option.none

/-- Seizure. [RDLEG:2002:1 art. 8] «no podrán ser objeto de embargo, traba judicial o administrativa, hasta el momento en que se cause el derecho a la prestación o en que sean disponibles» -/
def seizable (s : System) (e : Event) (contributed today : Date) : Bool := payable s e contributed today || payable s .tenYears contributed today

/-! ## Moving the plan -/

/-- What the rules of a work plan say on moving the rights of a member who has left the employer. -/
inductive PlanRule where
  | foresees
  | silent
  | forbids
  deriving DecidableEq, Repr

/-- When the rights of a member may go to another plan, by the act. Beneficiaries of a work plan only when the plan ends. [RDLEG:2002:1 art. 8] «salvo en el supuesto de extinción de la relación laboral y en las condiciones que reglamentariamente se establezcan, y sólo si estuviese previsto en las especificaciones del plan, o por terminación del plan de pensiones» -/
def mayMove (s : System) (employmentEnded : Bool) (rule : PlanRule) (planEnded : Bool) : Bool :=
  match s with
  | .individualOrAssociated => true
  | .employment _ => (employmentEnded && rule == .foresees) || planEnded

/-- The same by the decree. [RD:2004:304 art. 35] «extinción de la relación laboral siempre que no lo impidan expresamente las especificaciones del plan» Not either while the employer goes on paying in by the rules: [RD:2004:304 art. 35] «las especificaciones prevean la continuidad de las aportaciones del promotor a su favor» -/
def mayMoveByDecree (s : System) (employmentEnded : Bool) (rule : PlanRule) (employerGoesOnPaying planEnded : Bool) : Bool :=
  match s with
  | .individualOrAssociated => true
  | .employment _ => (employmentEnded && rule != .forbids && !employerGoesOnPaying) || planEnded

/-- The new manager asks the old one: [RD:2004:304 art. 50] «En el plazo máximo de dos días hábiles desde que la entidad aseguradora o entidad gestora de destino disponga de la totalidad de la documentación necesaria» -/
def requestForwardedBy (p : Place) (complete : Date) : Date := adminDaysExpiry p complete 2

/-- The old one pays: [RD:2004:304 art. 50] «cinco días hábiles» for an individual plan, [RD:2004:304 art. 50] «tres días hábiles» when it runs both, [RD:2004:304 art. 35] «veinte días hábiles» for a work plan, which with a defined benefit may set up to [RD:2004:304 art. 35] «treinta días hábiles». -/
def movedBy (p : Place) (requestReceived : Date) (s : System) (sameManager : Bool) (definedBenefitDays : Option Nat) : Date :=
  adminDaysExpiry p requestReceived (match s with
    | .individualOrAssociated => if sameManager then 3 else 5
    | .employment _ => max 20 (min 30 (definedBenefitDays.getD 20)))

/-- [RD:2004:304 art. 50] «No será admisible la aplicación de gastos o penalizaciones sobre los derechos consolidados por movilización.» For a work plan, and for a beneficiary, the loss on ending an insurance or financial contract in part may be passed on: [RD:2004:304 art. 35] «salvo, en su caso, las derivadas de la rescisión parcial de los contratos con entidades de seguros o financieras» and the member must have been able to stay: [RD:2004:304 art. 35] «deberán prever la posibilidad de permanencia del partícipe en el contrato concertado» -/
def movingChargeLawful (s : System) (beneficiary : Bool) (charge lossOnInsuranceContract : NatCents) (couldStay : Bool) : Bool :=
  charge == 0 || (decide (charge ≤ lossOnInsuranceContract) && match s with
    | .individualOrAssociated => beneficiary
    | .employment _ => couldStay)

/-- A request handed in at the distributor of the new plan counts as handed to its manager, unless the plan expressly says otherwise. [RD:2004:304 art. 50] «se entenderá presentada en la entidad gestora de destino, salvo que de manera expresa las especificaciones del plan de pensiones de destino lo limiten» -/
def filedWithManager (atDistributor planLimitsExpressly : Bool) : Bool := !atDistributor || !planLimitsExpressly

/-- For the delay the act knows no such limit: the manager answers, and may turn against who caused it. [RDLEG:2002:1 art. 26-bis] «las entidades gestoras serán responsables de los retrasos que se produzcan en exceso de los plazos previstos» [RDLEG:2002:1 art. 26-bis] «A estos efectos, la presentación de las citadas solicitudes en cualquier establecimiento del comercializador o de su red comercial, se entenderá realizada en la entidad gestora.» -/
def managerAnswersForDelay (due done : Date) : Bool := decide (due < done)

/-! ## Rules of the plan, complaints, insolvency -/

/-- The promoter of an individual plan changes its rules with a month of notice. [RDLEG:2002:1 art. 6] «con al menos un mes de antelación a los partícipes y beneficiarios» -/
def changeOfRulesFrom (told : Date) : Date := civilExpiry told (.months 1)

/-- Longest service that a work plan may ask before it lets an employee in, in months. [RDLEG:2002:1 art. 5] «sin que pueda exigirse una antigüedad superior a un mes para acceder a aquel» -/
def serviceAskedLawful (months : Nat) : Bool := decide (months ≤ 1)

/-- The defender of the member decides within two months; what he gives the member binds manager, depositary, promoter and seller, never the member. (The words of paragraph 2 of this article that the Constitutional Court annulled are on control committees.) [RDLEG:2002:1 art. 7] «La decisión del defensor del partícipe favorable a la reclamación vinculará a dichas entidades.» [RDLEG:2002:1 art. 7] «no será obstáculo a la plenitud de tutela judicial» -/
def defenderBinds (favourableToMember onMember : Bool) : Bool := favourableToMember && !onMember

/-- [RDLEG:2002:1 art. 7] «en ningún caso, podrá exceder de dos meses desde la presentación de aquellas» -/
def defenderDecidesBy (complaint : Date) : Date := civilExpiry complaint (.months 2)

/-- In the insolvency of the member the court cannot end his plan. [RDLEG:2002:1 art. 8] «El concurso de acreedores no podrá dar lugar a la resolución judicial del plan de pensiones del concursado.» -/
def endedByInsolvencyCourt : Bool := false

/-! ## Fees -/

inductive FundClass where
  /-- No exposure to equity. -/
  | fixedIncome
  /-- Under 30 per cent of equity. -/
  | mixedFixedIncome
  | rest
  deriving DecidableEq, Repr

/-- By the least exposure to equity that the investment statement allows. [RD:2004:304 art. 84] «se tomará el límite mínimo» [RD:2004:304 art. 84] «menos del 30 por ciento de la exposición total en renta variable» -/
def classOf (leastEquity : BasisPoints) : FundClass := if leastEquity = 0 then .fixedIncome else if leastEquity < 3000 then .mixedFixedIncome else .rest

/-- Yearly cap, all managers together, in basis points. [RD:2004:304 art. 84] «0,85 por ciento anual» [RD:2004:304 art. 84] «1,30 por ciento anual» [RD:2004:304 art. 84] «1,50 por ciento anual» A plan with an outside guarantee, while it lasts: [RD:2004:304 art. 84] «podrán aplicar, durante el período de garantía una comisión de gestión que no resulte superior al 1,50 por ciento anual» -/
def managementCap (c : FundClass) (outsideGuarantee : Bool) : BasisPoints :=
  if outsideGuarantee then 150 else match c with
  | .fixedIncome => 85
  | .mixedFixedIncome => 130
  | .rest => 150

/-- [RD:2004:304 art. 84] «el 1 por ciento anual del valor de la cuenta de posición más el 9 por ciento de la cuenta de resultados» not for pure fixed income; the part on results only at a new high of three years: [RD:2004:304 art. 84] «sea superior a cualquier otro alcanzado con anterioridad» -/
def managementFeeLawful (c : FundClass) (outsideGuarantee : Bool) (onValue onResults : BasisPoints) (newHigh : Bool) : Bool :=
  if onResults = 0 then decide (onValue ≤ managementCap c outsideGuarantee)
  else c != .fixedIncome && newHigh && decide (onValue ≤ 100) && decide (onResults ≤ 900)

/-- Fees for settling investments come on top. [RD:2004:304 art. 84] «al 0,20 por ciento del valor de las cuentas de posición» -/
def depositaryFeeLawful (fee : BasisPoints) : Bool := decide (fee ≤ 20)

/-! ## Selling -/

/-- [RDLEG:2002:1 art. 26-bis] «en ningún caso serán a cargo del partícipe o beneficiario ni del plan o fondo» (costs of the sale) [RDLEG:2002:1 art. 26-bis] «deberá realizarse directamente entre el partícipe o beneficiario y el fondo de pensiones» [RD:2004:304 art. 48] «Con carácter previo a la contratación» [RD:2004:304 art. 48] «sobre la adecuación de los mismos a las características y necesidades de los partícipes» [RD:2004:304 art. 48] «del que se entregará copia al partícipe» -/
def saleLawful (allowedDistributor agreementWithManager keyDocumentBefore adequacyInformed copyGiven costOnMember cashThroughDistributor : Bool) : Bool :=
  allowedDistributor && agreementWithManager && keyDocumentBefore && adequacyInformed && copyGiven && !costOnMember && !cashThroughDistributor

/-! ## Theorems -/

/-- FINDING: the fine for the excess stands in paragraph 5 of article 36, but the provision for disabled persons and the decree both send to paragraph 4, which now is about distributors. By the letter the excess in favour of a disabled person has no fine of its own.
    [RDLEG:2002:1 art. da-4] «la sanción prevista en el apartado 4 del artículo 36» [RD:2004:304 art. 6] «sin aplicación de la sanción prevista en el artículo 36. 4» [RDLEG:2002:1 art. 36] «a las personas o entidades comercializadoras»
    The function: 0 for the paragraph that the texts name, half for the one that has the fine. -/
def fineByParagraph (paragraph : Nat) (over : NatCents) : NatCents := if paragraph = 5 then over / 2 else 0

theorem reference_misses (over : NatCents) (h : 2 ≤ over) : fineByParagraph 4 over < fineByParagraph 5 over := by
  show 0 < over / 2
  unfold NatCents at *
  omega

/-- FINDING: when the rules of a work plan say nothing, a member who leaves the employer cannot move his rights by the act, which asks that the rules foresee it, but can by the decree, which asks only that they do not forbid it.
    [RDLEG:2002:1 art. 8] «sólo si estuviese previsto en las especificaciones del plan» [RD:2004:304 art. 35] «siempre que no lo impidan expresamente las especificaciones del plan» -/
theorem silent_plan_act_against_decree (a : Bool) : mayMove (.employment a) true .silent false = false ∧ mayMoveByDecree (.employment a) true .silent false false = true := by cases a <;> decide

/-- FINDING: a request left at the seller of the new plan has reached the manager by the act, without exception, for the question who answers for a delay; the decree lets the rules of the plan take that away.
    [RDLEG:2002:1 art. 26-bis] «se entenderá realizada en la entidad gestora» [RD:2004:304 art. 50] «salvo que de manera expresa las especificaciones del plan de pensiones de destino lo limiten a la entidad gestora» -/
def filedForDelay (_atDistributor _planLimitsExpressly : Bool) : Bool := true

theorem decree_takes_filing_away : filedForDelay true true = true ∧ filedWithManager true true = false := by decide

/-- The two lower steps of the table meet: at 500 euros of the employer the worker may add 1 250 by both. -/
theorem table_meets_at_500 : euros 500 * 5 / 2 = euros 1250 + (euros 500 - euros 500) / 4 := by decide

/-- And at 1 500 euros the second and third. -/
theorem table_meets_at_1500 : euros 1250 + (euros 1500 - euros 500) / 4 = euros 1500 := by decide

/-- Nobody gets above 10 000 euros a year in all. -/
theorem never_above_ten_thousand (y : YearContributions) (h : contributionAcceptable y = true) : y.total ≤ euros 10000 := by
  have h1 : y.total ≤ euros 1500 + increase y := of_decide_eq_true h
  have h2 : increase y ≤ euros 8500 := Nat.min_le_left _ _
  unfold euros NatCents at *
  omega

/-- Without an employer and without own business the limit is 1 500 euros, however many plans. -/
theorem plain_member (i : NatCents) (p : Bool) : limit ⟨i, 0, 0, 0, p⟩ = euros 1500 := by simp [limit, increase]

/-- An individual plan never opens for a mere wish, before the ten years. -/
theorem no_free_exit (s : System) (c t : Date) : payable s .none c t = false := rfl

/-- What the member may take after ten years his creditors may take too, whether he asks or not. -/
theorem free_means_seizable (e : Event) (c t : Date) (h : freeFrom c ≤ t) : seizable .individualOrAssociated e c t = true := by simp [seizable, payable, h]

/-! ## Worked cases -/

/-- The employer gives 400 euros: the worker may add 1 000, and 1 500 to his own plan. With high pay only 400 are on top. -/
example : contributionAcceptable ⟨euros 1500, euros 400, euros 1000, 0, false⟩ = true ∧ excess ⟨euros 1500, euros 400, euros 1000, 0, true⟩ = euros 600 := by decide

/-- Paid in on 15 March 2016: free from 15 March 2026; paid in 2010: since 2025. -/
example : freeFrom ⟨2016, 3, 15⟩ = ⟨2026, 3, 15⟩ ∧ freeFrom ⟨2010, 5, 2⟩ = ⟨2025, 1, 1⟩ := by decide

/-- 1.40 per cent in a fund with a least equity share of 20 per cent is too much. -/
example : managementFeeLawful (classOf 2000) false 140 0 false = false ∧ managementFeeLawful (classOf 3000) false 140 0 false = true := by decide

end SpanishLaw.Business.PensionPlans
