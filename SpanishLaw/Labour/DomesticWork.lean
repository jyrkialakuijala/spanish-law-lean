import SpanishLaw.Core.Time
import SpanishLaw.Core.Money

/-!
# Work in a family household

Real Decreto 1620/2011, with the changes of Real Decreto-ley 16/2022, and the rules on safety at work of Real Decreto 893/2024. Where they are silent the common labour law applies.

COVERS RD:2011:1620 1-13
COVERS RD:2024:893 1-8
LEFT OUT RD:2011:1620 2, 8, 11: details of evidence, means of payment, and the common causes of art. 49 of the Workers' Statute
LEFT OUT RD:2024:893 5, df-5: training platform and entry into force
LEFT OUT RD:2024:893 1: purpose; within a household this decree alone governs safety at work
LEFT OUT RD:2011:1620 3, 4, 12, 13: sources, hiring agencies, inspection and courts
LEFT OUT RD:2011:1620 9: general working time rules of the Workers' Statute; see `WorkingTime`
LEFT OUT RD:2024:893 2-4: what the assessment holds and which equipment is needed
LEFT OUT RD:2024:893 7: who may take over prevention for the employer
LEFT OUT RDLEG:2015:2 53: common dismissal on objective grounds, here only compared; see `Severance`
-/

namespace SpanishLaw.Labour.DomesticWork

open SpanishLaw.Core

/-! ## Whose work it is -/

inductive Regime where
  | domestic | commonLabourLaw | outsideLabourLaw | agencyOrCareAct
  deriving DecidableEq, Repr

/-- [RD:2011:1620 art. 1] «la que conciertan el titular del mismo, como empleador, y el empleado que, dependientemente y por cuenta de aquél, presta servicios retribuidos en el ámbito del hogar familiar»
    [RD:2011:1620 art. 2] «Las relaciones concertadas por personas jurídicas, de carácter civil o mercantil, aun si su objeto es la prestación de servicios o tareas domésticas, que se regirán por la normativa
    laboral común.» «Las relaciones concertadas a través de empresas de trabajo temporal» «Las relaciones de los cuidadores profesionales contratados por instituciones públicas o por entidades privadas» «Las
    relaciones de los cuidadores no profesionales» «Las relaciones concertadas entre familiares para la prestación de servicios domésticos cuando quien preste los servicios no tenga la condición de asalariado»
    «Los trabajos realizados a título de amistad, benevolencia o buena vecindad.» «salvo prueba en contrario que acredite su naturaleza laboral, las relaciones de colaboración y convivencia familiar, como las
    denominadas «a la par»» «Se presumirá la existencia de una única relación laboral de carácter común» «se acredite que la realización de estos servicios no domésticos tiene un carácter marginal o esporádico» -/
structure Relation where
  employerIsLegalPerson : Bool
  throughAgencyOrDependencyCare : Bool
  /-- relative without the status of employee, or friendship and neighbourly help -/
  familyOrFriendship : Bool
  auPair : Bool
  auPairProvedEmployment : Bool
  alsoWorksInBusinessOfEmployer : Bool
  businessWorkProvedMarginal : Bool
  deriving DecidableEq, Repr

def Relation.regime (r : Relation) : Regime :=
  if r.employerIsLegalPerson then .commonLabourLaw
  else if r.throughAgencyOrDependencyCare then .agencyOrCareAct
  else if r.familyOrFriendship then .outsideLabourLaw
  else if r.auPair && !r.auPairProvedEmployment then .outsideLabourLaw
  else if r.alsoWorksInBusinessOfEmployer && !r.businessWorkProvedMarginal then .commonLabourLaw
  else .domestic

/-! ## Contract -/

structure Terms where
  written : Bool
  openEnded : Bool
  fullTime : Bool
  deriving DecidableEq, Repr

/-- Without writing the contract is presumed for good and full time, until the contrary is proved.
    [RD:2011:1620 art. 5] «Salvo prueba en contrario, en defecto de pacto escrito, el contrato de trabajo se presumirá concertado por tiempo indefinido y a jornada completa.» «Cualquiera de las partes podrá
    exigir que el contrato se formalice por escrito, incluso durante el transcurso de la relación laboral.» -/
def presumed (written : Option Terms) (contraryProved : Option Terms) : Terms := match written, contraryProved with
  | some t, _ => t
  | none, some t => t
  | none, none => ⟨false, true, true⟩

/-- Trial: in writing, at most two months unless an agreement says otherwise.
    [RD:2011:1620 art. 6] «Podrá concertarse por escrito un periodo de prueba» «no podrá exceder de dos meses, salvo lo previsto en convenio colectivo» «con el periodo de preaviso ajustado a lo que se pacte, sin
    exceder, en ningún caso, de siete días naturales» -/
def trialValid (written : Bool) (months : Nat) (agreementMonths : Option Nat) : Bool := written && decide (months ≤ agreementMonths.getD 2)
def trialNoticeValid (days : Nat) : Bool := decide (days ≤ 7)

/-! ## Pay -/

/-- Wage of a month with board or lodging.
    [RD:2011:1620 art. 8] «se podrá descontar por tales conceptos el porcentaje que las partes acuerden, siempre y cuando quede garantizado el pago en metálico, al menos, de la cuantía del salario mínimo
    interprofesional en cómputo mensual y sin que de la suma de los diversos conceptos pueda resultar un porcentaje de descuento superior al 30 por 100 del salario total» «percibiéndose a prorrata si se realizase
    una jornada inferior» `minimumForHours` is the minimum wage of the month in proportion to the hours. -/
def monthlyPayValid (total inKind minimumForHours : NatCents) : Bool := decide (inKind ≤ total) && decide (100 * inKind ≤ 30 * total) && decide (minimumForHours ≤ total - inKind)

/-- On the minimum wage nothing at all can be deducted for board and lodging. -/
theorem no_deduction_from_minimum (k m : NatCents) (h : monthlyPayValid m k m = true) : k = 0 := by
  simp [monthlyPayValid] at h
  dsimp only [NatCents] at *; omega

/-- The 30 % bites only above a wage of ten sevenths of the minimum: below it the minimum in cash is the tighter bound. -/
theorem which_bound_is_tighter (total inKind min : NatCents) (h : 70 * total ≤ 100 * min) (c : min ≤ total - inKind) (l : inKind ≤ total) : 100 * inKind ≤ 30 * total := by
  dsimp only [NatCents] at *; omega

/-- Two extra payments a year.
    [RD:2011:1620 art. 8] «tendrá derecho a dos gratificaciones extraordinarias al año que se percibirán, salvo pacto en contrario, al finalizar cada uno de los semestres del año, en proporción al tiempo trabajado
    durante el mismo. Su cuantía será la que acuerden las partes, debiendo ser suficiente para garantizar, en todo caso, el pago en metálico, al menos, de la cuantía del salario mínimo interprofesional en cómputo
    anual.» -/
def yearValid (cashOfTwelveMonths extraOne extraTwo yearlyMinimum : NatCents) : Bool := decide (yearlyMinimum ≤ cashOfTwelveMonths + extraOne + extraTwo)

/-- By the hour, living out: the hourly minimum of the yearly decree, all in cash and with everything included.
    [RD:2011:1620 art. 8] «que incluye todos los conceptos retributivos; este salario mínimo se abonará íntegramente en metálico, en proporción a las horas efectivamente trabajadas» -/
def hourlyWageDue (hours : Nat) (hourlyMinimum agreed : NatCents) : NatCents := hours * max hourlyMinimum agreed

/-- Yearly rise without agreement: the average rise of the collective agreements, as published.
    [RD:2011:1620 art. 8] «En defecto de acuerdo se aplicará un incremento salarial anual igual al incremento salarial medio pactado en los convenios colectivos» -/
def wageAfterAYear (wage : NatCents) (agreed : Option NatCents) (averageRiseBps : BasisPoints) : NatCents := agreed.getD (wage + applyBpsFloor averageRiseBps wage)

/-! ## Time -/

/-- [RD:2011:1620 art. 9] «La jornada máxima semanal de carácter ordinario será de cuarenta horas de trabajo efectivo, sin perjuicio de los tiempos de presencia» «salvo que se acuerde su compensación con períodos
    equivalentes de descanso retribuido, las horas de presencia no podrán exceder de veinte horas semanales de promedio en un periodo de referencia de un mes y se retribuirán con un salario de cuantía no inferior al
    correspondiente a las horas ordinarias» «no estará obligado a permanecer en el hogar familiar» -/
structure Week where
  workHours : Nat
  /-- average of the month, in hours at the employer's disposal -/
  presenceHours : Nat
  presenceAgreed : Bool
  presenceCompensatedByRest : Bool
  deriving DecidableEq, Repr
def Week.valid (w : Week) : Bool :=
  decide (w.workHours ≤ 40) && (decide (w.presenceHours = 0) || (w.presenceAgreed && (w.presenceCompensatedByRest || decide (w.presenceHours ≤ 20))))

def presencePayValid (perPresenceHour perOrdinaryHour : NatCents) : Bool := decide (perOrdinaryHour ≤ perPresenceHour)

/-- With time off instead of pay the decree sets no limit in hours to presence; only the rests bound it. -/
theorem presence_unbounded_with_rest (h : Nat) : (Week.mk 40 h true true).valid = true := by simp [Week.valid]

/-- Rest between two days, in hours; the two hours missing for a live-in worker must come back within four weeks.
    [RD:2011:1620 art. 9] «deberá mediar un descanso mínimo de doce horas. El descanso entre jornadas del empleado de hogar interno podrá reducirse a diez horas, compensando el resto hasta doce horas en períodos de
    hasta cuatro semanas.» «dispondrá, al menos, de dos horas diarias para las comidas principales, y este tiempo no se computará como de trabajo» «El descanso entre jornadas será, como mínimo, de doce horas.» -/
def dailyRestValid (hours : Nat) (liveIn compensatedInFourWeeks : Bool) (age : Nat) : Bool :=
  decide (12 ≤ hours) || (liveIn && decide (18 ≤ age) && compensatedInFourWeeks && decide (10 ≤ hours))

/-- Weekly rest without a break.
    [RD:2011:1620 art. 9] «un descanso semanal de treinta y seis horas consecutivas que comprenderán, como regla general, la tarde del sábado o la mañana del lunes y el día completo del domingo» «El descanso semanal
    será, al menos, de dos días consecutivos.» -/
def weeklyRestHours (age : Nat) : Nat := if age < 18 then 48 else 36

/-- [RD:2011:1620 art. 9] «Sólo podrán realizarse ocho horas diarias de trabajo efectivo, con una pausa de treinta minutos para las jornadas superiores a cuatro horas y media.» «No podrán realizar horas
    extraordinarias ni trabajar en periodo nocturno, considerándose este el transcurrido entre las diez de la noche y las seis de la mañana.» «se tendrán en cuenta las realizadas con cada empleador» -/
def minorDayValid (hoursWithAllEmployers : List Nat) (overtime atNight : Bool) : Bool := decide (hoursWithAllEmployers.sum ≤ 8) && !overtime && !atNight

/-- Thirty calendar days of holiday, one part of at least fifteen in a row.
    [RD:2011:1620 art. 9] «El período de vacaciones anuales será de treinta días naturales, que podrá fraccionarse en dos o más periodos, si bien al menos uno de ellos será, como mínimo, de quince días naturales
    consecutivos.» «En defecto de pacto, quince días podrán fijarse por el empleador, de acuerdo con las necesidades familiares y el resto se elegirá libremente por el empleado. En este caso, las fechas deberán ser
    conocidas con dos meses de antelación al inicio de su disfrute.» «no estará obligado a residir en el domicilio familiar» -/
def holidayValid (parts : List Nat) : Bool := decide (30 ≤ parts.sum) && parts.any (15 ≤ ·)

/-- Days that the employer may set alone. -/
def setByEmployer (agreed : Bool) : Nat := if agreed then 0 else 15

/-! ## Change of household or employer -/

/-- The contract goes on with a new holder of the household, or in another town, only by agreement, presumed after seven days of work.
    [RD:2011:1620 art. 10] «sólo procederá previo acuerdo de las partes, presumiéndose este cuando el empleado de hogar siga prestando servicios, al menos, durante siete días en el mismo domicilio, pese a haber variado
    la titularidad del hogar familiar» «presumiéndose, por tanto, la conservación del contrato de trabajo cuando se continuase prestando servicios durante siete días en el nuevo domicilio» -/
def contractGoesOn (agreed : Bool) (daysWorkedAfter : Nat) : Bool := agreed || decide (7 ≤ daysWorkedAfter)

/-- Sick at the home where he lives: lodging for thirty days at least.
    [RD:2011:1620 art. 10] «tendrá derecho a permanecer alojado en el domicilio un mínimo de treinta días, salvo que, por prescripción facultativa, se recomiende su hospitalización» -/
def lodgingDays (liveIn hospitalAdvised : Bool) : Nat := if liveIn && !hospitalAdvised then 30 else 0

/-! ## End of the contract -/

/-- Grounds of their own. That they are justified is assessed. Since September 2022 an employer can no longer end the contract without a ground (*desistimiento*).
    [RD:2011:1620 art. 11] «podrá extinguirse por alguna de las siguientes causas, siempre que estén justificadas: a) Disminución de los ingresos de la unidad familiar o incremento de sus gastos por circunstancia
    sobrevenida. b) Modificación sustancial de las necesidades de la unidad familiar que justifican que se prescinda de la persona trabajadora del hogar. c) El comportamiento de la persona trabajadora que fundamente de
    manera razonable y proporcionada la pérdida de confianza de la persona empleadora.» -/
inductive Ground where
  | lessIncomeOrMoreExpense | needsChanged | lossOfTrust
  deriving DecidableEq, Repr

/-- Paragraph 3 of art. 11 now holds the presumption of dismissal; the compensation of three paragraphs is gone. -/
inductive ArtElevenThree where
  | withdrawalWithCompensation | presumptionOfDismissal
  deriving DecidableEq, Repr
def artElevenThree (d : Date) : ArtElevenThree := if d < ⟨2022, 9, 9⟩ then .withdrawalWithCompensation else .presumptionOfDismissal

/-- FINDING: a worker who does not follow the household to another town is sent for his compensation to the third paragraph of article 11.3, and an employer who will not take him along to that article too. Since 9
    September 2022 it has no such paragraph and no withdrawal. The right is stated, its amount is not.
    [RD:2011:1620 art. 10] «tendrá derecho a la indemnización prevista en el párrafo tercero del artículo 11.3» -/
theorem compensation_on_removal_lost (d : Date) (h : ¬ d < ⟨2022, 9, 9⟩) : artElevenThree d ≠ .withdrawalWithCompensation := by simp [artElevenThree, h]

/-- [RD:2011:1620 art. 11] «una indemnización, en cuantía equivalente al salario correspondiente a doce días por año de servicio con el límite de seis mensualidades» For parts of a year the text says nothing; reading
    adopted: in proportion, by days of service. -/
def compensation (dailyWage monthlyWage : NatCents) (daysOfService : Nat) : NatCents := min (12 * dailyWage * daysOfService / 365) (6 * monthlyWage)

/-- Common dismissal on objective grounds, for comparison.
    [RDLEG:2015:2 art. 53] «la indemnización de veinte días por año de servicio, prorrateándose por meses los periodos de tiempo inferiores a un año y con un máximo de doce mensualidades» -/
def commonCompensation (dailyWage monthlyWage : NatCents) (years : Nat) : NatCents := min (20 * dailyWage * years) (12 * monthlyWage)

/-- Ending a contract for reasons of the household costs less than ending any other for reasons of the firm, never more. -/
theorem household_is_cheaper (d m : NatCents) (y : Nat) : compensation d m (365 * y) ≤ commonCompensation d m y := by
  unfold compensation commonCompensation
  have e : 12 * d * (365 * y) / 365 = 12 * d * y := by
    rw [show 12 * d * (365 * y) = 365 * (12 * d * y) by rw [Nat.mul_left_comm]]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [e]
  have h : 12 * d * y ≤ 20 * d * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have k : 6 * m ≤ 12 * m := Nat.mul_le_mul_right _ (by decide)
  dsimp only [NatCents] at *; omega

/-- Days of notice.
    [RD:2011:1620 art. 11] «En el caso de que la prestación de servicios hubiera superado la duración de un año, la persona empleadora deberá conceder un plazo de preaviso cuya duración, computada desde que se comunique a la
    persona trabajadora la decisión de extinción, habrá de ser, como mínimo, de veinte días. En los demás supuestos el preaviso será de siete días.» «tendrá derecho, sin pérdida de su retribución, a una licencia de seis
    horas semanales con el fin de buscar nuevo empleo. La persona empleadora podrá sustituir el preaviso por una indemnización equivalente a los salarios de dicho período.» -/
def noticeDays (hired told : Date) : Nat := if hired.addYears 1 < told then 20 else 7

structure Termination where
  ground : Option Ground
  groundJustified : Bool
  writtenWithCause : Bool
  compensationOffered : Bool
  /-- the sum offered was wrong, but the mistake can be excused -/
  excusableError : Bool
  noticeGivenOrPaid : Bool
  liveIn : Bool
  hour : Nat
  /-- very serious breach of loyalty and trust -/
  graveBreachOfTrust : Bool
  deriving DecidableEq, Repr

inductive Outcome where
  /-- ends by the special rules -/
  | endsSpecially
  /-- the same, and the wages of the notice or the rest of the sum are owed -/
  | endsSpeciallyAndPaysRest
  /-- judged as a dismissal under the Workers' Statute -/
  | treatedAsDismissal
  /-- the hour is forbidden; the act does not say what follows -/
  | forbiddenHour
  deriving DecidableEq, Repr

/-- [RD:2011:1620 art. 11] «De incumplirse los requisitos relativos a la forma escrita de la comunicación de extinción o la puesta a disposición de la indemnización a los que se refiere el apartado anterior, se presumirá
    que la persona empleadora ha optado por la aplicación del régimen extintivo del despido regulado en el Estatuto de los Trabajadores. Esta presunción no resultará aplicable por la no concesión del preaviso o el error
    excusable en el cálculo de la indemnización, sin perjuicio de la obligación de la persona empleadora de abonar los salarios correspondientes a dicho período o al pago de la indemnización en la cuantía correcta.» «no podrá
    llevarse a cabo respecto de la empleada o empleado interno entre las diecisiete horas y las ocho horas del día siguiente, salvo que la extinción del contrato esté motivada por falta muy grave a los deberes de lealtad y
    confianza» -/
def Termination.outcome (t : Termination) : Outcome :=
  if t.liveIn && (decide (17 ≤ t.hour) || decide (t.hour < 8)) && !t.graveBreachOfTrust then .forbiddenHour
  else if t.ground.isNone || !t.groundJustified || !t.writtenWithCause || !(t.compensationOffered || t.excusableError) then .treatedAsDismissal
  else if !t.noticeGivenOrPaid || t.excusableError then .endsSpeciallyAndPaysRest
  else .endsSpecially

/-- Missing notice costs its wages only; missing writing or money turns the whole into a dismissal. -/
theorem notice_is_cheaper_than_form (g : Ground) (h : Nat) : (Termination.mk (some g) true true true false false false h false).outcome = .endsSpeciallyAndPaysRest ∧
    (Termination.mk (some g) true false true false true false h false).outcome = .treatedAsDismissal := by simp [Termination.outcome]

theorem no_withdrawal_without_ground (t : Termination) (h : t.ground = none) : t.outcome = .treatedAsDismissal ∨ t.outcome = .forbiddenHour := by
  unfold Termination.outcome; split
  · right; rfl
  · left; simp [h]

/-! ## Safety and dignity -/

/-- The duties of the decree on safety cannot be claimed until six months after the free tool for risk assessment was put at the employers' disposal; that day is an input. Training waits also for an order of the
    employment service, medical examinations for rules of the health service.
    [RD:2024:893 art. df-5] «no resultarán exigibles hasta transcurridos seis meses desde la puesta a disposición de la herramienta a la que se refiere la disposición adicional primera» «el artículo 5.3 será de aplicación a
    partir del momento en el que se dicte la Resolución» «el artículo 8.2 será de aplicación solo cuando se desarrollen las previsiones normativas» -/
inductive SafetyDuty where
  | assessment | writtenMeasures | freeProtectiveEquipment | information | training | medicalExamination
  deriving DecidableEq, Repr
def SafetyDuty.claimable (toolAvailable : Option Date) (trainingOrdered examinationsRegulated : Bool) (today : Date) (d : SafetyDuty) : Bool :=
  match toolAvailable with
  | none => false
  | some t => decide (t.addMonths 6 < today) && match d with
    | .training => trainingOrdered
    | .medicalExamination => examinationsRegulated
    | _ => true

/-- Without the tool of the institute nothing of the decree can be claimed; the decree says so also for an employer who hires an outside prevention service and needs no tool.
    [RD:2024:893 art. df-5] «incluso cuando la persona empleadora concierte dicho servicio con un servicio de prevención ajeno» -/
theorem no_tool_no_duty (a b : Bool) (t : Date) (d : SafetyDuty) : d.claimable none a b t = false := rfl

/-- The worker never pays and may leave in danger.
    [RD:2024:893 art. 2] «El coste de las medidas relativas a la seguridad y salud en el trabajo no deberá recaer en modo alguno sobre las personas trabajadoras.»
    [RD:2024:893 art. 6] «tendrá derecho a interrumpir su actividad, cuando considere que dicha actividad entraña un riesgo grave e inminente para su vida o su salud, así como a abandonar el domicilio si fuera necesario» «a
    menos que hubieran obrado de mala fe o cometido negligencia grave»
    [RD:2024:893 art. da-2] «El abandono del domicilio ante una situación de violencia o acoso sufrida por la persona trabajadora no podrá considerarse dimisión ni podrá ser causa de despido, sin perjuicio de la posibilidad de
    la persona trabajadora de solicitar la extinción del contrato» -/
inductive LeavingTheHouse where
  | danger (badFaithOrGrossNegligence : Bool) | violenceOrHarassment | withoutReason
  deriving DecidableEq, Repr
def LeavingTheHouse.mayBeHeldAgainstWorker : LeavingTheHouse → Bool
  | .danger b => b
  | .violenceOrHarassment => false
  | .withoutReason => true

/-- One training and one medical examination serve all employers; the examination needs consent and is repeated every three years.
    [RD:2024:893 art. 5] «Dicha formación será única, aunque presten servicios por cuenta de varias personas empleadoras» «En el supuesto de que aquellas entrañen riesgos excepcionales en alguno de los domicilios en los que se
    trabaje se deberá impartir una formación complementaria»
    [RD:2024:893 art. 8] «podrá ser único por cada persona trabajadora» «al menos, con una periodicidad trienal, a no ser que por decisión facultativa se establezca una periodicidad inferior» «sólo podrá llevarse a cabo cuando la
    persona trabajadora preste su consentimiento» -/
def trainingsNeeded (_employers homesWithExceptionalRisks : Nat) : Nat := 1 + homesWithExceptionalRisks

/-- Grave breach of safety lets the worker go.
    [RD:2011:1620 art. 7] «El incumplimiento grave de estas obligaciones será justa causa de dimisión del empleado.» -/
def justResignation (graveBreachOfSafety : Bool) : Bool := graveBreachOfSafety

/-! ## Worked cases -/

example : noticeDays ⟨2025, 3, 10⟩ ⟨2026, 3, 10⟩ = 7 ∧ noticeDays ⟨2025, 3, 10⟩ ⟨2026, 3, 11⟩ = 20 := by decide
example : monthlyPayValid (euros 2000) (euros 600) (euros 1400) = true ∧ monthlyPayValid (euros 2000) (euros 601) (euros 1000) = false := by decide
/-- 45 euros a day for three years: 12 × 45 × 3 = 1,620 euros. -/
example : compensation (euros 45) (euros 1350) 1095 = euros 1620 := by decide
example : (Termination.mk (some .lossOfTrust) true true true false true true 18 false).outcome = .forbiddenHour ∧
    (Termination.mk (some .lossOfTrust) true true true false true true 18 true).outcome = .endsSpecially := by decide
example : holidayValid [15, 10, 5] = true ∧ holidayValid [14, 14, 2] = false := by decide

end SpanishLaw.Labour.DomesticWork
