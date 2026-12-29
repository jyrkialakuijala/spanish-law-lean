import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Administrative sanctions in labour law and social security

Act on Infringements and Sanctions in the Social Order (Real Decreto Legislativo 5/2000), in the wording in force from 19 November 2026. Fines are per infringement.
Arts. 6 to 8 changed on that day: not informing of the essential terms of the contract or of vacancies was light before, and retaliation had no number of its own.

COVERS RDLEG:2000:5 1, 3-8, 11-13, 21-26, 39-43, 46-50, 53
LEFT OUT RDLEG:2000:5 2, 9-10, 10-bis, 14-15, 17-20, 27-38, 44-45, 51-52, 54: other subjects, employment services, agencies, migration, cooperatives, procedure
LEFT OUT RDLEG:2000:5 1, 5, 48, 49: other liability, the definition of labour infringements, competent authorities
LEFT OUT RDLEG:2000:5 46-bis: loss of aids, and what follows if the plan is not made
LEFT OUT RDLEG:2000:5 4: cooperatives
LEFT OUT RDLEG:2000:5 7, 8, 11-13, 21-26: the long lists; the cases here are those that a dispute between worker and firm turns on
LEFT OUT RDLEG:2000:5 16: discrimination in access to work belongs to the lists; aids and training do not
LEFT OUT RDLEG:2000:5 39: how each circumstance weighs; it is assessed
LEFT OUT RDLEG:2000:5 40: inspection obstructed on registration, percentages for contributions kept back, cooperatives, publication
LEFT OUT RDLEG:2000:5 41: temporary agencies
LEFT OUT RDLEG:2000:5 42, 43: posted workers, agencies, public administrations
LEFT OUT RDLEG:2000:5 46: placement agencies, aids to employment lost or paid back
LEFT OUT RDLEG:2000:5 47: job seekers without benefits, the self-employed
LEFT OUT RDLEG:2000:5 50, 53: details of obstruction and of the inspectors' records
-/

namespace SpanishLaw.Labour.LabourSanctions

open SpanishLaw.Core

/-! ## Classes and limitation -/

/-- [RDLEG:2000:5 art. 1] «Las infracciones se califican como leves, graves y muy graves» -/
inductive Class where
  | light | serious | verySerious
  deriving DecidableEq, Repr

inductive Matter where
  | labourRelations | socialSecurity | prevention
  deriving DecidableEq, Repr

/-- Years after which an infringement can no longer be sanctioned, from the day it was committed.
    [RDLEG:2000:5 art. 4] «prescriben a los tres años contados desde la fecha de la infracción, salvo lo dispuesto en los números siguientes» «Las infracciones en materia de Seguridad
    Social prescribirán a los cuatro años» «En materia de prevención de riesgos laborales, las infracciones prescribirán: al año las leves, a los tres años las graves y a los cinco años
    las muy graves» -/
def limitationYears : Matter → Class → Nat
  | .labourRelations, _ => 3
  | .socialSecurity, _ => 4
  | .prevention, .light => 1
  | .prevention, .serious => 3
  | .prevention, .verySerious => 5

/-- First day on which the infringement is barred. Not modelled: what interrupts the time. -/
def limitedOn (m : Matter) (c : Class) (committed : Date) : Date := committed.addYears (limitationYears m c)

/-- Only for prevention does the class matter to time. A missing work calendar and sexual harassment, both of labour relations, lapse after the same three years. -/
theorem class_matters_only_in_prevention (m : Matter) : (∀ c d, limitationYears m c = limitationYears m d) ↔ m ≠ .prevention := by
  constructor
  · intro h e; subst e; exact absurd (h .light .serious) (by decide)
  · intro h c d; cases m <;> first | rfl | exact absurd rfl h

/-! ## What is an infringement: chosen cases -/

inductive Act where
  -- labour relations
  | noCalendar | payslipLateOrWrongForm | formalBreach
  | noWrittenContract | temporaryContractAgainstRules | payslipHidesPayments | settlementReceiptRules | workingTime | unilateralSubstantialChange
  | representativesNotHeard | belowLegalConditions | infoOnTermsOrVacancies | equalityPlanDuties | noPayRegister
  | hiringDuringLayoff | outsourcingDuringLayoff
  | wagesUnpaid | illegalLending | collectiveDismissalWithoutProcedure | childLabour | strikersReplaced | dignity | discrimination | retaliation
  | sexualHarassment | otherHarassmentTolerated | noEqualityPlanInsteadOfSanction
  -- social security
  | leaverNotReported | noRegistration | lateRegistrationWithoutInspection | contributionsUnpaidButDeclared | contributionsUnpaidUndeclared
  | worksWhileOnBenefitUnregistered | contributionsShiftedToWorker | falseSelfEmployed | contractorNotChecked | withheldShareNotPaid
  -- prevention
  | minorPreventionBreach | noRiskAssessment | noTraining | seriousRisk | pregnancyOrNursingRules | minorsRules | graveAndImminentRisk | workNotStoppedOnOrder
  | healthDataLeaked | pactEvadingJointLiability
  deriving DecidableEq, Repr

/-- [RDLEG:2000:5 art. 6] «No exponer en lugar visible del centro de trabajo el calendario laboral vigente.» «No entregar puntualmente al trabajador el recibo de salarios»
    [RDLEG:2000:5 art. 7] «No formalizar por escrito el contrato de trabajo, cuando este requisito sea exigible o lo haya solicitado la persona trabajadora» «La transgresión de la normativa
    sobre modalidades contractuales, contratos de duración determinada y temporales» «No consignar en el recibo de salarios las cantidades realmente abonadas al trabajador.» «recibos de
    finiquito» «La transgresión de las normas y los límites legales o pactados en materia de jornada» «La modificación de las condiciones sustanciales de trabajo impuesta unilateralmente
    por el empresario» «derechos de información, audiencia y consulta de los representantes de los trabajadores» «Establecer condiciones de trabajo inferiores a las establecidas legalmente
    o por convenio colectivo» «El incumplimiento del deber de información a las personas trabajadoras» «planes y medidas de igualdad» «La formalización de nuevas contrataciones laborales
    incumpliendo la prohibición establecida en el artículo 47.7.d) del Estatuto de los Trabajadores.» «registro retributivo»
    [RDLEG:2000:5 art. 8] «El impago y los retrasos reiterados en el pago del salario debido.» «La cesión de trabajadores en los términos prohibidos por la legislación vigente.» «sin acudir
    a los procedimientos establecidos en los artículos 51, 47 y 47 bis» «trabajo de menores» «sustitución de los trabajadores en huelga por otros no vinculados al centro de trabajo al tiempo
    de su ejercicio, salvo en los casos justificados por el ordenamiento» «contrarios al respeto de la intimidad y consideración debida a la dignidad de los trabajadores»
    «discriminaciones directas o indirectas» «trato desfavorable de las personas trabajadoras como reacción ante una reclamación» «El acoso sexual» «siempre que, conocido por el empresario,
    este no hubiera adoptado las medidas necesarias para impedirlo» «cuando la obligación de realizar dicho plan responda a lo establecido en el apartado 2 del artículo 46 bis»
    «Establecer nuevas externalizaciones de actividad»
    [RDLEG:2000:5 art. 21] «No comunicar en tiempo y forma las bajas de los trabajadores»
    [RDLEG:2000:5 art. 22] «No solicitar la afiliación inicial o el alta de los trabajadores que ingresen a su servicio, o solicitar la misma, como consecuencia de actuación inspectora, fuera
    del plazo establecido.» «cuando no mediare actuación inspectora» «No comprobar por los empresarios que contraten o subcontraten» «sirviéndose de un alta indebida en un régimen de
    trabajadores por cuenta propia»
    [RDLEG:2000:5 art. 23] «cuando no se les haya dado de alta en la Seguridad Social con carácter previo al inicio de su actividad» «Pactar con sus trabajadores de forma individual o
    colectiva la obligación por parte de ellos de pagar total o parcialmente la prima o parte de cuotas a cargo del empresario» «Retener indebidamente, no ingresándola dentro de plazo, la
    parte de cuota de Seguridad Social descontada a sus trabajadores»
    [RDLEG:2000:5 art. 11] «siempre que carezcan de trascendencia grave para la integridad física o la salud de los trabajadores»
    [RDLEG:2000:5 art. 12] «No llevar a cabo las evaluaciones de riesgos» «El incumplimiento de las obligaciones en materia de formación e información suficiente y adecuada» «cree un riesgo
    grave para la integridad física o la salud»
    [RDLEG:2000:5 art. 13] «No observar las normas específicas en materia de protección de la seguridad y la salud de las trabajadoras durante los períodos de embarazo y lactancia.» «de los
    menores» «No paralizar ni suspender de forma inmediata, a requerimiento de la Inspección» «Incumplir el deber de confidencialidad en el uso de los datos relativos a la vigilancia de la
    salud» «un riesgo grave e inminente» «La suscripción de pactos que tengan por objeto la elusión, en fraude de ley, de las responsabilidades establecidas en el apartado 3 del artículo
    42» -/
def Act.classify : Act → Matter × Class
  | .noCalendar | .payslipLateOrWrongForm | .formalBreach => (.labourRelations, .light)
  | .noWrittenContract | .temporaryContractAgainstRules | .payslipHidesPayments | .settlementReceiptRules | .workingTime | .unilateralSubstantialChange
  | .representativesNotHeard | .belowLegalConditions | .infoOnTermsOrVacancies | .equalityPlanDuties | .noPayRegister | .hiringDuringLayoff => (.labourRelations, .serious)
  | .outsourcingDuringLayoff | .wagesUnpaid | .illegalLending | .collectiveDismissalWithoutProcedure | .childLabour | .strikersReplaced | .dignity | .discrimination
  | .retaliation | .sexualHarassment | .otherHarassmentTolerated | .noEqualityPlanInsteadOfSanction => (.labourRelations, .verySerious)
  | .leaverNotReported => (.socialSecurity, .light)
  | .noRegistration | .lateRegistrationWithoutInspection | .contributionsUnpaidButDeclared | .falseSelfEmployed | .contractorNotChecked => (.socialSecurity, .serious)
  | .contributionsUnpaidUndeclared | .worksWhileOnBenefitUnregistered | .contributionsShiftedToWorker | .withheldShareNotPaid => (.socialSecurity, .verySerious)
  | .minorPreventionBreach => (.prevention, .light)
  | .noRiskAssessment | .noTraining | .seriousRisk => (.prevention, .serious)
  | .pregnancyOrNursingRules | .minorsRules | .graveAndImminentRisk | .workNotStoppedOnOrder | .healthDataLeaked | .pactEvadingJointLiability => (.prevention, .verySerious)

/-- During a lay-off (Workers' Statute art. 47.7.d) hiring somebody is serious and giving the same work to another firm very serious, though one sentence forbids both.
    The first is fined for each person hired, up to 10,000 euros; the second once, up to 225,018. -/
theorem same_ban_two_classes : (Act.classify .hiringDuringLayoff).2 = .serious ∧ (Act.classify .outsourcingDuringLayoff).2 = .verySerious := by decide

/-- Harassment within the firm's sphere. For sexual harassment the text does not ask whether the employer knew; for the other forms that it names, also that by reason of sex, he
    answers only if he knew and did not take the measures needed.
    [RDLEG:2000:5 art. 8] «El acoso sexual, cuando se produzca dentro del ámbito a que alcanzan las facultades de dirección empresarial, cualquiera que sea el sujeto activo de la misma.» -/
def harassmentInfringement (sexual knew actedAgainstIt : Bool) : Bool := sexual || (knew && !actedAgainstIt)
theorem ignorance_excuses_only_non_sexual (a : Bool) : harassmentInfringement true false a = true ∧ harassmentInfringement false false a = false := by cases a <;> decide

/-- Cases counted once for each worker concerned.
    [RDLEG:2000:5 art. 7] «A estos efectos se considerará una infracción por cada una de las personas trabajadoras afectadas.»
    [RDLEG:2000:5 art. 22] «A estos efectos se considerará una infracción por cada uno de los trabajadores afectados.»
    [RDLEG:2000:5 art. 23] «una infracción por cada una de las personas trabajadoras que hayan solicitado, obtenido o disfruten fraudulentamente de las prestaciones de Seguridad Social» -/
def Act.perWorker : Act → Bool
  | .temporaryContractAgainstRules | .hiringDuringLayoff | .noRegistration | .falseSelfEmployed | .contractorNotChecked | .worksWhileOnBenefitUnregistered => true
  | _ => false

def infringements (a : Act) (workers : Nat) : Nat := if a.perWorker then workers else 1

/-! ## Amounts -/

inductive Grade where
  | minimum | medium | maximum
  deriving DecidableEq, Repr

/-- A range of fines in euros, both ends included. -/
structure Range where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

/-- General scale.
    [RDLEG:2000:5 art. 40] «a) Las leves, en su grado mínimo, con multas de 70 a 150 euros; en su grado medio, de 151 a 370 euros; y en su grado máximo, de 371 a 750 euros. b) Las graves con
    multa, en su grado mínimo, de 751 a 1.500 euros, en su grado medio de 1.501 a 3.750 euros; y en su grado máximo de 3.751 a 7.500 euros. c) Las muy graves con multa, en su grado mínimo, de
    7.501 a 30.000 euros; en su grado medio de 30.001 a 120.005 euros; y en su grado máximo de 120.006 euros a 225.018 euros.» -/
def generalRange : Class → Grade → Range
  | .light, .minimum => ⟨70, 150⟩
  | .light, .medium => ⟨151, 370⟩
  | .light, .maximum => ⟨371, 750⟩
  | .serious, .minimum => ⟨751, 1500⟩
  | .serious, .medium => ⟨1501, 3750⟩
  | .serious, .maximum => ⟨3751, 7500⟩
  | .verySerious, .minimum => ⟨7501, 30000⟩
  | .verySerious, .medium => ⟨30001, 120005⟩
  | .verySerious, .maximum => ⟨120006, 225018⟩

/-- Prevention of risks.
    [RDLEG:2000:5 art. 40] «a) Las leves, en su grado mínimo, con multa de 45 a 485 euros; en su grado medio, de 486 a 975 euros; y en su grado máximo, de 976 a 2.450 euros. b) Las graves con
    multa, en su grado mínimo, de 2.451 a 9.830 euros; en su grado medio, de 9.831 a 24.585 euros; y en su grado máximo, de 24.586 a 49.180 euros. c) Las muy graves con multa, en su grado
    mínimo, de 49.181 a 196.745 euros; en su grado medio, de 196.746 a 491.865 euros; y en su grado máximo, de 491.866 a 983.736 euros.» -/
def preventionRange : Class → Grade → Range
  | .light, .minimum => ⟨45, 485⟩
  | .light, .medium => ⟨486, 975⟩
  | .light, .maximum => ⟨976, 2450⟩
  | .serious, .minimum => ⟨2451, 9830⟩
  | .serious, .medium => ⟨9831, 24585⟩
  | .serious, .maximum => ⟨24586, 49180⟩
  | .verySerious, .minimum => ⟨49181, 196745⟩
  | .verySerious, .medium => ⟨196746, 491865⟩
  | .verySerious, .maximum => ⟨491866, 983736⟩

/-- Range of a case. `none` where the fine is a percentage of unpaid contributions (`contributionRange`).
    [RDLEG:2000:5 art. 40] «se sancionarán con la multa siguiente: en su grado mínimo, de 1.000 a 2.000 euros; en su grado medio, de 2.001 a 5.000 euros y, en su grado máximo, de 5.001 a
    10.000 euros» «La infracción grave de los artículos 22.2, 22.7 a) y 22.16 se sancionará con la multa siguiente: en su grado mínimo, de 3.750 a 7.500 euros; en su grado medio, de 7.501 a
    9.600 euros y, en su grado máximo, de 9.601 a 12.000 euros.» «La infracción muy grave del artículo 23.1.a) se sancionará con la multa siguiente: en su grado mínimo, de 12.001 a 30.000
    euros» -/
def Act.range (a : Act) (g : Grade) : Option Range :=
  match a, g with
  | .temporaryContractAgainstRules, .minimum | .hiringDuringLayoff, .minimum => some ⟨1000, 2000⟩
  | .temporaryContractAgainstRules, .medium | .hiringDuringLayoff, .medium => some ⟨2001, 5000⟩
  | .temporaryContractAgainstRules, .maximum | .hiringDuringLayoff, .maximum => some ⟨5001, 10000⟩
  | .noRegistration, .minimum | .falseSelfEmployed, .minimum => some ⟨3750, 7500⟩
  | .noRegistration, .medium | .falseSelfEmployed, .medium => some ⟨7501, 9600⟩
  | .noRegistration, .maximum | .falseSelfEmployed, .maximum => some ⟨9601, 12000⟩
  | .worksWhileOnBenefitUnregistered, .minimum => some ⟨12001, 30000⟩
  | .contributionsUnpaidButDeclared, _ | .contributionsUnpaidUndeclared, _ | .withheldShareNotPaid, _ => none
  | _, _ => match a.classify with
    | (.prevention, c) => some (preventionRange c g)
    | (_, c) => some (generalRange c g)

/-- Fine for unpaid contributions, lower and upper end in basis points of the debt with surcharges, interest and costs.
    [RDLEG:2000:5 art. 40] «en su grado mínimo, con multa del 50 al 65 por ciento» «en su grado medio, con multa del 65,01 al 80 por ciento; y en su grado máximo, con multa del 80,01 al 100 por
    ciento» «en su grado mínimo, con multa del 100,01 al 115 por ciento» «en su grado medio, con multa del 115,01 al 130 por ciento; y en su grado máximo, con multa del 130,01 al 150 por
    ciento» -/
def contributionRange (declared : Bool) : Grade → Range
  | .minimum => if declared then ⟨5000, 6500⟩ else ⟨10001, 11500⟩
  | .medium => if declared then ⟨6501, 8000⟩ else ⟨11501, 13000⟩
  | .maximum => if declared then ⟨8001, 10000⟩ else ⟨13001, 15000⟩

/-- Declaring the debt in time always makes the fine for not paying lighter, whatever the grade. -/
theorem declaring_pays (g h : Grade) : (contributionRange true g).high < (contributionRange false h).low := by cases g <;> cases h <;> decide

/-- Grade by the debt, in cents. `none`: the sum falls between the brackets.
    [RDLEG:2000:5 art. 39] «la sanción se impondrá en grado mínimo cuando la cuantía no ingresada, incluyendo recargos e intereses, no supere los 10.000 euros, en su grado medio cuando dicha
    cuantía esté comprendida entre 10.001 y 25.000 euros, y en su grado máximo cuando sea superior a los 25.000 euros. En todo caso, se impondrá la sanción en su grado máximo, cualquiera que
    fuera la cantidad no ingresada, cuando el sujeto responsable hubiera cotizado en cuantía inferior a la debida mediante la ocultación o falsedad» -/
def gradeByDebt (debt : NatCents) (hiddenOrFalse : Bool) : Option Grade :=
  if hiddenOrFalse || decide (euros 25000 < debt) then some .maximum
  else if debt ≤ euros 10000 then some .minimum
  else if euros 10001 ≤ debt then some .medium
  else none

/-- FINDING: a debt of more than 10,000 and less than 10,001 euros has no grade. -/
theorem debt_without_grade : gradeByDebt (euros 10000 + 50) false = none ∧ gradeByDebt (euros 10000) false = some .minimum ∧
    gradeByDebt (euros 10001) false = some .medium := by decide

theorem only_that_euro_is_missing (d : NatCents) (h : Bool) : gradeByDebt d h = none ↔ h = false ∧ euros 10000 < d ∧ d < euros 10001 := by
  unfold gradeByDebt euros
  cases h <;> simp [NatCents]
  · constructor
    · intro k
      split at k <;> (try split at k) <;> (try split at k) <;> simp_all
    · intro k
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The ranges leave no gap in whole euros and never overlap, within a class. -/
theorem ranges_touch (c : Class) : (generalRange c .minimum).high + 1 = (generalRange c .medium).low ∧ (generalRange c .medium).high + 1 = (generalRange c .maximum).low ∧
    (preventionRange c .minimum).high + 1 = (preventionRange c .medium).low ∧ (preventionRange c .medium).high + 1 = (preventionRange c .maximum).low := by cases c <;> decide

/-- In the serious and very serious classes the fines on prevention are higher in every grade than the general ones; in the light class only the lowest fine is lower. -/
theorem prevention_costs_more (g : Grade) : (generalRange .serious g).high < (preventionRange .serious g).high ∧ (generalRange .verySerious g).high < (preventionRange .verySerious g).high ∧
    (generalRange .serious g).low < (preventionRange .serious g).low ∧ (generalRange .verySerious g).low < (preventionRange .verySerious g).low ∧
    (generalRange .light g).high < (preventionRange .light g).high ∧ (preventionRange .light .minimum).low < (generalRange .light .minimum).low := by cases g <;> decide

/-- Nothing that aggravates or mitigates: the lowest part of the lowest grade; a lasting infringement: the highest of its class.
    [RDLEG:2000:5 art. 39] «Cuando no se considere relevante a estos efectos ninguna de las circunstancias enumeradas en dichos apartados, la sanción se impondrá en el grado mínimo en su tramo
    inferior.» «Se sancionará en el máximo de la calificación que corresponda toda infracción que consista en la persistencia continuada de su comisión.» -/
def gradeFrom (persistent anyCircumstance : Bool) (assessed : Option Grade) : Option Grade :=
  if persistent then some .maximum else if anyCircumstance then assessed else some .minimum

/-- Repeated within a year: the most that can be imposed.
    [RDLEG:2000:5 art. 41] «Existe reincidencia cuando se comete una infracción del mismo tipo y calificación que la que motivó una sanción anterior en el plazo de los 365 días siguientes a la
    notificación de ésta ; en tal supuesto se requerirá que la resolución sancionadora hubiere adquirido firmeza.» «podrá incrementarse hasta el duplo del grado de la sanción correspondiente
    a la infracción cometida, sin exceder, en ningún caso, de las cuantías máximas previstas en el artículo anterior para cada clase de infracción» -/
def repeated (sameTypeAndClass earlierFinal : Bool) (earlierNotified committed : Date) : Bool :=
  sameTypeAndClass && earlierFinal && decide (earlierNotified ≤ committed) && decide (committed ≤ earlierNotified.addDays 365)

def repeatCeiling (grade classMaximum : Range) : Nat := min (2 * grade.high) classMaximum.high

/-- Repetition cannot raise a fine that already stands at the highest grade. -/
theorem worst_offender_unmoved (c : Class) : repeatCeiling (generalRange c .maximum) (generalRange c .maximum) = (generalRange c .maximum).high ∧
    repeatCeiling (preventionRange c .maximum) (preventionRange c .maximum) = (preventionRange c .maximum).high := by cases c <;> decide

/-- Several workers without registration found in one visit: each fine rises, up to a ceiling.
    [RDLEG:2000:5 art. 40] «Un 20 por ciento en cada infracción cuando se trate de dos trabajadores, beneficiarios o solicitantes.» «Un 30 por ciento en cada infracción cuando se trate de tres»
    «Un 40 por ciento en cada infracción cuando se trate de cuatro» «Un 50 por ciento en cada infracción cuando se trate de cinco o más» «En ningún caso, la cuantía correspondiente a la
    infracción prevista en el artículo 22.2 podrá exceder de 12.000 euros, ni la prevista en el artículo 23.1.a) podrá exceder de 225.018 euros» -/
def unregisteredFine (each : NatCents) (workers : Nat) (onBenefits : Bool) : NatCents :=
  let more := if workers ≤ 1 then 0 else if workers = 2 then 20 else if workers = 3 then 30 else if workers = 4 then 40 else 50
  workers * min (each + each * more / 100) (euros (if onBenefits then 225018 else 12000))

theorem unregistered_ceiling (e : NatCents) (w : Nat) : unregisteredFine e w false ≤ w * euros 12000 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

/-- Halved if the employer accepts and pays the debt found in the same visit, provided the debt is above the fine.
    [RDLEG:2000:5 art. 40] «se reducirán automáticamente al 50 por ciento de su cuantía si el sujeto infractor manifiesta su conformidad con la liquidación practicada, ingresando su importe en el
    plazo procedente. Esta reducción automática solo podrá aplicarse en el supuesto de que la cuantía de la liquidación supere la de la sanción propuesta inicialmente.» -/
def afterAcceptance (fine debt : NatCents) (acceptedAndPaid : Bool) : NatCents := if acceptedAndPaid && decide (fine < debt) then fine / 2 else fine

/-- FINDING: a larger debt can cost less altogether, because the halving asks that the debt pass the fine. With a fine of 5,000 euros, a debt of 5,000 costs 10,000 and one of 5,001 costs 7,501. -/
theorem owing_more_costs_less : afterAcceptance (euros 5000) (euros 5000) true + euros 5000 = euros 10000 ∧
    afterAcceptance (euros 5000) (euros 5001) true + euros 5001 = euros 7501 := by decide

/-! ## Sanctions on persons who receive unemployment benefit -/

inductive BenefitLoss where
  | months (n : Nat) | wholeBenefit
  deriving DecidableEq, Repr

/-- Loss of unemployment benefit or subsidy for the `n`-th infringement of the same class, each within 365 days of the one before. The scale is that for the cases of arts. 24.2-4 and 25.3-4;
    other light ones cost a month and other serious ones three months each time. The benefit of the self-employed for ceasing activity has scales of its own.
    [RDLEG:2000:5 art. 47] «1.ª infracción. Pérdida de un mes de prestaciones. 2.ª infracción. Pérdida de tres meses de prestaciones. 3.ª infracción. Pérdida de seis meses de prestaciones. 4.ª
    infracción. Extinción de prestaciones.» «1.ª Infracción. Pérdida de 3 meses de prestaciones. 2.ª Infracción. Pérdida de 6 meses de prestaciones. 3.ª Infracción. Extinción de prestaciones.»
    «Las muy graves, con pérdida de la pensión o prestaciones durante un período de seis meses, y en el caso de las prestaciones o subsidios por desempleo o de la prestación por cese de
    actividad del trabajador autónomo, con la extinción.»
    [RDLEG:2000:5 art. 25] «Rechazar una oferta de empleo adecuada»
    [RDLEG:2000:5 art. 26] «Compatibilizar la solicitud o el percibo de prestaciones o subsidio por desempleo, así como la prestación por cese de actividad de los trabajadores autónomos, con el
    trabajo por cuenta propia o con el trabajo por cuenta ajena, salvo en los casos expresamente previstos» -/
def unemployedLoses : Class → Nat → Option BenefitLoss
  | _, 0 => none
  | .light, 1 => some (.months 1)
  | .light, 2 => some (.months 3)
  | .light, 3 => some (.months 6)
  | .light, _ => some .wholeBenefit
  | .serious, 1 => some (.months 3)
  | .serious, 2 => some (.months 6)
  | .serious, _ => some .wholeBenefit
  | .verySerious, _ => some .wholeBenefit

/-- The second light one weighs as the first serious one. -/
theorem light_repeated_is_serious : unemployedLoses .light 2 = unemployedLoses .serious 1 ∧ unemployedLoses .light 3 = unemployedLoses .serious 2 := by decide

/-- On sick pay, missing a medical examination without cause ends the benefit.
    [RDLEG:2000:5 art. 47] «salvo las de su número 2 en las prestaciones por incapacidad temporal, en las que la sanción será de extinción de la prestación» -/
def sickPayMissedExamination (justified : Bool) : Option BenefitLoss := if justified then none else some .wholeBenefit

/-! ## Beside the fine -/

/-- Criminal court first, and never twice for the same.
    [RDLEG:2000:5 art. 3] «No podrán sancionarse los hechos que hayan sido sancionados penal o administrativamente, en los casos en que se aprecie identidad de sujeto, de hecho y de fundamento.»
    «se abstendrá de seguir el procedimiento sancionador mientras la autoridad judicial no dicte sentencia firme» -/
inductive Course where
  | goOn | wait | barred
  deriving DecidableEq, Repr
def course (punishedForTheSame possibleCrime courtDecided : Bool) : Course :=
  if punishedForTheSame then .barred else if possibleCrime && !courtDecided then .wait else .goOn

/-- Longest time in months for which the employer may be shut out from employment aids. `again`: a second infringement of art. 22.2 committed within 365 days of the first; several workers
    at once are no repetition.
    [RDLEG:2000:5 art. 46] «Podrán ser excluidos del acceso a tales ayudas, subvenciones, bonificaciones y beneficios por un período máximo de dos años» «si bien el plazo de exclusión previsto en la
    letra b) podrá ser de un año. En caso de reiteración de la conducta tipificada en el artículo 22.2, el plazo de exclusión podrá ampliarse a dos años.»
    [RDLEG:2000:5 art. 46-bis] «Podrán ser excluidos del acceso a tales beneficios por un período de seis meses a dos años» «podrán ser sustituidas por la elaboración y aplicación de un plan de
    igualdad en la empresa, y siempre que la empresa no estuviere obligada a la elaboración de dicho plan» -/
def exclusionMonths : Act → Bool → Option Nat
  | .noRegistration, again => some (if again then 24 else 12)
  | .discrimination, _ | .sexualHarassment, _ | .otherHarassmentTolerated, _ => some 24
  | .worksWhileOnBenefitUnregistered, _ | .contributionsUnpaidUndeclared, _ | .contributionsShiftedToWorker, _ | .withheldShareNotPaid, _ => some 24
  | _, _ => none

/-- [RDLEG:2000:5 art. 46-bis] For sex discrimination only, and only a firm without a duty to have a plan. -/
def planInsteadOfAccessory (sexDiscrimination alreadyObliged authorityAgrees : Bool) : Bool := sexDiscrimination && !alreadyObliged && authorityAgrees

/-- What the inspector found is presumed true until disproved.
    [RDLEG:2000:5 art. 53] «tendrán presunción de certeza, sin perjuicio de las pruebas que en defensa de los respectivos derechos e intereses puedan aportar los interesados» -/
def factStands (recordedByInspector disproved provedOtherwise : Bool) : Bool := (recordedByInspector && !disproved) || provedOtherwise

/-- Obstruction: slow answers are light, unless asked for during a visit about papers that belong at the workplace; shutting the door is very serious, and so is a repeated serious
    obstruction; the rest is serious.
    [RDLEG:2000:5 art. 50] «se calificarán como graves, excepto los supuestos comprendidos en los apartados 3 y 4 de este artículo» «mero retraso en el cumplimiento de las obligaciones de información,
    comunicación o comparecencia» «impedir la entrada o permanencia en el centro de trabajo» «coacción, amenaza o violencia» «salvo que dichas obligaciones sean requeridas en el curso de una visita de inspección y estén referidas a documentos o información que deban obrar o
    facilitarse en el centro de trabajo» «así como la reiteración en las conductas de obstrucción calificadas como graves» -/
def obstruction (mereDelay askedDuringVisit entryDeniedOrViolence repeatedSerious : Bool) : Class :=
  if entryDeniedOrViolence || repeatedSerious then .verySerious else if mereDelay && !askedDuringVisit then .light else .serious

/-- The inspector may warn instead, if no worker was harmed.
    [RDLEG:2000:5 art. 49] «cuando las circunstancias del caso así lo aconsejen y siempre que no se deriven daños ni perjuicios directos a los trabajadores, podrá advertir y aconsejar, en vez de
    iniciar un procedimiento sancionador» -/
def warningPossible (directHarm circumstancesAdvise : Bool) : Bool := !directHarm && circumstancesAdvise

/-! ## Worked cases -/

/-- Three workers on temporary contracts against the rules, lowest grade: from 3,000 to 6,000 euros in all. -/
example : (Act.range .temporaryContractAgainstRules .minimum).map (fun r => (infringements .temporaryContractAgainstRules 3 * r.low, infringements .temporaryContractAgainstRules 3 * r.high)) =
    some (3000, 6000) := by decide
example : Act.range .wagesUnpaid .minimum = some ⟨7501, 30000⟩ ∧ Act.range .noTraining .medium = some ⟨9831, 24585⟩ := by decide
example : infringements .worksWhileOnBenefitUnregistered 2 = 2 ∧ infringements .wagesUnpaid 2 = 1 := by decide
example : obstruction true false false false = .light ∧ obstruction true true false false = .serious := by decide
example : unregisteredFine (euros 3750) 3 false = euros 14625 ∧ unregisteredFine (euros 9000) 5 false = euros 60000 := by decide
example : limitedOn .prevention .light ⟨2025, 2, 10⟩ = ⟨2026, 2, 10⟩ ∧ limitedOn .socialSecurity .light ⟨2025, 2, 10⟩ = ⟨2029, 2, 10⟩ := by decide
example : repeated true true ⟨2025, 6, 1⟩ ⟨2026, 6, 1⟩ = true ∧ repeated true true ⟨2025, 6, 1⟩ ⟨2026, 6, 2⟩ = false := by decide

end SpanishLaw.Labour.LabourSanctions
