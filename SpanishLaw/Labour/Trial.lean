import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Months

/-!
# Trial period and clauses that bind the employee

How long a trial can last, for whom it is void, who may end the contract during it; ban on working for others, full dedication, competition
after the end, duty to stay after a specialization; requests to move to a more stable job.

COVERS RDLEG:2015:2 14, 21, 21-bis
COVERS RD:2025:1065 24
LEFT OUT RDLEG:2015:2 11: everything but the trial of the training contracts; see `FixedTerm`
LEFT OUT RDLEG:2015:2 da-30: public bodies apply art. 21 bis by the rules on access and posts of their own staff
LEFT OUT RDLEG:2015:2 21-bis: information on vacant jobs (art. 21 bis.3) and procedures set by agreement within the same limits (art. 21 bis.4)

Arts. 14, 21.1 and 21 bis have their present wording from 19 November 2026 (Real Decreto-ley 39/2026). No text says whether a trial agreed before that
day keeps the older limits, which are not given here (`Contracts.newWordingBinds`). Senior managers (`SeniorManagers`), household employees,
professional athletes and other special relations have rules of their own.
-/

namespace SpanishLaw.Labour.Trial

open SpanishLaw.Core

/-! ## Longest trial -/

/-- The contract, as far as the trial depends on it. A fixed term is given by its first and last day. -/
inductive Contract where
  | indefinite
  | fixedTerm (first last : Date)
  /-- *Formación en alternancia*, work alternated with study. -/
  | dualTraining
  /-- *Práctica profesional*, the first work after the studies. -/
  | professionalPractice
  deriving DecidableEq, Repr

/-- The limit set by the law itself; `none`: no trial at all. `titled`: a technician with a degree. `staff`: persons employed by the firm.
    [RDLEG:2015:2 art. 14] «La duración del periodo de prueba no podrá exceder de seis meses para técnicos y técnicas tituladas, ni de dos meses para
    las demás personas trabajadoras. En las empresas de menos de veinticinco personas trabajadoras, el periodo de prueba no podrá exceder de tres
    meses para las que no sean técnicas tituladas. En el supuesto de contratos de trabajo de duración determinada que se concierten por un periodo
    igual o superior a seis meses, el periodo de prueba no podrá exceder de un mes. Para contratos de duración determinada inferiores a seis meses,
    el periodo de prueba se reducirá en esta misma proporción.»
    [RDLEG:2015:2 art. 11] «No podrá establecerse periodo de prueba en estos contratos.» is said of training alternated with work. Reading adopted:
    one month for six is a sixth of the days of the contract, parts of a day left out. -/
def legalMax (c : Contract) (titled : Bool) (staff : Nat) : Option Span :=
  match c with
  | .indefinite => some (if titled then .months 6 else if staff < 25 then .months 3 else .months 2)
  | .fixedTerm first last =>
      some (if first.addMonths 6 ≤ last.addDays 1 then .months 1 else .days ((first.daysBetween last + 1) / 6).toNat)
  | .dualTraining => none
  | .professionalPractice => some (.months 1)

/-- Last day of a trial of that length whose first day is the first day of work. -/
def lastDay (first : Date) (s : Span) : Date := (s.lastDay first).addDays (-1)

/-- What the collective agreement says. `justified`: the agreement itself gives a reason that the law admits for going beyond the limit. -/
structure AgreementRule where
  length : Span
  justified : Finding
  deriving DecidableEq, Repr

/-- Last day on which a trial that began on `first` can still run.
    [RDLEG:2015:2 art. 14] «Podrá concertarse por escrito un periodo de prueba, en los términos que, en su caso, se establezcan en los convenios
    colectivos. En todo caso, su duración no podrá superar los límites máximos previstos en los apartados siguientes, salvo que se justifique en el
    propio convenio colectivo una duración superior por la naturaleza del empleo, por el interés de la persona trabajadora o por la necesidad de
    evaluar su idoneidad en caso de suspensión de la relación laboral.» Readings adopted: a shorter term in the agreement binds the contract; a
    longer one without the reason is worth the limit of the law. For training alternated with work no agreement can allow a trial. For professional
    practice a longer term in the agreement gives `none`, as act and regulation disagree (`practice_trial_by_agreement`). `none` also: not assessed;
    `some none`: no trial. -/
def longestUntil (c : Contract) (titled : Bool) (staff : Nat) (a : Option AgreementRule) (first : Date) : Option (Option Date) :=
  match legalMax c titled staff, a with
  | none, _ => some none
  | some m, none => some (some (lastDay first m))
  | some m, some r =>
      if lastDay first r.length ≤ lastDay first m then some (some (lastDay first r.length))
      else if c = .professionalPractice then none
      else (r.justified.decide (lastDay first r.length) (lastDay first m)).map some

/-- Whether a trial can be agreed at all. [RDLEG:2015:2 art. 14] «Será nulo el pacto que establezca un periodo de prueba cuando la persona trabajadora
    haya ya desempeñado las mismas funciones con anterioridad en la empresa, bajo cualquier modalidad de contratación.» How long ago does not
    matter. [RDLEG:2015:2 art. 11] «Si al término del contrato la persona continuase en la empresa, no podrá concertarse un nuevo periodo de prueba»
    -/
def pactValid (written sameFunctionsBefore afterTrainingContract : Bool) : Bool := written && !sameFunctionsBefore && !afterTrainingContract

/-- For an indefinite contract a degree gives the longest trial, and the small firm has a month more than the others. -/
theorem order_of_limits (n : Nat) :
    legalMax .indefinite true n = some (.months 6) ∧ legalMax .indefinite false 24 = some (.months 3) ∧
    legalMax .indefinite false 25 = some (.months 2) := ⟨rfl, rfl, rfl⟩

/-- More months, later end. -/
theorem longer_limit_later_end (first : Date) (h : Real first) (a b : Nat) (k : a < b) :
    (Span.months a).lastDay first < (Span.months b).lastDay first := addMonths_strict first h k

/-- For a fixed term neither the degree nor the size of the firm matters. -/
theorem fixed_term_same_for_all (f l : Date) (t u : Bool) (m n : Nat) :
    legalMax (.fixedTerm f l) t m = legalMax (.fixedTerm f l) u n := by simp only [legalMax]

/-- An agreement can always shorten the trial, and lengthens it only with a reason. -/
theorem no_reason_no_longer (c : Contract) (t : Bool) (n : Nat) (s m : Span) (first : Date) (h : legalMax c t n = some m)
    (i : c ≠ .professionalPractice) (k : ¬ lastDay first s ≤ lastDay first m) :
    longestUntil c t n (some ⟨s, .denied⟩) first = some (some (lastDay first m)) := by
  unfold longestUntil; rw [h]; simp only [ite_eq_right k, ite_eq_right i, Finding.decide, Option.map_some]

/-- FINDING: the act and its regulation disagree on the trial of a contract for professional practice. The Statute lets a collective agreement
    depart from the month without a direction, so upwards too; the regulation admits only a shorter term. An agreement for two months is allowed
    by the one text and not by the other.
    [RDLEG:2015:2 art. 11] «Se podrá establecer un periodo de prueba que en ningún caso podrá exceder de un mes, salvo lo dispuesto en convenio
    colectivo.» [RD:2025:1065 art. 24] «se podrá establecer un periodo de prueba que no podrá exceder de un mes, salvo que por convenio colectivo se
    establezca una duración inferior» -/
theorem practice_trial_by_agreement :
    let byAct (agreement : Span) := agreement.lastDay ⟨2027, 1, 4⟩
    let byRegulation (agreement : Span) := (agreement.lastDay ⟨2027, 1, 4⟩).min ((Span.months 1).lastDay ⟨2027, 1, 4⟩)
    byAct (.months 2) = ⟨2027, 3, 4⟩ ∧ byRegulation (.months 2) = ⟨2027, 2, 4⟩ ∧ byAct (.days 15) = byRegulation (.days 15) := by decide

/-- A contract from 1 February to 31 July 2027 lasts six months: one month of trial, to 28 February. One that ends on 30 July lasts 180 days: thirty
    days of trial, to 2 March, so two days more than the longer contract. Three months, from 1 February to 30 April: fourteen days. -/
theorem fixed_term_example :
    longestUntil (.fixedTerm ⟨2027, 2, 1⟩ ⟨2027, 7, 31⟩) true 100 none ⟨2027, 2, 1⟩ = some (some ⟨2027, 2, 28⟩) ∧
    longestUntil (.fixedTerm ⟨2027, 2, 1⟩ ⟨2027, 7, 30⟩) true 100 none ⟨2027, 2, 1⟩ = some (some ⟨2027, 3, 2⟩) ∧
    longestUntil (.fixedTerm ⟨2027, 2, 1⟩ ⟨2027, 4, 30⟩) false 10 none ⟨2027, 2, 1⟩ = some (some ⟨2027, 2, 14⟩) := by decide

/-! ## Ending the contract during the trial -/

/-- Events that stop the count of the trial, if both parties so agree. -/
inductive Event where
  | temporaryIncapacity | birth | adoption | custodyForAdoption | fostering | riskInPregnancy | riskInNursing | genderViolence | other
  deriving DecidableEq, Repr

/-- Days added to the trial by an event. [RDLEG:2015:2 art. 14] «Las situaciones de incapacidad temporal, nacimiento, adopción, guarda con fines de
    adopción, acogimiento, riesgo durante el embarazo, riesgo durante la lactancia, violencia de género, que afecten a la persona trabajadora
    durante el periodo de prueba, interrumpen el cómputo del mismo siempre que se produzca acuerdo entre ambas partes.» Reading adopted: the count
    stands still and goes on afterwards; it does not begin anew. -/
def daysAdded (e : Event) (agreed : Bool) (days : Nat) : Nat := if agreed && e ≠ .other then days else 0

/-- Without an agreement an illness of forty days uses up the trial. -/
theorem illness_consumes_the_trial (e : Event) (d : Nat) : daysAdded e false d = 0 := by simp [daysAdded]

inductive EndedBy where
  | employee | employer
  deriving DecidableEq, Repr

inductive Ending where
  /-- No cause, no notice, no compensation, unless the agreement or the contract gives them. -/
  | free
  /-- After the last day of the trial the rules on dismissal and resignation hold. -/
  | ordinaryRules
  | void
  deriving DecidableEq, Repr

/-- What an ending on `day` is, in a valid trial that runs until `until_`.
    [RDLEG:2015:2 art. 14] «la persona trabajadora tendrá los derechos y obligaciones correspondientes al puesto de trabajo que desempeñe como si
    fuera de plantilla, excepto los derivados de la resolución de la relación laboral, que podrá producirse a instancia de cualquiera de las
    partes durante su transcurso. La resolución a instancia empresarial será nula en el caso de las trabajadoras por razón de embarazo, desde la
    fecha de inicio del embarazo hasta el comienzo del período de suspensión a que se refiere el artículo 48.4, o maternidad, salvo que concurran
    motivos no relacionados con el embarazo o maternidad.» `protectedTime`: that time, or maternity. The article does not ask that the employer
    knew. As the unrelated reason saves the ending, `none` while it is not assessed. Not modelled: other endings that are void because they
    discriminate (art. 17, `Contracts`). -/
def endingDuringTrial (by_ : EndedBy) (day until_ : Date) (protectedTime : Bool) (unrelatedReason : Finding) : Option Ending :=
  if ¬ day ≤ until_ then some .ordinaryRules
  else match by_ with
    | .employee => some .free
    | .employer => if protectedTime then unrelatedReason.decide .free .void else some .free

/-- In that time the employer who has no other reason cannot end the contract, though no cause is asked from anybody else. -/
theorem pregnancy_reverses_the_rule (d u : Date) (h : d ≤ u) :
    endingDuringTrial .employer d u false .denied = some .free ∧ endingDuringTrial .employer d u true .denied = some .void ∧
    endingDuringTrial .employee d u true .denied = some .free := by simp [endingDuringTrial, h, Finding.decide]

/-- Seniority after the trial. [RDLEG:2015:2 art. 14] «Transcurrido el periodo de prueba sin que se haya producido el desistimiento, el contrato
    producirá plenos efectos, computándose el tiempo de los servicios prestados en la antigüedad de la persona trabajadora en la empresa.» -/
def seniorityFrom (firstDayOfWork _endOfTrial : Date) : Date := firstDayOfWork

/-! ## Work for others while the contract runs -/

/-- Objective reasons for a restriction. -/
inductive Incompatibility where
  | healthAndSafety | businessConfidentiality | integrityOfPublicService | conflictOfInterest
  /-- The list gives examples; whether another reason is objective is assessed. -/
  | other (objective : Finding)
  deriving DecidableEq, Repr

/-- Whether the employer can restrict work for another. [RDLEG:2015:2 art. 21] «La empresa no podrá prohibir ni limitar la prestación de servicios
    para otras empresas por parte de las personas trabajadoras, sin que en ningún caso puedan sufrir un trato desfavorable por dicha situación. Solo
    cabrán restricciones por incompatibilidad basadas en causas objetivas, como la salud y la seguridad, la protección de la confidencialidad
    empresarial, la integridad del servicio público y la prevención de conflictos de intereses. Lo anterior se entenderá sin perjuicio de un pacto
    de plena dedicación mediante compensación económica.» A pact without compensation does not count. That a listed reason really is present is
    presupposed. The freedom is to work for others, not to compete: [RDLEG:2015:2 art. 5] «No concurrir con la actividad de la empresa, en los
    términos fijados en esta ley.» remains a duty; whether competing is a conflict of interest of its own the article does not say. -/
def restrictionAllowed (pact compensated : Bool) (reason : Option Incompatibility) : Option Bool :=
  if pact && compensated then some true
  else match reason with
    | none => some false
    | some (.other f) => f.decide true false
    | some _ => some true

/-- An exclusivity clause without money in return is worth no more than no clause. -/
theorem unpaid_exclusivity_is_worthless (r : Option Incompatibility) :
    restrictionAllowed true false r = restrictionAllowed false false r := rfl

/-- First day on which the employee is free from a paid full dedication. [RDLEG:2015:2 art. 21] «el trabajador podrá rescindir el acuerdo y recuperar
    su libertad de trabajo en otro empleo, comunicándolo por escrito al empresario con un preaviso de treinta días, perdiéndose en este caso la
    compensación económica u otros derechos vinculados a la plena dedicación» The employer has no such right in the article. -/
def freeAgainFrom (noticeReceived : Date) : Date := (noticeReceived.addDays 30).addDays 1

/-! ## Competition after the end, duty to stay -/

structure NonCompete where
  technician : Bool
  length : Span
  /-- An effective industrial or commercial interest of the employer. -/
  interest : Finding
  /-- An adequate compensation is paid. -/
  adequateCompensation : Finding
  deriving DecidableEq, Repr

def nonCompeteMax (technician : Bool) : Span := if technician then .years 2 else .months 6

/-- Whether the clause is valid for a contract that ended on `ended`; `none` while an assessment is missing.
    [RDLEG:2015:2 art. 21] «El pacto de no competencia para después de extinguido el contrato de trabajo, que no podrá tener una duración superior a
    dos años para los técnicos y de seis meses para los demás trabajadores, solo será válido si concurren los requisitos siguientes: a) Que el
    empresario tenga un efectivo interés industrial o comercial en ello. b) Que se satisfaga al trabajador una compensación económica adecuada.»
    Whether a clause that is too long is void or only cut down the article does not say: `withinTerm` is told apart. -/
def NonCompete.valid (c : NonCompete) : Option Bool :=
  match c.interest, c.adequateCompensation with
  | .denied, _ | _, .denied => some false
  | .established, .established => some true
  | _, _ => none

def NonCompete.withinTerm (c : NonCompete) (ended : Date) : Bool := decide (c.length.lastDay ended ≤ (nonCompeteMax c.technician).lastDay ended)

/-- Without adequate compensation the clause binds nobody, whatever else is shown. -/
theorem no_compensation_no_clause (c : NonCompete) (h : c.adequateCompensation = .denied) : c.valid = some false := by
  unfold NonCompete.valid; rw [h]; cases c.interest <;> rfl

/-- What a clause on staying in the firm needs. -/
structure Permanence where
  /-- Professional specialization at the employer's cost, for given projects or a specific work. -/
  specialization : Finding
  written : Bool
  length : Span
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 21] «Cuando el trabajador haya recibido una especialización profesional con cargo al empresario para poner en marcha proyectos
    determinados o realizar un trabajo específico, podrá pactarse entre ambos la permanencia en dicha empresa durante cierto tiempo. El acuerdo no
    será de duración superior a dos años y se formalizará siempre por escrito. Si el trabajador abandona el trabajo antes del plazo, el empresario
    tendrá derecho a una indemnización de daños y perjuicios.» -/
def Permanence.binds (p : Permanence) (agreed : Date) : Option Bool :=
  if p.written && decide (p.length.lastDay agreed ≤ (Span.years 2).lastDay agreed) then p.specialization.decide true false else some false

/-- Whether damages are due to the employer when the employee leaves on `left`. -/
def Permanence.damages (p : Permanence) (agreed left : Date) : Option Bool :=
  (p.binds agreed).map (· && decide (left < p.length.lastDay agreed))

/-- An ordinary course is no ground to hold the employee, and leaving is free then. -/
theorem no_specialization_no_damages (p : Permanence) (a l : Date) (h : p.specialization = .denied) : p.damages a l = some false := by
  unfold Permanence.damages Permanence.binds; rw [h]; split <;> simp [Finding.decide]

/-! ## Requests to move to another form of employment -/

/-- What the employee asks for. [RDLEG:2015:2 art. 21-bis] «Las personas trabajadoras podrán solicitar a su empresa la transición a puestos de trabajo
    vacantes» -/
inductive Transition where
  /-- [RDLEG:2015:2 art. 21-bis] «la conversión voluntaria de un contrato a tiempo completo en un contrato a tiempo parcial y viceversa, o el
      incremento del tiempo de trabajo de los trabajadores a tiempo parcial» -/
  | workingTime
  /-- [RDLEG:2015:2 art. 21-bis] «la conversión de contratos de duración determinada o temporales, incluidos los contratos formativos, a contratos
      de trabajo con carácter indefinido, incluidos los fijos-discontinuos» -/
  | toIndefinite
  /-- [RDLEG:2015:2 art. 21-bis] «la conversión de contratos de trabajo fijo-discontinuos a contratos indefinidos de carácter ordinario» -/
  | seasonalToOrdinary
  /-- [RDLEG:2015:2 art. 21-bis] «cualquier otro supuesto en el que el cambio de contrato o de puesto de trabajo permita acceder a condiciones de
      mayor previsibilidad, duración o estabilidad en el empleo, siempre que la persona trabajadora cuente con una antigüedad mínima de seis meses
      en la empresa» -/
  | otherImprovement
  deriving DecidableEq, Repr

/-- Whether the request must be answered with reasons and in writing. Only the last case asks for seniority. -/
def Transition.open_ (t : Transition) (vacancy : Bool) (hired requested : Date) : Bool :=
  vacancy && (t ≠ .otherImprovement || decide (hired.addMonths 6 ≤ requested))

/-- Last day for the answer. [RDLEG:2015:2 art. 21-bis] «La empresa deberá tomar en consideración y dar respuesta a cualquiera de las solicitudes
    referidas en el apartado anterior de manera motivada y por escrito, en el plazo establecido máximo de un mes con carácter general o de tres
    meses en el caso de empresas cuyas plantillas no superen las diez personas trabajadoras.» The article gives a right to an answer, not to the
    job, and does not say what follows from silence. -/
def answerBy (requested : Date) (staff : Nat) : Date := civilExpiry requested (.months (if staff ≤ 10 then 3 else 1))

/-- The firm of ten has longer than the firm of eleven. -/
theorem answer_example : answerBy ⟨2027, 1, 31⟩ 11 = ⟨2027, 2, 28⟩ ∧ answerBy ⟨2027, 1, 31⟩ 10 = ⟨2027, 4, 30⟩ := by decide

end SpanishLaw.Labour.Trial
