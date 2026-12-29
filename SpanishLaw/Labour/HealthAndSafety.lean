import SpanishLaw.Core.Time
import SpanishLaw.Core.OpenTexture

/-!
# Health and safety at work

Act on the Prevention of Occupational Risks (Ley 31/1995). Whether a measure is enough, a risk serious or a change of post possible is assessed: inputs.
Fines are in `LabourSanctions`; the surcharge on benefits after an accident is in `Contributions`.

COVERS L:1995:31 2, 14-22, 24-30, 32-bis, 34-38, 42
LEFT OUT L:1995:31 3: public service, armed forces, cooperatives; work in a family household has rules of its own, see `DomesticWork`
LEFT OUT L:1995:31 16, 17, 20: contents of the plan, the assessment and the emergency measures
LEFT OUT L:1995:31 18: channel of information where there are representatives
LEFT OUT L:1995:31 21: exceptions of regulations to the right to stay away while the danger lasts
LEFT OUT RDLEG:2000:5 42: temporary agencies and posted workers; see `LabourSanctions`
LEFT OUT L:1995:31 22: who sees the results of an examination
LEFT OUT L:1995:31 23, 31, 33, 39, 40, 41: documents, outside prevention services, matters of consultation, visits of the inspectors, makers of machines
LEFT OUT L:1995:31 25, 27: work a sensitive or young person may not do; regulations have the lists
LEFT OUT L:1995:31 28: temporary work agencies, who informs whom
LEFT OUT L:1995:31 34: public administrations
LEFT OUT RD:1997:39 11: activities that the employer leaves to others
LEFT OUT L:1995:31 36: powers of the delegates, but for the time limit of their report
LEFT OUT L:1995:31 37: time that delegates may use
LEFT OUT L:1995:31 38: joint committees of several centres
-/

namespace SpanishLaw.Labour.HealthAndSafety

open SpanishLaw.Core

/-! ## Nobody can waive it -/

/-- What an agreement does to the protection.
    [L:1995:31 art. 2] «tendrán en todo caso el carácter de Derecho necesario mínimo indisponible, pudiendo ser mejoradas y desarrolladas en los convenios colectivos» -/
inductive Agreement where
  | improves | lowersOrWaives
  /-- the worker bears part of the cost of a measure, of training or of equipment -/
  | workerPays
  /-- main firm and contractor avoid by fraud the liability of art. 42.3 of the act on sanctions -/
  | evadesJointLiability
  deriving DecidableEq, Repr

/-- [L:1995:31 art. 14] «El coste de las medidas relativas a la seguridad y la salud en el trabajo no deberá recaer en modo alguno sobre los trabajadores.»
    [L:1995:31 art. 19] «su coste no recaerá en ningún caso sobre los trabajadores»
    [RDLEG:2000:5 art. 42] «Los pactos que tengan por objeto la elusión, en fraude de ley, de las responsabilidades establecidas en este apartado son nulos y no producirán
    efecto alguno.» -/
def Agreement.holds : Agreement → Bool
  | .improves => true
  | _ => false

theorem consent_of_the_worker_is_no_defence (a : Agreement) (h : a ≠ .improves) : a.holds = false := by cases a <;> simp_all [Agreement.holds]

/-- The duties of worker or prevention service never free the employer.
    [L:1995:31 art. 14] «complementarán las acciones del empresario, sin que por ello le eximan del cumplimiento de su deber en esta materia, sin perjuicio de las acciones que pueda
    ejercitar, en su caso, contra cualquier otra persona»
    [L:1995:31 art. 15] «La efectividad de las medidas preventivas deberá prever las distracciones o imprudencias no temerarias que pudiera cometer el trabajador.» -/
def employerAnswers (measuresEffective workerReckless : Bool) (_serviceContracted _workerCareless : Bool) : Option Bool :=
  if measuresEffective then some false else if workerReckless then none else some true

/-- Mere carelessness and a contracted service change nothing. For recklessness (*imprudencia temeraria*) the act has no words: `none`. -/
theorem carelessness_is_foreseen (m r s s' w w' : Bool) : employerAnswers m r s w = employerAnswers m r s' w' := rfl

/-! ## Training, information, examinations -/

/-- When training is due.
    [L:1995:31 art. 19] «tanto en el momento de su contratación, cualquiera que sea la modalidad o duración de ésta, como cuando se produzcan cambios en las funciones que
    desempeñe o se introduzcan nuevas tecnologías o cambios en los equipos de trabajo» «dentro de la jornada de trabajo o, en su defecto, en otras horas pero con el descuento en
    aquélla del tiempo invertido en la misma» -/
def trainingDue (justHired newFunctions newTechnologyOrEquipment : Bool) : Bool := justHired || newFunctions || newTechnologyOrEquipment

/-- Temporary workers have the same protection.
    [L:1995:31 art. 28] «deberán disfrutar del mismo nivel de protección en materia de seguridad y salud que los restantes trabajadores de la empresa en la que prestan sus
    servicios» With an agency the user firm answers for the conditions of work, the agency for training and health checks:
    [L:1995:31 art. 28] «la empresa usuaria será responsable de las condiciones de ejecución del trabajo» «La empresa de trabajo temporal será responsable del cumplimiento de las
    obligaciones en materia de formación y vigilancia de la salud» -/
inductive AgencyDuty where
  | conditionsOfWork | informationOnRisks | training | healthChecks
  deriving DecidableEq, Repr
inductive AgencyParty where
  | userFirm | agency
  deriving DecidableEq, Repr
def AgencyDuty.owner : AgencyDuty → AgencyParty
  | .conditionsOfWork | .informationOnRisks => .userFirm
  | .training | .healthChecks => .agency

/-- Whether a medical examination can be imposed.
    [L:1995:31 art. 22] «Esta vigilancia sólo podrá llevarse a cabo cuando el trabajador preste su consentimiento. De este carácter voluntario sólo se exceptuarán, previo informe de
    los representantes de los trabajadores, los supuestos en los que la realización de los reconocimientos sea imprescindible para evaluar los efectos de las condiciones de trabajo
    sobre la salud de los trabajadores o para verificar si el estado de salud del trabajador puede constituir un peligro para el mismo, para los demás trabajadores o para otras
    personas relacionadas con la empresa o cuando así esté establecido en una disposición legal» -/
structure Examination where
  consent : Bool
  representativesReported : Bool
  indispensableForEffectsOfWork : Bool
  indispensableToCheckDanger : Bool
  legalProvision : Bool
  deriving DecidableEq, Repr

def Examination.allowed (e : Examination) : Bool :=
  e.consent || (e.representativesReported && (e.indispensableForEffectsOfWork || e.indispensableToCheckDanger || e.legalProvision))

theorem no_examination_against_the_will_without_report (e : Examination) (h : e.consent = false) (k : e.representativesReported = false) : e.allowed = false := by
  simp [Examination.allowed, h, k]

/-! ## Serious and imminent danger -/

/-- Who stops the work.
    [L:1995:31 art. 21] «Cuando los trabajadores estén o puedan estar expuestos a un riesgo grave e inminente con ocasión de su trabajo» «el trabajador tendrá derecho a interrumpir su
    actividad y abandonar el lugar de trabajo, en caso necesario, cuando considere que dicha actividad entraña un
    riesgo grave e inminente para su vida o su salud» «los representantes legales de éstos podrán acordar, por mayoría de sus miembros, la paralización» «podrá ser adoptado por
    decisión mayoritaria de los Delegados de Prevención cuando no resulte posible reunir con la urgencia requerida al órgano de representación del personal» «no podrán sufrir
    perjuicio alguno derivado de la adopción de las medidas a que se refieren los apartados anteriores, a menos que hubieran obrado de mala fe o cometido negligencia grave» -/
inductive Stopper where
  | worker (believesInDanger : Bool)
  /-- `danger`: workers are or may be exposed to a serious and imminent risk -/
  | representatives (danger majority employerTookNoMeasures : Bool)
  | preventionDelegates (danger majority employerTookNoMeasures bodyCannotMeetInTime : Bool)
  deriving DecidableEq, Repr

def Stopper.mayStop : Stopper → Bool
  | .worker b => b
  | .representatives d m e => d && m && e
  | .preventionDelegates d m e u => d && m && e && u

/-- Whether the employer may make them suffer for it: only for bad faith or gross negligence, not for a mistake. -/
def harmAllowed (badFaith grossNegligence : Bool) : Bool := badFaith || grossNegligence

/-- The authority confirms or annuls within one day.
    [L:1995:31 art. 21] «Tal acuerdo será comunicado de inmediato a la empresa y a la autoridad laboral, la cual, en el plazo de veinticuatro horas, anulará o ratificará la
    paralización acordada.» -/
def authorityDecidesWithinHours : Nat := 24

/-! ## Pregnancy and nursing -/

/-- What an employer must do for a worker who is pregnant, has just given birth or nurses her child.
    [L:1995:31 art. 26] «el empresario adoptará las medidas necesarias para evitar la exposición a dicho riesgo, a través de una adaptación de las condiciones o del tiempo de trabajo
    de la trabajadora afectada» «ésta deberá desempeñar un puesto de trabajo o función diferente y compatible con su estado» «conservará el derecho al conjunto de retribuciones de su
    puesto de origen» «Si dicho cambio de puesto no resultara técnica u objetivamente posible, o no pueda razonablemente exigirse por motivos justificados, podrá declararse el paso
    de la trabajadora afectada a la situación de suspensión del contrato por riesgo durante el embarazo» -/
inductive Protection where
  | nothing | adapt | otherPost | suspension
  deriving DecidableEq, Repr

structure MaternityRisk where
  risk : Bool
  adaptationEnough : Bool
  /-- the medical service of the Institute or the mutual insurer certifies it, with the report of her doctor -/
  certified : Bool
  otherPostPossible : Bool
  deriving DecidableEq, Repr

/-- `none`: no adaptation helps, but the certificate is missing. The act then gives no further step. -/
def MaternityRisk.step (m : MaternityRisk) : Option Protection :=
  if !m.risk then some .nothing
  else if m.adaptationEnough then some .adapt
  else if !m.certified then none
  else some (if m.otherPostPossible then .otherPost else .suspension)

/-- Suspension comes last: only after adaptation and change of post have failed. -/
theorem suspension_is_last (m : MaternityRisk) (h : m.step = some .suspension) : m.adaptationEnough = false ∧ m.otherPostPossible = false ∧ m.certified = true := by
  revert h; cases m with | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Grounds of suspension by the letters of the Workers' Statute as it stands. -/
inductive SuspensionLetter where
  | d | e
  deriving DecidableEq, Repr

inductive SuspensionGround where
  | birthOrAdoption | riskInPregnancyOrNursing
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 45] «d) Nacimiento, adopción, guarda con fines de adopción o acogimiento» «e) Riesgo durante el embarazo y riesgo durante la lactancia natural de un menor de
    nueve meses.» -/
def SuspensionLetter.ground : SuspensionLetter → SuspensionGround
  | .d => .birthOrAdoption
  | .e => .riskInPregnancyOrNursing

/-- FINDING: the act on prevention sends, in paragraphs 3 and 4, to letter d) of the Workers' Statute for suspension by risk. In the text of 2015 that letter is birth and adoption;
    risk is letter e).
    [L:1995:31 art. 26] «contemplada en el artículo 45.1.d) del Estatuto de los Trabajadores» -/
theorem reference_to_the_wrong_letter : SuspensionLetter.d.ground ≠ .riskInPregnancyOrNursing := by decide

/-- Paid absence for examinations before the birth.
    [L:1995:31 art. 26] «Las trabajadoras embarazadas tendrán derecho a ausentarse del trabajo, con derecho a remuneración, para la realización de exámenes prenatales y técnicas de
    preparación al parto, previo aviso al empresario y justificación de la necesidad de su realización dentro de la jornada de trabajo.» -/
def prenatalAbsencePaid (notified neededInWorkingHours : Bool) : Bool := notified && neededInWorkingHours

/-- Before a person under eighteen begins, his post must be assessed.
    [L:1995:31 art. 27] «Antes de la incorporación al trabajo de jóvenes menores de dieciocho años, y previamente a cualquier modificación importante de sus condiciones de trabajo, el
    empresario deberá efectuar una evaluación de los puestos de trabajo a desempeñar por los mismos» «el empresario informará a dichos jóvenes y a sus padres o tutores» -/
def youthAssessmentDue (age : Nat) (startsOrChanges : Bool) : Bool := decide (age < 18) && startsOrChanges

/-! ## Several firms in one place -/

/-- Duties when workers of another firm are at the centre or work for it.
    [L:1995:31 art. 24] «Cuando en un mismo centro de trabajo desarrollen actividades trabajadores de dos o más empresas, éstas deberán cooperar» «El empresario titular del centro de
    trabajo adoptará las medidas necesarias para que aquellos otros empresarios que desarrollen actividades en su centro de trabajo reciban la información y las instrucciones
    adecuadas» «Las empresas que contraten o subcontraten con otras la realización de obras o servicios correspondientes a la propia actividad de aquéllas y que se desarrollen en sus
    propios centros de trabajo deberán vigilar el cumplimiento» «serán de aplicación respecto de los trabajadores autónomos que desarrollen actividades en dichos centros de trabajo» -/
structure Site where
  severalFirms : Bool
  holdsTheCentre : Bool            -- this firm is the holder of the centre
  contractedOut : Bool             -- this firm contracted the work out
  ownActivity : Bool               -- the work belongs to its own activity
  inItsOwnCentre : Bool
  deriving DecidableEq, Repr

def Site.mustCooperate (s : Site) : Bool := s.severalFirms
def Site.mustInstruct (s : Site) : Bool := s.severalFirms && s.holdsTheCentre
def Site.mustSupervise (s : Site) : Bool := s.contractedOut && s.ownActivity && s.inItsOwnCentre

/-- The main firm answers with its contractor for breaches in its own centre.
    [RDLEG:2000:5 art. 42] «La empresa principal responderá solidariamente con los contratistas y subcontratistas a que se refiere el apartado 3 del artículo 24 de la Ley de
    Prevención de Riesgos Laborales del cumplimiento, durante el período de la contrata, de las obligaciones impuestas por dicha Ley en relación con los trabajadores que aquéllos
    ocupen en los centros de trabajo de la empresa principal, siempre que la infracción se haya producido en el centro de trabajo de dicho empresario principal.» -/
def Site.jointlyLiable (s : Site) (breachInItsCentre duringContract : Bool) : Bool := s.mustSupervise && breachInItsCentre && duringContract

theorem foreign_activity_no_joint_liability (s : Site) (h : s.ownActivity = false) (a b : Bool) : s.jointlyLiable a b = false := by
  simp [Site.jointlyLiable, Site.mustSupervise, h]

/-- When somebody of the prevention organization must be present. `risksAggravated`: by operations side by side or in turn, so that the methods of work need control.
    [L:1995:31 art. 32-bis] «Cuando los riesgos puedan verse agravados o modificados en el desarrollo del proceso o la actividad, por la concurrencia de operaciones diversas» «Cuando
    se realicen actividades o procesos que reglamentariamente sean considerados como peligrosos o con riesgos especiales.» «sea requerida por la Inspección de Trabajo y Seguridad
    Social» «No obstante lo señalado en los apartados anteriores, el empresario podrá asignar la presencia de forma expresa a uno o varios trabajadores de la empresa que, sin formar
    parte del servicio de prevención propio ni ser trabajadores designados, reúnan los conocimientos» -/
def presenceNeeded (risksAggravated dangerousByRegulation inspectorAsks : Bool) : Bool := risksAggravated || dangerousByRegulation || inspectorAsks

/-! ## Organization and representatives, by number of workers -/

/-- Whether the employer may do the prevention work himself.
    [L:1995:31 art. 30] «En las empresas de hasta diez trabajadores, el empresario podrá asumir personalmente las funciones señaladas en el apartado 1, siempre que desarrolle de forma
    habitual su actividad en el centro de trabajo y tenga la capacidad necesaria» «ocupe hasta 25 trabajadores, siempre y cuando la empresa disponga de un único centro de trabajo»
    The regulation adds two limits: [RD:1997:39 art. 11] «con excepción de las actividades relativas a la vigilancia de la salud de los trabajadores» «Que las actividades
    desarrolladas en la empresa no estén incluidas en el anexo I.» `annexOne`: the firm has an activity of that annex, whose list is not in the texts used here. -/
def employerMayDoItHimself (workers centres : Nat) (worksThere capable annexOne : Bool) : Bool :=
  worksThere && capable && !annexOne && (decide (workers ≤ 10) || (decide (workers ≤ 25) && decide (centres = 1)))

/-- Workers counted for the scale: contracts of more than a year as permanent; the others one for each 200 days or part of them.
    [L:1995:31 art. 35] «Los trabajadores vinculados por contratos de duración determinada superior a un año se computarán como trabajadores fijos de plantilla.» «Cada doscientos días
    trabajados o fracción se computarán como un trabajador más.» -/
def counted (permanentOrOverAYear daysOfShortContracts : Nat) : Nat := permanentOrOverAYear + (daysOfShortContracts + 199) / 200

/-- FINDING: a short contract can weigh more than a permanent one, though the count by days is meant to weigh it by its time. A worker taken on for one year who works 220 days counts as two, his permanent colleague as one. -/
theorem one_short_contract_counts_twice : counted 0 220 = 2 ∧ counted 1 0 = 1 := by decide

/-- Prevention delegates. `none` below six workers, where the act takes part directly, and wherever there is no elected delegate of personnel.
    [L:1995:31 art. 35] «De 50 a 100 trabajadores: 2 Delegados de Prevención. De 101 a 500 trabajadores: 3 Delegados de Prevención. De 501 a 1.000 trabajadores: 4 Delegados de
    Prevención. De 1.001 a 2.000 trabajadores: 5 Delegados de Prevención. De 2.001 a 3.000 trabajadores: 6 Delegados de Prevención. De 3.001 a 4.000 trabajadores: 7 Delegados de
    Prevención. De 4.001 en adelante: 8 Delegados de Prevención. En las empresas de hasta treinta trabajadores el Delegado de Prevención será el Delegado de Personal. En las empresas
    de treinta y uno a cuarenta y nueve trabajadores habrá un Delegado de Prevención que será elegido por y entre los Delegados de Personal.» «No obstante lo dispuesto en el presente
    artículo, en los convenios colectivos podrán establecerse otros sistemas de designación de los Delegados de Prevención»
    [L:1995:31 art. 34] «En las empresas o centros de trabajo que cuenten con seis o más trabajadores, la participación de éstos se canalizará a través de sus representantes» -/
def delegateScale (workers : Nat) : Nat :=
  if workers < 50 then 1 else if workers ≤ 100 then 2 else if workers ≤ 500 then 3 else if workers ≤ 1000 then 4 else if workers ≤ 2000 then 5
  else if workers ≤ 3000 then 6 else if workers ≤ 4000 then 7 else 8

def preventionDelegates (workers : Nat) (personnelDelegateElected : Bool) : Option Nat :=
  if workers < 6 ∨ (workers < 50 ∧ personnelDelegateElected = false) then none else some (delegateScale workers)

theorem delegates_mono {a b : Nat} (h : a ≤ b) : delegateScale a ≤ delegateScale b := by
  unfold delegateScale; repeat' split
  all_goals omega

/-- Committee on safety and health, half workers and half employer.
    [L:1995:31 art. 38] «Se constituirá un Comité de Seguridad y Salud en todas las empresas o centros de trabajo que cuenten con 50 o más trabajadores.» «en número igual al de los
    Delegados de Prevención» «se reunirá trimestralmente y siempre que lo solicite alguna de las representaciones en el mismo» -/
def committeeNeeded (workers : Nat) : Bool := decide (50 ≤ workers)
def committeeSeats (workers : Nat) (elected : Bool) : Option Nat := if committeeNeeded workers then (preventionDelegates workers elected).map (2 * ·) else none

/-- A committee is always even, so a vote can be tied, and the act names no casting vote. -/
theorem committee_can_be_tied (w n : Nat) (e : Bool) (h : committeeSeats w e = some n) : n % 2 = 0 := by
  unfold committeeSeats at h
  split at h
  · cases k : preventionDelegates w e with
    | none => rw [k] at h; cases h
    | some v => rw [k] at h; simp at h; omega
  · cases h

/-- Report of the delegates on a planned decision.
    [L:1995:31 art. 36] «deberán elaborarse en un plazo de quince días, o en el tiempo imprescindible cuando se trate de adoptar medidas dirigidas a prevenir riesgos inminentes.
    Transcurrido el plazo sin haberse emitido el informe, el empresario podrá poner en práctica su decisión.» Reading adopted: calendar days, as
    between private parties. -/
def mayGoAhead (asked today : Date) (reportGiven imminentRiskTimePassed : Bool) : Bool := reportGiven || imminentRiskTimePassed || decide (asked.addDays 15 < today)

/-- Guarantees of the workers' representatives cover the delegates too.
    [L:1995:31 art. 37] «Lo previsto en el artículo 68 del Estatuto de los Trabajadores en materia de garantías será de aplicación a los Delegados de Prevención en su condición de
    representantes de los trabajadores.»
    [L:1995:31 art. 30] «Los trabajadores designados no podrán sufrir ningún perjuicio derivado de sus actividades de protección y prevención de los riesgos profesionales en la
    empresa.» -/
inductive PreventionPerson where
  | delegate | designatedWorker | ownPreventionService | outsideService
  deriving DecidableEq, Repr
def PreventionPerson.guaranteed : PreventionPerson → Bool
  | .outsideService => false
  | _ => true

/-! ## Breach by the worker, and what a breach by the employer entails -/

/-- [L:1995:31 art. 29] «tendrá la consideración de incumplimiento laboral a los efectos previstos en el artículo 58.1 del Estatuto de los Trabajadores» -/
def workerMayBeDisciplined (brokeHisDuties trainedAndInstructed : Bool) : Bool := brokeHisDuties && trainedAndInstructed

/-- [L:1995:31 art. 42] «dará lugar a responsabilidades administrativas, así como, en su caso, a responsabilidades penales y a las civiles por los daños y perjuicios que puedan
    derivarse de dicho incumplimiento» «serán compatibles con las indemnizaciones por los daños y perjuicios causados y de recargo de prestaciones económicas» -/
inductive Consequence where
  | fine | criminal | damages | surchargeOnBenefits
  deriving DecidableEq, Repr
def Consequence.excludedByFine : Consequence → Bool := fun _ => false

/-! ## Worked cases -/

example : preventionDelegates 30 true = some 1 ∧ preventionDelegates 49 true = some 1 ∧ preventionDelegates 50 true = some 2 ∧ preventionDelegates 101 true = some 3 := by decide
example : committeeSeats 120 true = some 6 ∧ committeeSeats 49 true = none := by decide
example : employerMayDoItHimself 11 2 true true false = false ∧ employerMayDoItHimself 25 1 true true false = true ∧ employerMayDoItHimself 26 1 true true false = false ∧
    employerMayDoItHimself 5 1 true true true = false := by decide
example : (MaternityRisk.mk true false true false).step = some .suspension := by decide
example : mayGoAhead ⟨2026, 3, 2⟩ ⟨2026, 3, 17⟩ false false = false ∧ mayGoAhead ⟨2026, 3, 2⟩ ⟨2026, 3, 18⟩ false false = true := by decide

end SpanishLaw.Labour.HealthAndSafety
