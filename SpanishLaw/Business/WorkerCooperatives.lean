import SpanishLaw.Business.CooperativeFinance

/-!
# Worker cooperatives: hired workers, trial, pay, hours, leave, discipline, suspension, compulsory exit

Cooperatives of associated work under the state act (`Cooperatives.stateActGoverns`); a cooperative that works mainly in one autonomous community has the act of that community. The members of a cooperative for the common working of land who work in it follow the same rules (`Business/CooperativeClasses`).
Arts. 80 and 84 have the wording of the act 1/2026, in force since 10 April 2026.

COVERS L:1999:27 80-87
LEFT OUT L:1999:27 80: benefits in social security and before the administration (art. 80.9)
LEFT OUT L:1999:27 83-bis: making of the cooperative equality plan, beyond its approval, register and duration
-/

namespace SpanishLaw.Business.WorkerCooperatives

open SpanishLaw.Core

/-! ## Members who work -/

/-- Nature of the tie. [L:1999:27 art. 80] «La relación de las personas socias trabajadoras con la cooperativa es societaria.» «La pérdida de la condición de persona socia trabajadora provocará el cese definitivo de la prestación de trabajo en la cooperativa.» -/
inductive Tie where
  | member
  | hired
  deriving DecidableEq, Repr

/-- Whether the statute of workers governs the tie: not that of a member; he has the rules of this chapter, those on health and safety, and what the statutes, internal rules and assembly say. -/
def employmentContract (t : Tie) : Bool := decide (t = .hired)

/-- [L:1999:27 art. 80] «Podrán ser personas socias trabajadoras quienes legalmente tengan capacidad para contratar la prestación de su trabajo. Las personas extranjeras podrán ser personas socias trabajadoras de acuerdo con lo previsto en la legislación específica sobre la prestación de su trabajo en España.» -/
def mayBeWorkingMember (capacityToContractWork foreigner allowedToWorkInSpain : Bool) : Bool := capacityToContractWork && (!foreigner || allowedToWorkInSpain)

/-- [L:1999:27 art. 80] «Las personas socias trabajadoras menores de dieciocho años no podrán realizar trabajos nocturnos ni los que el Gobierno declare, para las personas asalariadas menores de dieciocho años, insalubres, penosos, nocivos o peligrosos tanto para su salud como para su formación profesional o humana.» -/
def workAllowed (age : Nat) (night declaredHarmfulForMinors : Bool) : Bool := decide (18 ≤ age) || (!night && !declaredHarmfulForMinors)

/-- Pay of a member: advances on the surplus, no wages, at least once a month. [L:1999:27 art. 80] «Las personas socias trabajadoras tienen derecho a percibir periódicamente, en plazo no superior a un mes, percepciones a cuenta de los excedentes de la cooperativa denominados anticipos societarios, según su participación en la actividad cooperativizada. Los anticipos societarios no tienen la consideración de salario.» The article sets no lowest sum. -/
def nextAdvanceBy (last : Date) : Date := civilExpiry last (.months 1)
def advanceIsWage : Bool := false

/-! ## Hours of hired workers -/

/-- Why a hired worker is there. [L:1999:27 art. 80] «No se computarán en este porcentaje: a) Las personas trabajadoras integradas en la cooperativa por subrogación legal, así como aquellas que se incorporen en actividades sometidas a esta subrogación. b) Las personas trabajadoras que se negaren explícitamente a ser personas socias trabajadoras.
    c) Las personas trabajadoras que sustituyan a personas socias trabajadoras o asalariadas en situación de excedencia o incapacidad temporal, suspensión por nacimiento y cuidado de hijos e hijas, adopción o acogimiento. d) Las personas trabajadoras que presten sus trabajos en centros de trabajo de carácter subordinado o accesorio.»
    «e) Las personas trabajadoras contratadas para ser puestas a disposición de empresas usuarias cuando la cooperativa actúa como empresa de trabajo temporal. f) Las personas trabajadoras con contratos de trabajo formativos. g) Las personas trabajadoras contratadas en virtud de cualquier disposición de fomento del empleo de personas con discapacidad.» -/
inductive HiredAs where
  | ordinary
  | takenOverByLaw
  /-- Refused in so many words to become a member. -/
  | refusedMembership
  /-- Stands in for a member or worker on leave, ill, or away for a birth, adoption or foster care. [L:1999:27 art. 84] «Estas personas trabajadoras asalariadas no serán computables a efectos del porcentaje a que se refiere el artículo 80.7.» also for risk in pregnancy, prison before judgment and public office. -/
  | substitute
  /-- Among them always services given directly to the administration on public premises. [L:1999:27 art. 80] «Se entenderán, en todo caso, como trabajo prestado en centro de trabajo subordinado o accesorio, los servicios prestados directamente a la Administración pública y entidades que coadyuven al interés general, cuando son realizados en locales de titularidad pública.» -/
  | accessoryWorkplace
  | lentByTemporaryWorkAgency
  | trainingContract
  | disabilityEmployment
  deriving DecidableEq, Repr

def HiredAs.counts (h : HiredAs) : Bool := decide (h = .ordinary)

/-- Hours in the year that count against the limit. -/
def countedHours (hired : List (HiredAs × Nat)) : Nat := ((hired.filter fun p => p.1.counts).map Prod.snd).sum

/-- [L:1999:27 art. 80] «El número de horas al año realizadas por personas trabajadoras con contrato de trabajo por cuenta ajena no podrá ser superior al treinta por ciento del total de horas/año realizadas por las personas socias trabajadoras.» The base is the hours of the members, not all hours. -/
def withinHiredLimit (membersHours : Nat) (hired : List (HiredAs × Nat)) : Bool := decide (10 * countedHours hired ≤ 3 * membersHours)

/-- Of all hours that count the hired may do three thirteenths, a little over 23 per cent, and never more. -/
theorem share_of_all_hours (m : Nat) (l : List (HiredAs × Nat)) : withinHiredLimit m l = true ↔ 13 * countedHours l ≤ 3 * (m + countedHours l) := by
  simp only [withinHiredLimit, decide_eq_true_eq]; omega

/-- Without a single working member no ordinary hour of a hired worker is allowed. -/
theorem no_members_no_hired (l : List (HiredAs × Nat)) (h : withinHiredLimit 0 l = true) : countedHours l = 0 := by
  simp only [withinHiredLimit, decide_eq_true_eq] at h; omega

theorem hired_example :
    withinHiredLimit 17000 [(.ordinary, 5100), (.substitute, 1700), (.trainingContract, 1700)] = true ∧
    withinHiredLimit 17000 [(.ordinary, 5101)] = false := by decide

/-- A taking over by law that breaks the limit has no consequence. [L:1999:27 art. 86] «En el supuesto de que se superara el límite legal sobre el número de horas/año, establecido en el artículo 80.7 de esta Ley, el exceso no producirá efecto alguno.» -/
def excessHasEffect (causedByTakeover : Bool) : Bool := !causedByTakeover

/-- A hired worker who asks to become a member. -/
structure Application where
  permanentContract : Bool
  startedWork : Date
  /-- The limit of hours is broken. -/
  limitExceeded : Bool
  /-- From when he could use the right. -/
  couldApplyFrom : Date
  applied : Date

/-- What the worker gets. -/
inductive Admission where
  /-- He must be admitted without trial if he meets the other requirements of the statutes. -/
  | rightWithoutTrial
  /-- He may ask, and the statutes may set a new trial of up to a year. -/
  | mayAskWithTrial
  | noRight
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 80] «En las cooperativas reguladas en este artículo que rebasen el límite de trabajo asalariado establecido en el apartado 7, la persona trabajadora con contrato de trabajo por tiempo indefinido y con más de dos años de antigüedad podrá solicitar la admisión como persona socia trabajadora si lo solicita en los seis meses siguientes desde que pudo ejercitar tal derecho.»
    Until 9 April 2026 he had to be admitted: [L:1999:27@2026-04-09 art. 80] «deberá ser admitido como socio trabajador si lo solicita en los seis meses siguientes desde que pudo ejercitar tal derecho, sin necesidad de superar el período de prueba cooperativa y reúne los demás requisitos estatutarios» Reading adopted: the day of the application decides on the wording; the act 1/2026 has no transitional rule on it. -/
def Application.answer (a : Application) : Admission :=
  if a.permanentContract && a.limitExceeded && decide (civilExpiry a.startedWork (.years 2) < a.applied) && decide (a.applied ≤ civilExpiry a.couldApplyFrom (.months 6)) then
    if a.applied < ⟨2026, 4, 10⟩ then .rightWithoutTrial else .mayAskWithTrial
  else .noRight

theorem right_became_request :
    (Application.mk true ⟨2022, 1, 1⟩ true ⟨2026, 1, 1⟩ ⟨2026, 4, 9⟩).answer = .rightWithoutTrial ∧ (Application.mk true ⟨2022, 1, 1⟩ true ⟨2026, 1, 1⟩ ⟨2026, 4, 10⟩).answer = .mayAskWithTrial ∧
    (Application.mk true ⟨2022, 1, 1⟩ true ⟨2026, 1, 1⟩ ⟨2026, 7, 2⟩).answer = .noRight := by decide

/-! ## Trial -/

/-- Who enters. -/
inductive Entrant where
  | ordinaryPost
  /-- A post with special professional demands, named by the council (or by the assembly, if the statutes say so). -/
  | specialPost
  /-- A hired worker who becomes a member under art. 80.8. -/
  | formerHired
  /-- Taken over by law with the business. -/
  | takenOver (yearsInFormerBusiness : Nat)
  deriving DecidableEq, Repr

/-- Longest trial in months; it needs a rule in the statutes. [L:1999:27 art. 81] «si los Estatutos lo prevén, la admisión, por el Consejo Rector, de un nuevo socio lo será en situación de prueba, pudiendo ser reducido o suprimido el período de prueba por mutuo acuerdo» «El período de prueba no excederá de seis meses y será fijado por el Consejo Rector. No obstante, para ocupar los puestos de trabajo que fije el Consejo Rector, salvo atribución estatutaria de esta facultad a la Asamblea General, cuyo desempeño exija especiales condiciones profesionales, el período de prueba podrá ser de hasta dieciocho meses.»
    [L:1999:27 art. 80] «los estatutos podrán determinar un nuevo periodo de prueba a superar, que, en ningún caso será superior a un año, acreditando su adaptación al modelo y cultura cooperativa, así como a los demás requisitos estatutarios»
    [L:1999:27 art. 86] «los trabajadores afectados por esta subrogación podrán incorporarse como socios trabajadores en las condiciones establecidas en el artículo 80.8 de esta Ley, y si llevaran, al menos, dos años en la empresa anterior, no se les podrá exigir el período de prueba» -/
def trialMonths (e : Entrant) (inStatutes : Bool) : Nat :=
  if !inStatutes then 0 else match e with
    | .ordinaryPost => 6
    | .specialPost => 18
    | .formerHired => 12
    | .takenOver y => if 2 ≤ y then 0 else 12

def trialAllowed (e : Entrant) (inStatutes : Bool) (months : Nat) : Bool := decide (months ≤ trialMonths e inStatutes)

/-- FINDING: since April 2026 a worker who has been in the cooperative for more than two years can be tried for twice as long as a stranger for the same ordinary post: a year under art. 80.8, six months under art. 81. And one who came with a business taken over and has two years there cannot be tried at all. -/
theorem old_hand_tried_longer_than_stranger : trialMonths .ordinaryPost true < trialMonths .formerHired true ∧ trialMonths (.takenOver 2) true = 0 := by decide

/-- [L:1999:27 art. 81] «El número de los referidos puestos de trabajo no podrá exceder del veinte por ciento del total de socios trabajadores de la cooperativa.» -/
def specialPostsAllowed (posts workingMembers : Nat) : Bool := decide (5 * posts ≤ workingMembers)

/-- What a member on trial can and cannot do. [L:1999:27 art. 81] «a) Podrán resolver la relación por libre decisión unilateral, facultad que también se reconoce al Consejo Rector. b) No podrán ser elegidos para los cargos de los órganos de la sociedad. c) No podrán votar, en la Asamblea General, punto alguno que les afecte personal y directamente. d) No estarán obligados ni facultados para hacer aportaciones al capital social ni para desembolsar la cuota de ingreso.
    e) No les alcanzará la imputación de pérdidas que se produzcan en la cooperativa durante el período de prueba, ni tendrán derecho al retorno cooperativo.» For the rest «tendrán los mismos derechos y obligaciones que los socios trabajadores». -/
inductive Capacity where
  | endAtWill
  | holdOffice
  | voteOnOwnMatter
  | voteOnOtherMatters
  | contributeCapital
  | shareInLosses
  | shareInSurplus
  | monthlyAdvances
  deriving DecidableEq, Repr

def onTrial : Capacity → Bool
  | .endAtWill | .voteOnOtherMatters | .monthlyAdvances => true
  | .holdOffice | .voteOnOwnMatter | .contributeCapital | .shareInLosses | .shareInSurplus => false

/-- On trial a member neither risks nor wins with the result of the year, and pays nothing in. -/
theorem no_stake_on_trial : onTrial .contributeCapital = false ∧ onTrial .shareInLosses = false ∧ onTrial .shareInSurplus = false := ⟨rfl, rfl, rfl⟩

/-! ## Hours, holidays, leave -/

/-- Rules on working time, set by the statutes, the internal rules or else the assembly. -/
structure WorkingTime where
  hoursBetweenDays : Nat
  weeklyHoursOfMinors : Nat
  /-- Christmas, New Year, 1 May and 12 October are free. -/
  fourHolidaysKept : Bool
  /-- The nature of the business does not allow it. -/
  businessCannotStop : Bool
  holidaysPaid : Bool
  yearlyLeavePaid : Bool
  /-- Yearly leave of those under eighteen and over sixty, in days. -/
  leaveOfYoungAndOldIsMonth : Bool

/-- [L:1999:27 art. 83] «a) Entre el final de una jornada y el comienzo de la siguiente, mediarán como mínimo doce horas. b) Los menores de dieciocho años no podrán realizar más de cuarenta horas de trabajo efectivo a la semana. c) Se respetarán, al menos, como fiestas, la de la Natividad del Señor, Año Nuevo, 1 de mayo y 12 de octubre, salvo en los supuestos excepcionales que lo impida la naturaleza de la actividad empresarial que desarrolle la cooperativa.
    d) Las vacaciones anuales y, al menos, las fiestas expresadas en el apartado c) de este número serán retribuidas a efectos de anticipo societario. e) Las vacaciones anuales de los menores de dieciocho años y de los mayores de sesenta años tendrán una duración mínima de un mes.» -/
def WorkingTime.lawful (w : WorkingTime) : Bool :=
  decide (12 ≤ w.hoursBetweenDays) && decide (w.weeklyHoursOfMinors ≤ 40) && (w.fourHolidaysKept || w.businessCannotStop) && w.holidaysPaid && w.yearlyLeavePaid && w.leaveOfYoungAndOldIsMonth

/-- What the act leaves open for adult members: it gives no greatest week and no least yearly leave between eighteen and sixty. Any number of hours passes, as long as twelve hours lie between two days. -/
def adultWeeklyLimit : Option Nat := none
def leastLeaveInMonths (age : Nat) : Option Nat := if age < 18 ∨ 60 < age then some 1 else none

theorem forty_year_old_has_no_legal_minimum : leastLeaveInMonths 40 = none ∧ leastLeaveInMonths 61 = some 1 ∧ leastLeaveInMonths 60 = none := by decide

/-- Occasions for leave. -/
inductive Occasion where
  | marriage
  /-- Birth of a child, or grave illness or death of a relative up to the second degree. -/
  | birthIllnessDeath (needsTravel : Bool)
  | removal
  /-- Public duty, or representation in the cooperative movement: as long as needed. -/
  | dutyOrRepresentation
  deriving DecidableEq, Repr

/-- Least days, `none`: the time needed. [L:1999:27 art. 83] «a) Quince días naturales en caso de matrimonio. b) Dos días en los casos de nacimiento de hijo o enfermedad grave o fallecimiento de parientes hasta el segundo grado de consanguinidad o afinidad. Cuando, con tal motivo, el socio trabajador necesite hacer un desplazamiento, al efecto, el plazo será de cuatro días. c) Un día por traslado del domicilio habitual. d) Por el tiempo indispensable para el cumplimiento de un deber inexcusable de carácter público y personal. e) Para realizar funciones de representación en el movimiento cooperativo.»
    Statutes, internal rules or assembly «podrán ampliar los supuestos de permiso y el tiempo de duración de los mismos y, en todo caso, deberán fijar si los permisos, a efectos de la percepción de los anticipos societarios, tienen o no el carácter de retribuidos». -/
def Occasion.leaveDays : Occasion → Option Nat
  | .marriage => some 15
  | .birthIllnessDeath travel => some (if travel then 4 else 2)
  | .removal => some 1
  | .dutyOrRepresentation => none

/-- Whether a clause on leave is allowed: it can only give more; and it must say whether the leave is paid, which the act does not promise. -/
def leaveClauseAllowed (o : Occasion) (days : Nat) (saysWhetherPaid : Bool) : Bool := saysWhetherPaid && match o.leaveDays with | none => true | some n => decide (n ≤ days)

/-- An equality plan for the members alone. [L:1999:27 art. 83-bis] «El plan de igualdad cooperativo elaborado conforme a lo previsto en este artículo deberá ser aprobado por el Consejo Rector y será objeto de inscripción obligatoria en registro público previsto a tal fin.» «vigencia o duración del plan, que no podrá ser superior a cuatro años» `registered`: until the register takes such plans the provisional deposit serves, and from then on there are three months to register: [L:2026:1 art. dt-1] «Desde que se habilite la posibilidad de registrar los planes de igualdad de las cooperativas de trabajo asociado, deberá producirse su registro en el plazo de tres meses.» A cooperative that must have a plan for its hired workers needs both. -/
def equalityPlanInForce (approvedByCouncil registered : Bool) (since today : Date) : Bool := approvedByCouncil && registered && decide (since ≤ today) && decide (today ≤ civilExpiry since (.years 4))

/-! ## Discipline -/

/-- To whom an expelled member appeals. -/
inductive AppealBody where
  | committee
  | assembly
  deriving DecidableEq, Repr

/-- Last day of the appeal: fifteen days, not the month of art. 18. [L:1999:27 art. 82] «La expulsión de los socios trabajadores sólo podrá ser acordada por el Consejo Rector, contra cuya decisión se podrá recurrir, en el plazo de quince días desde la notificación de la misma, ante el Comité de Recursos que resolverá en el plazo de dos meses o ante la Asamblea General que resolverá en la primera Asamblea que se convoque.» -/
def expulsionAppealUntil (notified : Date) : Date := civilExpiry notified (.days 15)

theorem half_the_time_of_other_members : expulsionAppealUntil ⟨2026, 9, 1⟩ = ⟨2026, 9, 16⟩ ∧ Cooperatives.appealUntil ⟨2026, 9, 1⟩ = ⟨2026, 10, 1⟩ := by decide

/-- Day after which silence means that the member has won; `none`: no such day. [L:1999:27 art. 82] «Transcurrido dicho plazo sin haber adoptado la decisión, se entenderá estimado el recurso.» -/
def wonBySilenceAfter (b : AppealBody) (appealed : Date) : Option Date := match b with | .committee => some (civilExpiry appealed (.months 2)) | .assembly => none

/-- FINDING: silence helps the member only before the committee. The assembly decides *en la primera Asamblea que se convoque*, a day and not a term, so where the statutes have no committee the time that must have run out never begins; the council chooses how long he waits. -/
theorem no_silence_of_the_assembly (d : Date) : wonBySilenceAfter .assembly d = none ∧ (wonBySilenceAfter .committee d).isSome = true := ⟨rfl, rfl⟩

/-- An expulsion. -/
structure Expulsion where
  byCouncil : Bool
  notified : Date
  appealed : Option Date
  confirmed : Bool

/-- Whether it works today. [L:1999:27 art. 82] «El acuerdo de expulsión sólo será ejecutivo desde que sea ratificado por el correspondiente órgano o haya transcurrido el plazo para recurrir ante el mismo, aunque el Consejo Rector podrá suspender al socio trabajador en su empleo, conservando éste todos sus derechos económicos.» -/
def Expulsion.effective (e : Expulsion) (today : Date) : Bool :=
  e.byCouncil && match e.appealed with
    | some a => e.confirmed || decide (expulsionAppealUntil e.notified < a) && decide (expulsionAppealUntil e.notified < today)
    | none => decide (expulsionAppealUntil e.notified < today)

/-- Until then he may be kept from work but not from his advances. -/
def paidWhileSuspended (e : Expulsion) (today : Date) : Bool := !e.effective today

theorem expulsion_example :
    (Expulsion.mk true ⟨2026, 9, 1⟩ none false).effective ⟨2026, 9, 16⟩ = false ∧ (Expulsion.mk true ⟨2026, 9, 1⟩ none false).effective ⟨2026, 9, 17⟩ = true ∧
    (Expulsion.mk true ⟨2026, 9, 1⟩ (some ⟨2026, 9, 10⟩) false).effective ⟨2026, 10, 30⟩ = false ∧ (Expulsion.mk false ⟨2026, 9, 1⟩ none false).effective ⟨2026, 12, 1⟩ = false := by decide

/-! ## Suspension and leave of absence -/

/-- Causes. [L:1999:27 art. 84] «a) Incapacidad temporal de la persona socia trabajadora.» «c) Riesgo durante el embarazo y riesgo durante la lactancia natural de un menor de nueve meses. d) Privación de libertad de la persona socia trabajadora, mientras no exista sentencia condenatoria. e) Excedencia forzosa, por designación o elección para el ejercicio de un cargo público o en el movimiento cooperativo, que imposibilite la asistencia al trabajo de la persona socia trabajadora.
    f) Causas económicas, técnicas, organizativas, de producción o derivadas de fuerza mayor. g) Razones disciplinarias. h) Decisión de la socia trabajadora que se vea obligada a abandonar su trabajo como consecuencia de ser víctima de violencia de género o de violencia sexual.» Birth, adoption and foster care (letter b) under the conditions of the statute of workers. -/
inductive Cause where
  | illness
  | birthOrAdoption
  | riskInPregnancy
  | prisonBeforeJudgment
  | publicOffice
  | economic
  | disciplinary
  | violence
  /-- *Excedencia voluntaria*, where the statutes, internal rules or assembly allow it. -/
  | voluntaryLeave
  deriving DecidableEq, Repr

/-- Whether the post is kept. [L:1999:27 art. 84] «Al cesar las causas de suspensión previstas en el apartado anterior, la persona socia trabajadora recobrará la plenitud de sus derechos y obligaciones como persona socia, y tendrá derecho a la reincorporación a su puesto de trabajo.» For voluntary leave: «No tendrán derecho a la reserva de su puesto de trabajo, sino únicamente el derecho preferente al reingreso en las vacantes de los puestos de trabajo iguales o similares al suyo, que hubiera o se produjeran en la cooperativa.» -/
def Cause.postKept (c : Cause) : Bool := decide (c ≠ .voluntaryLeave)

/-- Longest voluntary leave. [L:1999:27 art. 84] «Los estatutos, o el reglamento de régimen interno, o en su defecto, la Asamblea General, podrán prever la posibilidad de conceder a las personas socias trabajadoras excedencias voluntarias con la duración máxima que se determine por el Consejo Rector, salvo que existiese una limitación prevista en las disposiciones referenciadas.» In months. -/
def longestVoluntaryLeave (foreseen : Bool) (setByRules : Option Nat) (setByCouncil : Nat) : Nat := if foreseen then setByRules.getD setByCouncil else 0

/-- Whether the suspended member keeps his vote; `none` where the text is silent. [L:1999:27 art. 84] «Las personas socias trabajadoras incursas en los supuestos a), b), c), d) y f) del apartado 1, mientras estén en situación de suspensión, conservarán el resto de sus derechos y obligaciones como persona socia.» «Las personas socias trabajadoras incursas en el supuesto e) del referido apartado 1, mientras estén en situación de suspensión, tendrán los derechos establecidos en esta ley para las personas socias, excepto a percibir anticipos y retornos, el derecho al voto y a ser elegidos para ocupar cargos en los órganos sociales» -/
def Cause.keepsVote : Cause → Option Bool
  | .illness | .birthOrAdoption | .riskInPregnancy | .prisonBeforeJudgment | .economic => some true
  | .publicOffice => some false
  | .disciplinary | .violence => none
  /- By the reference that the finding below describes. -/
  | .voluntaryLeave => some false

/-- FINDING: the act 1/2026 put a new number 4 into art. 84 and left a reference behind. For the rights of a member on voluntary leave the text sends to number 4 and the cause of letter e), but number 4 now speaks of permanent incapacity; the rule on letter e) stands in number 7. And for a member suspended for discipline or as a victim of violence no number says which other rights are kept.
    [L:1999:27 art. 84] «Sus demás derechos y obligaciones serán los establecidos en el apartado 4 para las personas socias trabajadoras incursas en el supuesto e) del apartado 1.» -/
theorem causes_without_rule (c : Cause) : c.keepsVote = none ↔ c = .disciplinary ∨ c = .violence := by cases c <;> decide

/-- Whether a worker can be hired for a fixed time in his place, outside the limit of hours. [L:1999:27 art. 84] «En los supuestos a), b), c), d) y e) del apartado 1, las cooperativas de trabajo asociado, para sustituir a las personas socias trabajadoras en situación de suspensión, podrán celebrar contratos de trabajo de duración determinada con las personas trabajadoras asalariadas en los que conste la persona a la que sustituye y la causa que lo motiva.» -/
def Cause.substituteAllowed (c : Cause) (contractNamesPersonAndCause : Bool) : Bool :=
  contractNamesPersonAndCause && (match c with | .illness | .birthOrAdoption | .riskInPregnancy | .prisonBeforeJudgment | .publicOffice => true | _ => false)

/-- Back from public office. [L:1999:27 art. 84] «la persona socia trabajadora deberá reincorporarse en el plazo máximo de un mes a partir de la cesación en el cargo o función» -/
def backFromOfficeBy (ended : Date) : Date := civilExpiry ended (.months 1)

/-- Who decides on a suspension for economic causes or force majeure, its length and the persons. [L:1999:27 art. 84] «la Asamblea General, salvo previsión estatutaria, deberá declarar la necesidad de que, por alguna de las mencionadas causas, pasen a la situación de suspensión la totalidad o parte de personas socias trabajadoras que integran la cooperativa, así como el tiempo que ha de durar la suspensión y designar personas socias trabajadoras concretas» -/
def economicSuspensionValid (byAssembly statutesNameAnotherOrgan byThatOrgan namesDurationAndPersons : Bool) : Bool := (if statutesNameAnotherOrgan then byThatOrgan else byAssembly) && namesDurationAndPersons

/-- Permanent incapacity. [L:1999:27 art. 84] «con reserva del puesto de trabajo, durante un periodo de dos años a contar desde la fecha de la resolución por la que se declare la incapacidad permanente» if it is likely to be revised for the better; «Sin perjuicio de lo previsto en el apartado anterior» he is out only «cuando no sea posible realizar los ajustes razonables o el cambio a un puesto de trabajo vacante y disponible acorde con el perfil profesional y compatible con la nueva situación de la persona socia trabajadora por constituir una carga excesiva para la cooperativa».
    «La persona socia trabajadora dispondrá de un plazo de diez días naturales desde la fecha de notificación de la resolución en la que se califique la incapacidad permanente en alguno de los grados citados para manifestar por escrito al Consejo Rector de la cooperativa su voluntad de mantener la relación societaria.» «La cooperativa dispondrá de un plazo máximo de tres meses, contados desde la fecha de notificación de la resolución en la que se califique la incapacidad permanente»
    «La decisión será motivada y deberá comunicarse por escrito a la persona socia trabajadora.» -/
def postReservedUntil (resolution : Date) : Date := civilExpiry resolution (.years 2)
def memberSaysHeStaysBy (notified : Date) : Date := civilExpiry notified (.days 10)
def cooperativeDecidesBy (notified : Date) : Date := civilExpiry notified (.months 3)

/-- `improvementExpected`: the authority expects a revision that lets him return, and the two years of `postReservedUntil` are not over. Afterwards the input is false. -/
def mayEndForIncapacity (improvementExpected memberWantsToStay : Bool) (excessiveBurden : Finding) (reasonedInWriting : Bool) : Option Bool :=
  if improvementExpected then some false
  else if !memberWantsToStay then none
  else if !reasonedInWriting then some false
  else excessiveBurden.decide true false

/-! ## Compulsory exit for economic causes -/

/-- Who decides and names the members. [L:1999:27 art. 85] «la Asamblea General o, en su caso, el Consejo Rector si así lo establecen los Estatutos, deberá designar los socios trabajadores concretos que deben causar baja en la cooperativa, que tendrá la consideración de baja obligatoria justificada» That jobs must go for good is for the assembly to judge: «a criterio de la Asamblea General». -/
def economicExitValid (assemblyFindsNeed namedByAssembly namedByCouncil statutesLetCouncil : Bool) : Bool := assemblyFindsNeed && (namedByAssembly || (namedByCouncil && statutesLetCouncil))

/-- How fast his contributions come back. [L:1999:27 art. 85] «tendrán derecho a la devolución inmediata de sus aportaciones voluntarias al capital socialyala devolución en el plazo de dos años de sus aportaciones obligatorias periodificadas de forma mensual. En todo caso, los importes pendientes de reembolso devengarán el interés legal del dinero que de forma anual deberá abonarse al ex-socio trabajador por la cooperativa. No obstante, cuando la cooperativa tenga disponibilidad de recursos económicos objetivables, la devolución de las aportaciones obligatorias deberá realizarse en el ejercicio económico en curso.»
    Contributions whose refund the council can refuse are bought by the members who stay: «deberán adquirir estas aportaciones en el plazo máximo de seis meses a partir de la fecha de la baja». -/
inductive Part where
  | voluntary
  | compulsory
  /-- Those of art. 45.1.b), whose refund the council may refuse. -/
  | refusable
  deriving DecidableEq, Repr

/-- `yearEnd`: end of the running financial year. -/
def exitRefundBy (p : Part) (left yearEnd : Date) (cooperativeHasFunds : Bool) : Date :=
  match p with
  | .voluntary => left
  | .compulsory => if cooperativeHasFunds then yearEnd else civilExpiry left (.years 2)
  | .refusable => civilExpiry left (.months 6)

/-- Sent away for economic causes he waits two years at most, one who leaves by himself five (`CooperativeFinance.refundBy`). -/
theorem faster_than_ordinary_exit (d y : Date) (h : Real d) : (exitRefundBy .compulsory d y false) ≤ civilExpiry d (.years 5) :=
  addMonths_mono d h (by decide : 12 * 2 ≤ 12 * 5)

/-- One month's part of the compulsory contributions. -/
def monthlyInstalment (compulsory : NatCents) : NatCents := (compulsory + 23) / 24

theorem instalments_cover (c : NatCents) : c ≤ 24 * monthlyInstalment c := by unfold monthlyInstalment NatCents at *; omega

/-- When a service contract or concession passes to a new firm. [L:1999:27 art. 86] «Cuando una cooperativa de trabajo asociado cese, por causas no imputables a la misma, en una contrata de servicios o concesión administrativa y un nuevo empresario se hiciese cargo de éstas, los socios trabajadores que vinieran desarrollando su actividad en las mismas tendrán los mismos derechos y deberes que les hubieran correspondido de acuerdo con la normativa vigente, como si hubiesen prestado su trabajo en la cooperativa en la condición de trabajadores por cuenta ajena.» -/
def treatedAsWorkersOnTransfer (contractEndedByFaultOfCooperative newContractor : Bool) : Bool := !contractEndedByFaultOfCooperative && newContractor

/-! ## Disputes -/

inductive Court where
  | labour
  | civil
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 87] «Las citadas cuestiones se someterán ante la Jurisdicción del Orden Social» «Los conflictos no basados en la prestación del trabajo, o sus efectos, ni comprometidos sus derechos en cuanto aportante de trabajo y que puedan surgir entre cualquier clase de socio y las cooperativas de trabajo asociado, estarán sometidos a la Jurisdicción del Orden Civil.» The article names the act on labour procedure of 1995, which is no longer in force. -/
def courtFor (aboutWorkOrItsEffects : Bool) : Court := if aboutWorkOrItsEffects then .labour else .civil

/-- First the way inside the cooperative. [L:1999:27 art. 87] «exigirá el agotamiento de la vía cooperativa previa, durante la cual quedará en suspenso el cómputo de plazos de prescripción o caducidad para el ejercicio de acciones o de afirmación de derechos» Asked only for matters of work; the other disputes go straight to court under this article. -/
def claimAdmissible (aboutWork internalWayExhausted : Bool) : Bool := !aboutWork || internalWayExhausted

/-- Law that decides, in this order; the statute of workers is not in the list. [L:1999:27 art. 87] «se resolverán aplicando, con carácter preferente, esta Ley, los Estatutos y el Reglamento de régimen interno de las cooperativas, los acuerdos válidamente adoptados por los órganos sociales de la cooperativa y los principios cooperativos» -/
inductive Source where
  | thisAct
  | statutes
  | internalRules
  | resolutions
  | cooperativePrinciples
  | labourLaw
  deriving DecidableEq, Repr

def preferentSources : List Source := [.thisAct, .statutes, .internalRules, .resolutions, .cooperativePrinciples]

theorem labour_court_without_labour_law : courtFor true = .labour ∧ Source.labourLaw ∉ preferentSources := by decide

end SpanishLaw.Business.WorkerCooperatives
