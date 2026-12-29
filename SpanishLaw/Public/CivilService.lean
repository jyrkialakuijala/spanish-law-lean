import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Public employees: scope, selection, temporary staff, loss of status, retirement, leave, holidays, *excedencia*, discipline

Articles 48 and 49 have the wording of Decree-law 42/2026 (in force 26 November 2026). Incompatibilities are in `ConflictsOfInterest`.
COVERS RDLEG:2015:5 2, 4, 7-12, 48-50, 55-57, 59-68, 70, 89-90, 93-98, da-13, da-14, da-17
COVERS L:2021:20 dt-2
COVERS RDL:2021:14 dt-2
LEFT OUT RDLEG:2015:5 1, 3, 5-6, 13-47, 51-54, 58, 69, 71-88, 91-92, 99-100, da-1, da-2, da-3, da-4, da-5, da-6, da-7, da-8, da-9, da-10, da-11, da-12, da-15, da-16: career, pay, bargaining, duties, provision of posts and mobility, other situations, cooperation, rules for single bodies (career, pay and provision wait for the statutes of each administration, final provision 4)
LEFT OUT RDLEG:2015:5 2: singular rules for research staff
LEFT OUT RDLEG:2015:5 10, 55: other rights of interim officials, principles of selection
LEFT OUT RDLEG:2015:5 48: union duties, exams, prenatal care, organ donation, day of assisted dying, duties that cannot be put off, premature children, reduced hours for care
LEFT OUT RDLEG:2015:5 49: death of the child, adoption abroad, child with cancer, victims of terrorism, reduced hours
LEFT OUT RDLEG:2015:5 50: special timetables
LEFT OUT RDLEG:2015:5 61: positive discrimination, permanent selection bodies
LEFT OUT RDLEG:2015:5 89: ex officio leave, victims of terrorism
LEFT OUT RDLEG:2015:5 94: principles of discipline
-/

namespace SpanishLaw.Public.CivilService

open SpanishLaw.Core

/-! ## Who falls under the statute -/

inductive Status where
  | career | interim | labour | politicalStaff          -- *funcionario de carrera*, *interino*, *personal laboral*, *eventual*
  deriving DecidableEq, Repr

/-- Special bodies. `ownLegislation`: Parliament, constitutional organs, judges, prosecutors and court staff, armed forces, police and Guardia Civil, staff paid by tariff, intelligence, Bank of Spain. -/
inductive Service where
  | ordinary | teachingOrHealth | ownLegislation
  deriving DecidableEq, Repr

inductive Applicable where
  | statute                      -- directly
  | specialRulesAndStatute       -- the special rules of the sector and most of the statute
  | onlyIfOwnRulesSaySo
  | labourLawAndNamedArticles
  deriving DecidableEq, Repr

/-- [RDLEG:2015:5 art. 2] «Este Estatuto se aplica al personal funcionario y en lo que proceda al personal laboral al servicio de las siguientes Administraciones Públicas:» «se regirán por la legislación específica dictada por el Estado y por las comunidades autónomas en el ámbito de sus respectivas competencias y por lo previsto en el presente Estatuto, excepto el capítulo II del título III, salvo el artículo 20, y los artículos 22.3, 24 y 84»
    [RDLEG:2015:5 art. 4] «Las disposiciones de este Estatuto sólo se aplicarán directamente cuando así lo disponga su legislación específica al siguiente personal:»
    [RDLEG:2015:5 art. 7] «se rige, además de por la legislación laboral y por las demás normas convencionalmente aplicables, por los preceptos de este Estatuto que así lo dispongan»
    [RDLEG:2015:5 art. 8] «Funcionarios de carrera.» «Funcionarios interinos.» «Personal laboral, ya sea fijo, por tiempo indefinido o temporal.» «Personal eventual.» -/
def applicable (st : Status) (sv : Service) : Applicable :=
  match st, sv with
  | .labour, _ => .labourLawAndNamedArticles
  | _, .ordinary => .statute
  | _, .teachingOrHealth => .specialRulesAndStatute
  | _, .ownLegislation => .onlyIfOwnRulesSaySo

/-- Whether birth, adoption, breastfeeding and parental leave follow this statute and not the Workers' Statute: so for labour staff of an administration too, against the general rule for them.
    [RDLEG:2015:5 art. 7] «No obstante, en materia de permisos de nacimiento, adopción, del progenitor diferente de la madre biológica, de lactancia y parental, el personal laboral al servicio de las Administraciones públicas se regirá por lo previsto en el presente Estatuto» -/
def familyLeaveUnderStatute (st : Status) (sv : Service) : Bool := applicable st sv != .onlyIfOwnRulesSaySo

theorem labour_staff_family_leave (sv : Service) : applicable .labour sv = .labourLawAndNamedArticles ∧ familyLeaveUnderStatute .labour sv = true := by
  cases sv <;> decide

/-- Functions that take part in public authority belong to officials alone. [RDLEG:2015:5 art. 9] «corresponden exclusivamente a los funcionarios públicos»
    [RDLEG:2015:5 art. 12] «sólo realiza funciones expresamente calificadas como de confianza o asesoramiento especial» [RDLEG:2015:5 art. 11] «respetando en todo caso lo establecido en el artículo 9.2» -/
def mayExercisePublicAuthority : Status → Bool
  | .career | .interim => true
  | .labour | .politicalStaff => false

/-! ## Access -/

inductive Nationality where
  | spanish
  | unionOrTreaty              -- a Member State, or a State with free movement by a treaty of the Union
  | familyOfThose              -- spouse not legally separated; descendants under 21 or dependent
  | otherLegalResident
  | otherWithoutResidence
  deriving DecidableEq, Repr

/-- `authority`: the post takes part in public authority or safeguards the interests of the State; `lawExempts`: a statute lifts the requirement for reasons of general interest.
    [RDLEG:2015:5 art. 57] «con excepción de aquellos que directa o indirectamente impliquen una participación en el ejercicio del poder público» «al cónyuge de los españoles y de los nacionales de otros Estados miembros de la Unión Europea, siempre que no estén separados de derecho y a sus descendientes» «así como los extranjeros con residencia legal en España podrán acceder a las Administraciones Públicas, como personal laboral, en igualdad de condiciones que los españoles»
    «Sólo por ley de las Cortes Generales o de las asambleas legislativas de las comunidades autónomas podrá eximirse del requisito de la nacionalidad por razones de interés general» [RDLEG:2015:5 art. 56] «Tener la nacionalidad española, sin perjuicio de lo dispuesto en el artículo siguiente.» -/
def nationalityAllows (n : Nationality) (asOfficial authority lawExempts : Bool) : Bool :=
  match n with
  | .spanish => true
  | .unionOrTreaty | .familyOfThose => !asOfficial || !authority || lawExempts
  | .otherLegalResident => !asOfficial || lawExempts
  | .otherWithoutResidence => asOfficial && lawExempts

/-- [RDLEG:2015:5 art. 56] «Tener cumplidos dieciséis años y no exceder, en su caso, de la edad máxima de jubilación forzosa.» «No haber sido separado mediante expediente disciplinario del servicio de cualquiera de las Administraciones Públicas» «ni hallarse en inhabilitación absoluta o especial para empleos o cargos públicos por resolución judicial» «Poseer la titulación exigida.» -/
/- A bar for labour posts reaches only tasks like those of the post lost: see the comments on the two fields. -/
structure Candidate where
  age : Nat
  maximumAge : Nat                 -- compulsory retirement, or another age set by statute
  fitForTasks : Bool
  dismissedByDiscipline : Bool     -- for a labour post: only from similar tasks; a like penalty of another State counts for its nationals
  barredByCourt : Bool             -- the same
  degreeHeld : Bool
  specificRequirementsMet : Bool   -- objective, proportionate, abstract and general
  deriving DecidableEq, Repr

def Candidate.mayTakePart (c : Candidate) (nationalityOk : Bool) : Bool :=
  nationalityOk && decide (16 ≤ c.age) && decide (c.age ≤ c.maximumAge) && c.fitForTasks && !c.dismissedByDiscipline && !c.barredByCourt && c.degreeHeld && c.specificRequirementsMet

inductive SelectionSystem where
  | examination              -- *oposición*
  | examinationAndMerits     -- *concurso-oposición*
  | meritsOnly               -- *concurso*
  deriving DecidableEq, Repr

/-- [RDLEG:2015:5 art. 61] «Los sistemas selectivos de funcionarios de carrera serán los de oposición y concurso-oposición» «Sólo en virtud de ley podrá aplicarse, con carácter excepcional, el sistema de concurso que consistirá únicamente en la valoración de méritos.» «Los sistemas selectivos de personal laboral fijo serán los de oposición, concurso-oposición, con las características establecidas en el apartado anterior, o concurso de valoración de méritos.»
    For interim and temporary staff the statute fixes principles, not a system: [RDLEG:2015:5 art. 10] «por los principios de igualdad, mérito, capacidad, publicidad y celeridad». `none` for political staff, who are chosen freely. -/
def systemAllowed (st : Status) (permanent byStatute : Bool) (s : SelectionSystem) : Option Bool :=
  match st, permanent with
  | .career, _ => some (s != .meritsOnly || byStatute)
  | .labour, true => some true
  | .labour, false | .interim, _ => some true
  | .politicalStaff, _ => none

/-- Merits can never decide alone in a process with tests. `passedTests`: the candidate passed the tests of capacity.
    [RDLEG:2015:5 art. 61] «sólo podrán otorgar a dicha valoración una puntuación proporcionada que no determinará, en ningún caso, por sí misma el resultado del proceso selectivo» -/
def meritScoreLawful (proportionate decidesAlone : Bool) : Bool := proportionate && !decidesAlone

/-- Who may sit on a selection board. [RDLEG:2015:5 art. 60] «El personal de elección o de designación política, los funcionarios interinos y el personal eventual no podrán formar parte de los órganos de selección.» «no pudiendo ostentarse ésta en representación o por cuenta de nadie» -/
def maySitOnBoard (st : Status) (electedOrPoliticallyAppointed onBehalfOfAnother : Bool) : Bool :=
  (st == .career || st == .labour) && !electedOrPoliticallyAppointed && !onBehalfOfAnother

/-- Most candidates that the board may propose. When all posts were proposed and some of those chosen renounce before appointment or taking office, a complementary list of the next ones can be asked for.
    [RDLEG:2015:5 art. 61] «no podrán proponer el acceso a la condición de funcionario de un número superior de aprobados al de plazas convocadas, excepto cuando así lo prevea la propia convocatoria» «relación complementaria de los aspirantes que sigan a los propuestos» -/
def proposalLawful (posts proposed : Nat) (callAllowsMore : Bool) : Bool := decide (proposed ≤ posts) || callAllowsMore

def complementaryList (posts proposed renounced : Nat) : Nat := if proposed = posts then renounced else 0

/-- [RDLEG:2015:5 art. 59] «se reservará un cupo no inferior al siete por ciento de las vacantes» «al menos, el dos por ciento de las plazas ofertadas lo sea para ser cubiertas por personas que acrediten discapacidad intelectual» -/
def disabilityQuotaMet (vacancies reserved reservedIntellectual : Nat) : Bool :=
  decide (7 * vacancies ≤ 100 * reserved) && decide (2 * vacancies ≤ 100 * reservedIntellectual) && decide (reservedIntellectual ≤ reserved)

/-- A minimum share rounds up: in an offer of 15 vacancies one reserved post is under seven percent. -/
example : disabilityQuotaMet 15 1 1 = false ∧ disabilityQuotaMet 15 2 1 = true := by decide

/-- The four steps, one after the other. [RDLEG:2015:5 art. 62] «La condición de funcionario de carrera se adquiere por el cumplimiento sucesivo de los siguientes requisitos: a) Superación del proceso selectivo. b) Nombramiento por el órgano o autoridad competente, que será publicado en el Diario Oficial correspondiente. c) Acto de acatamiento de la Constitución» «d) Toma de posesión dentro del plazo que se establezca.»
    «no podrán ser funcionarios y quedarán sin efecto las actuaciones relativas a quienes no acrediten, una vez superado el proceso selectivo, que reúnen los requisitos» -/
def isCareerOfficial (passed provedRequirements appointedAndPublished allegiance tookOfficeInTime : Bool) : Bool :=
  passed && provedRequirements && appointedAndPublished && allegiance && tookOfficeInTime

/-- Work as interim official or as political staff never makes a career official. [RDLEG:2015:5 art. 10] «en ningún caso dará lugar al reconocimiento de la condición de funcionario de carrera» [RDLEG:2015:5 art. 12] «no podrá constituir mérito para el acceso a la Función Pública o para la promoción interna» [RDLEG:2015:5 art. 55] «Todos los ciudadanos tienen derecho al acceso al empleo público de acuerdo con los principios constitucionales de igualdad, mérito y capacidad» -/
theorem no_status_without_selection (b c d e : Bool) : isCareerOfficial false b c d e = false := by simp [isCareerOfficial]

/-! ## Interim officials -/

/-- [RDLEG:2015:5 art. 10] «La existencia de plazas vacantes, cuando no sea posible su cobertura por funcionarios de carrera, por un máximo de tres años, en los términos previstos en el apartado 4.» «La sustitución transitoria de los titulares, durante el tiempo estrictamente necesario.»
    «La ejecución de programas de carácter temporal, que no podrán tener una duración superior a tres años, ampliable hasta doce meses más por las leyes de Función Pública que se dicten en desarrollo de este Estatuto.» «El exceso o acumulación de tareas por plazo máximo de nueve meses, dentro de un periodo de dieciocho meses.» -/
inductive InterimGround where
  | vacancy
  | substitution
  | programme (extensionMonthsByStatute : Nat)
  | excessOfWork
  deriving DecidableEq, Repr

/-- Longest time in months; `none`: as long as the replaced person is away. -/
def InterimGround.maximumMonths : InterimGround → Option Nat
  | .vacancy => some 36
  | .substitution => none
  | .programme ext => some (36 + min ext 12)
  | .excessOfWork => some 9

/-- The maximum stays and the compensations came in 2021 and bind only for staff appointed or hired later: under Act 20/2021 after 30 December 2021, under the decree-law before it, with the same rule on effects, after 8 July 2021.
    Reading adopted: those of the months between the two stay under the decree-law.
    [L:2021:20 art. dt-2] «serán de aplicación únicamente respecto del personal temporal nombrado o contratado con posterioridad a su entrada en vigor» [RDL:2021:14 art. dt-2] «serán de aplicación únicamente respecto del personal temporal nombrado o contratado con posterioridad a su entrada en vigor» -/
def underReformOf2021 (appointed : Date) : Bool := decide ((⟨2021, 7, 8⟩ : Date) < appointed)

/-- How long the interim in a vacancy may stay, for appointments under the reform of 2021. The post covered earlier by a career official ends the service earlier. `call`: day on which the call for the post was published, if any; `offer`: day of the public employment offer or like instrument that holds the post; `resolved`: day on which the call was decided, if any.
    [RDLEG:2015:5 art. 10] «No obstante, transcurridos tres años desde el nombramiento del personal funcionario interino se producirá el fin de la relación de interinidad, y la vacante solo podrá ser ocupada por personal funcionario de carrera, salvo que el correspondiente proceso selectivo quede desierto»
    «siempre que se haya publicado la correspondiente convocatoria dentro del plazo de los tres años, a contar desde la fecha del nombramiento del funcionario interino y sea resuelta conforme a los plazos establecidos en el artículo 70 del TREBEP. En este supuesto podrá permanecer hasta la resolución de la convocatoria, sin que su cese dé lugar a compensación económica.»
    [RDLEG:2015:5 art. 70] «la ejecución de la oferta de empleo público o instrumento similar deberá desarrollarse dentro del plazo improrrogable de tres años» -/
def mayStayUntil (appointed : Date) (call offer : Option Date) (resolved : Option Date) : Date :=
  let end3 := civilExpiry appointed (.years 3)
  match call, offer with
  | some c, some o =>
      if c ≤ end3 then
        let limit := civilExpiry o (.years 3)
        match resolved with
        | some r => if r ≤ limit then Date.max end3 r else Date.max end3 limit
        | none => Date.max end3 limit
      else end3
  | _, _ => end3

/-- FINDING: the maximum of three years is a maximum only when nothing is done. An offer and a call on the last day of the third year keep the interim in the post for up to three years more, and the statute denies compensation for them. -/
theorem three_years_can_become_six :
    mayStayUntil ⟨2026, 3, 1⟩ (some ⟨2029, 3, 1⟩) (some ⟨2029, 3, 1⟩) none = ⟨2032, 3, 1⟩ := by decide

/-- A call one day late does not help. -/
example : mayStayUntil ⟨2026, 3, 1⟩ (some ⟨2029, 3, 2⟩) (some ⟨2028, 3, 2⟩) none = ⟨2029, 3, 1⟩ := by decide

inductive EndCause where
  | coveredByCareerOfficial | postSuppressed | termOfAppointment | causeEnded
  | discipline | resignation
  deriving DecidableEq, Repr

/-- Compensation of the interim official. `appointed`: only appointments under the reform of 2021 give it (`underReformOf2021`). A stay prolonged by a call in time (`mayStayUntil`) does not break the maximum. `months`: months served under the appointment that broke the maximum; `fixedDaily`, `fixedMonthly`: fixed pay per day and per month. Reading adopted: twenty days for twelve months, in proportion for the months of an unfinished year, rounded down to the cent.
    [RDLEG:2015:5 art. da-17] «El incumplimiento del plazo máximo de permanencia dará lugar a una compensación económica para el personal funcionario interino afectado, que será equivalente a veinte días de sus retribuciones fijas por año de servicio, prorrateándose por meses los períodos de tiempo inferiores a un año, hasta un máximo de doce mensualidades.» «El derecho a esta compensación nacerá a partir de la fecha del cese efectivo» «No habrá derecho a compensación en caso de que la finalización de la relación de servicio sea por causas disciplinarias ni por renuncia voluntaria.»
    [RDLEG:2015:5 art. 10] «por cualquiera de las siguientes causas, además de por las previstas en el artículo 63, sin derecho a compensación alguna» -/
def interimCompensation (appointed : Date) (maximumBroken left : Bool) (cause : EndCause) (months : Nat) (fixedDaily fixedMonthly : NatCents) : NatCents :=
  if underReformOf2021 appointed && maximumBroken && left && cause != .discipline && cause != .resignation then min (20 * fixedDaily * months / 12) (12 * fixedMonthly) else 0

/-- Temporary labour staff: only the difference to the indemnity for the end of the contract; none after a fair disciplinary dismissal or a resignation.
    [RDLEG:2015:5 art. da-17] «en la diferencia entre el máximo de veinte días de su salario fijo por año de servicio, con un máximo de doce mensualidades, y la indemnización que le correspondiera percibir por la extinción de su contrato» «despido disciplinario declarado procedente o por renuncia voluntaria» «sin perjuicio de la indemnización que pudiera corresponder por vulneración de la normativa laboral específica»
    The remedy is money, not the post: an act or pact that prolongs the stay beyond the maximum «será nulo de pleno derecho». -/
def temporaryLabourCompensation (hired : Date) (maximumBroken left fairDismissalOrResignation : Bool) (months : Nat) (fixedDaily fixedMonthly contractIndemnity : NatCents) : NatCents :=
  if underReformOf2021 hired && maximumBroken && left && !fairDismissalOrResignation then min (20 * fixedDaily * months / 12) (12 * fixedMonthly) - contractIndemnity else 0

/-- Within the maximum nothing is owed, however the service ends. -/
theorem no_compensation_within_maximum (a : Date) (l : Bool) (c : EndCause) (m : Nat) (d f : NatCents) : interimCompensation a false l c m d f = 0 := by
  simp [interimCompensation]

/-- Four years and a half at 80 euros a day: 54 months give 7,200 euros; the ceiling of twelve months of 2,400 euros is not reached. One appointed in 2019 gets nothing by this rule, however long the service. -/
example : interimCompensation ⟨2022, 1, 10⟩ true true .coveredByCareerOfficial 54 (euros 80) (euros 2400) = euros 7200
    ∧ interimCompensation ⟨2019, 1, 10⟩ true true .coveredByCareerOfficial 90 (euros 80) (euros 2400) = 0 := by decide

/-- Political staff go when the authority goes, or at any time. [RDLEG:2015:5 art. 12] «El nombramiento y cese serán libres. El cese tendrá lugar, en todo caso, cuando se produzca el de la autoridad a la que se preste la función de confianza o asesoramiento.» -/
def politicalStaffLeaves (dismissedFreely authorityLeft : Bool) : Bool := dismissedFreely || authorityLeft

/-! ## Loss of the status, retirement, return -/

/-- [RDLEG:2015:5 art. 63] «La renuncia a la condición de funcionario.» «La pérdida de la nacionalidad.» «La jubilación total del funcionario.» «La sanción disciplinaria de separación del servicio que tuviere carácter firme.» «La pena principal o accesoria de inhabilitación absoluta o especial para cargo público que tuviere carácter firme.» -/
inductive LossCause where
  | resignation (inWriting accepted : Bool)
  | nationality (countedForAppointment acquiredAnotherAtOnce : Bool)
  | fullRetirement (byIncapacity : Bool)
  | disciplinarySeparation (final : Bool)
  | absoluteBar (final : Bool)
  | specialBar (final coversThisPost : Bool)
  deriving DecidableEq, Repr

/-- [RDLEG:2015:5 art. 64] «habrá de ser manifestada por escrito y será aceptada expresamente por la Administración, salvo lo dispuesto en el apartado siguiente» [RDLEG:2015:5 art. 65] «que haya sido tenida en cuenta para el nombramiento, determinará la pérdida de la condición de funcionario salvo que simultáneamente se adquiera la nacionalidad de alguno de dichos Estados»
    [RDLEG:2015:5 art. 66] «respecto a todos los empleos o cargos que tuviere» «respecto de aquellos empleos o cargos especificados en la sentencia» -/
def LossCause.loses : LossCause → Bool
  | .resignation w a => w && a
  | .nationality counted another => counted && !another
  | .fullRetirement _ => true
  | .disciplinarySeparation f | .absoluteBar f => f
  | .specialBar f covers => f && covers

/-- [RDLEG:2015:5 art. 64] «No podrá ser aceptada la renuncia cuando el funcionario esté sujeto a expediente disciplinario o haya sido dictado en su contra auto de procesamiento o de apertura de juicio oral por la comisión de algún delito.» -/
def resignationAcceptable (disciplinaryFileOpen chargedOrCommittedForTrial : Bool) : Bool := !disciplinaryFileOpen && !chargedOrCommittedForTrial

inductive Pensions where
  | generalRegime (ordinaryPensionAgeReached : Bool)      -- the pension age without reduction, from the social security rules
  | statePensioners                                       -- *clases pasivas* and others outside the General Regime
  deriving DecidableEq, Repr

/-- Compulsory retirement. `ownStateRules`: officials with their own State rules on retirement; `extensionGranted`: service prolonged under the statute of the administration.
    [RDLEG:2015:5 art. 67] «La jubilación forzosa se declarará de oficio al cumplir el funcionario los sesenta y cinco años de edad.» «No obstante, en los términos de las leyes de Función Pública que se dicten en desarrollo de este Estatuto, se podrá solicitar la prolongación de la permanencia en el servicio activo como máximo hasta que se cumpla setenta años de edad» «quedarán excluidos los funcionarios que tengan normas estatales específicas de jubilación»
    «Con independencia de la edad legal de jubilación forzosa establecida en el apartado 3, la edad de la jubilación forzosa del personal funcionario incluido en el Régimen General de la Seguridad Social será, en todo caso, la que prevean las normas reguladoras de dicho régimen para el acceso a la pensión de jubilación en su modalidad contributiva sin coeficiente reductor por razón de la edad.»
    Reading adopted: the prolongation is open to officials under the General Regime too. -/
def compulsoryRetirement (p : Pensions) (age : Nat) (ownStateRules extensionGranted : Bool) : Option Bool :=
  if ownStateRules then none
  else if extensionGranted && decide (age < 70) then some false
  else match p with
    | .generalRegime reached => some reached
    | .statePensioners => some (decide (65 ≤ age))

/-- Sixty-five is not the age for an official under the General Regime who has not yet reached the ordinary pension age. -/
theorem general_regime_not_at_65 : compulsoryRetirement (.generalRegime false) 65 false false = some false ∧ compulsoryRetirement .statePensioners 65 false false = some true := by decide

inductive Return where
  | asOfRight | discretionary | newSelectionOnly
  deriving DecidableEq, Repr

/-- Way back after the loss. [RDLEG:2015:5 art. 68] «En caso de extinción de la relación de servicios como consecuencia de pérdida de la nacionalidad o jubilación por incapacidad permanente para el servicio, el interesado, una vez desaparecida la causa objetiva que la motivó, podrá solicitar la rehabilitación de su condición de funcionario, que le será concedida.»
    «podrán conceder, con carácter excepcional, la rehabilitación, a petición del interesado, de quien hubiera perdido la condición de funcionario por haber sido condenado a la pena principal o accesoria de inhabilitación» (silence refuses it) [RDLEG:2015:5 art. 64] «no inhabilita para ingresar de nuevo en la Administración Pública a través del procedimiento de selección establecido»
    `none`: no way back is named; one separated by discipline does not even meet the requirements of article 56. Retirement by age is for good. -/
def LossCause.wayBack : LossCause → Option Return
  | .nationality _ _ | .fullRetirement true => some .asOfRight
  | .fullRetirement false => none
  | .absoluteBar _ | .specialBar _ _ => some .discretionary
  | .resignation _ _ => some .newSelectionOnly
  | .disciplinarySeparation _ => none

/-! ## Leave (*permisos*) and holidays -/

inductive Relative where
  | spouseOrPartner | firstBlood | firstAffinity | secondDegree | cohabitant | none
  deriving DecidableEq, Repr

/-- Working days for serious accident or illness, hospital, or surgery with rest at home. `cohabitant`: lives in the same home and needs the official's care.
    [RDLEG:2015:5 art. 48] «del cónyuge, pareja de hecho o parientes hasta el primer grado por consanguinidad o afinidad, así como de cualquier otra persona distinta de las anteriores que conviva con el funcionario o funcionaria en el mismo domicilio y que requiera el cuidado efectivo de aquella, cinco días hábiles» «de un familiar dentro del segundo grado de consanguinidad o afinidad, el permiso será de cuatro días hábiles» -/
def illnessDays : Relative → Nat
  | .spouseOrPartner | .firstBlood | .firstAffinity | .cohabitant => 5
  | .secondDegree => 4
  | .none => 0

/-- Working days after a death, to be begun within four weeks of it.
    [RDLEG:2015:5 art. 48] «Por fallecimiento del cónyuge, pareja de hecho o familiar dentro del primer grado de consanguinidad, diez días hábiles. En el caso de fallecimiento de familiar de primer grado de afinidad o de segundo grado de consanguinidad o afinidad, el permiso será de tres días hábiles cuando se produzca en la misma localidad y de cinco días hábiles cuando sea en distinta localidad.» «en cualquier momento dentro de las cuatro semanas posteriores a la fecha del fallecimiento» -/
def deathDays (r : Relative) (sameTown : Bool) : Nat :=
  match r with
  | .spouseOrPartner | .firstBlood => 10
  | .firstAffinity | .secondDegree => if sameTown then 3 else 5
  | .cohabitant | .none => 0

def deathLeaveMayStart (death start : Date) : Bool := decide (death ≤ start) && decide (start ≤ civilExpiry death (.days 28))

/-- FINDING: the person who shares the home but is neither relative nor registered partner gives five days for illness and none for death. -/
theorem cohabitant_illness_but_no_death (t : Bool) : illnessDays .cohabitant = 5 ∧ deathDays .cohabitant t = 0 := by cases t <;> decide

/-- Other fixed leave, in days. [RDLEG:2015:5 art. 48] «Por traslado de domicilio sin cambio de residencia, un día.» «Por asuntos particulares, seis días al año.» «Por matrimonio o registro o constitución formalizada por documento público de pareja de hecho, quince días.»
    Extra days for seniority only where the administration grants them: [RDLEG:2015:5 art. da-13] «hasta dos días adicionales de permiso por asuntos particulares al cumplir el sexto trienio, incrementándose, como máximo, en un día adicional por cada trienio cumplido a partir del octavo» -/
def moveDays : Nat := 1
def marriageOrPartnershipDays : Nat := 15

/-- Most days for private affairs in a year. `triennia`: completed periods of three years. -/
def privateAffairsDays (grantsSeniorityDays : Bool) (triennia : Nat) : Nat :=
  6 + (if grantsSeniorityDays && decide (6 ≤ triennia) then 2 + (triennia - 7) else 0)

/-- Sixth and seventh triennium two days more, the eighth three. -/
example : privateAffairsDays true 7 = 8 ∧ privateAffairsDays true 8 = 9 ∧ privateAffairsDays true 5 = 6 ∧ privateAffairsDays false 9 = 6 := by decide

/-- Leave for birth, adoption, guardianship for adoption or fostering of at least a year, in weeks, for each parent.
    [RDLEG:2015:5 art. 49] «tendrán derecho cada uno a un permiso de una duración de veinte semanas» «En el supuesto de monoparentalidad, por existir una única persona progenitora, el permiso será de treinta y cuatro semanas.» «seis semanas ininterrumpidas inmediatamente posteriores al parto, que serán obligatorias y habrán de disfrutarse a jornada completa»
    «once semanas, veintidós en el caso de monoparentalidad» «hasta que el hijo o la hija cumpla doce meses» «tres semanas, seis en el caso de monoparentalidad» «hasta que el hijo o la hija cumpla los ocho años»
    The third week of care (the fifth and sixth of a single parent) is for births, adoptions and guardianships since 26 November 2026 only, and can be taken from 1 March 2027: single transitional provision of Decree-law 42/2026, which is not among the consolidated texts and is told here from the official journal.
    For those before: [RDLEG:2015:5@2026-06-01 art. 49] «tendrá una duración de diecinueve semanas» «el permiso será de treinta y dos semanas» «Dos semanas, cuatro en el caso de monoparentalidad, para el cuidado del menor» -/
structure BirthLeave where
  compulsory : Nat
  untilTwelveMonths : Nat
  untilEightYears : Nat
  deriving DecidableEq, Repr

/-- `event`: day of birth, or of the decision on adoption, guardianship or fostering. `none`: before 31 July 2025, when Decree-law 9/2025 came into force; its own transitional rules are not modelled. -/
def birthLeave (singleParent : Bool) (event : Date) : Option BirthLeave :=
  if event < ⟨2025, 7, 31⟩ then none
  else if event < ⟨2026, 11, 26⟩ then some (if singleParent then ⟨6, 22, 4⟩ else ⟨6, 11, 2⟩)
  else some (if singleParent then ⟨6, 22, 6⟩ else ⟨6, 11, 3⟩)

/-- First day on which the weeks added in 2026 can be taken. -/
def addedWeeksFrom : Date := ⟨2027, 3, 1⟩

def BirthLeave.total (b : BirthLeave) : Nat := b.compulsory + b.untilTwelveMonths + b.untilEightYears

/-- The parts add up to the totals of the article, new and old: a child born one day too early gives a week less, or two to a single parent. -/
theorem birth_leave_totals : (birthLeave false ⟨2026, 11, 26⟩).map (·.total) = some 20 ∧ (birthLeave true ⟨2026, 11, 26⟩).map (·.total) = some 34
    ∧ (birthLeave false ⟨2026, 11, 25⟩).map (·.total) = some 19 ∧ (birthLeave true ⟨2026, 11, 25⟩).map (·.total) = some 32 := by decide

/-- Extra weeks for one parent of a couple, or all of them for a single parent: one for each parent if the child is disabled, and one for each parent for every child after the first.
    [RDLEG:2015:5 art. 49] «tendrá una duración adicional de dos semanas, una para cada una de las personas progenitoras» «por cada hijo o hija distinta del primero» «esta podrá disfrutar de las ampliaciones completas previstas en este apartado para el caso de familias con dos personas progenitoras» -/
def extraWeeks (singleParent disabledChild : Bool) (children : Nat) : Nat :=
  (if singleParent then 2 else 1) * ((if disabledChild then 1 else 0) + (children - 1))

/-- Days added while the newborn stays in hospital. [RDLEG:2015:5 art. 49] «este permiso se ampliará en tantos días como el neonato se encuentre hospitalizado, con un máximo de trece semanas adicionales» -/
def hospitalDays (days : Nat) : Nat := min days 91

/-- The leave is personal: nothing passes to the other parent, save what remains when one of them dies. [RDLEG:2015:5 art. 49] «constituye un derecho individual de cada progenitor sin que pueda transferirse su ejercicio» «En caso de fallecimiento de uno de los progenitores, adoptantes, acogedores o guardadores, el otro progenitor, adoptante, acogedor o guardador podrá hacer uso de la totalidad o, en su caso, de la parte que reste de permiso.» -/
def passesToOther (otherParentDied : Bool) : Bool := otherParentDied

/-- Unpaid parental leave. The administration may put it off for a reasonable time, in writing and with another offer, when both parents serve in one unit and it would seriously upset the service. [RDLEG:2015:5 art. 49] «no tendrá carácter retribuido y tendrá una duración no superior a ocho semanas, continuas o discontinuas» «hasta el momento en que el menor cumpla ocho años» «con una antelación de quince días y realizándose por semanas completas» -/
def parentalLeaveAllowed (weeksUsed weeksAsked childAgeYears : Nat) : Bool := decide (weeksUsed + weeksAsked ≤ 8) && decide (childAgeYears < 8)

/-- Breastfeeding, an hour a day until the child is twelve months old. [RDLEG:2015:5 art. 48] «Por lactancia de un hijo menor de doce meses tendrán derecho a una hora de ausencia del trabajo que podrá dividir en dos fracciones.» «sin que pueda transferirse su ejercicio al otro progenitor» «Este permiso se incrementará proporcionalmente en los casos de parto, adopción, guarda con fines de adopción o acogimiento múltiple.» -/
def breastfeedingHours (childMonths children : Nat) : Nat := if childMonths < 12 then children else 0

/-- Holidays in working days, Saturdays not counted. Reading adopted: a proportion is rounded down to whole days (the text has no rule), and the days for seniority are added for a full year only. `extra`: up to four for seniority where the administration grants them.
    [RDLEG:2015:5 art. 50] «unas vacaciones retribuidas de veintidós días hábiles, o de los días que correspondan proporcionalmente si el tiempo de servicio durante el año fue menor» «no se considerarán como días hábiles los sábados»
    [RDLEG:2015:5 art. da-14] «hasta un máximo de cuatro días adicionales de vacaciones en función del tiempo de servicios prestados» -/
def holidayDays (daysServed daysInYear extra : Nat) : Nat := if daysInYear ≤ daysServed then 22 + min extra 4 else 22 * daysServed / daysInYear

/-- Holidays lost to illness or birth can be taken until eighteen months after the end of their year.
    [RDLEG:2015:5 art. 50] «siempre que no hayan transcurrido más de dieciocho meses a partir del final del año en que se hayan originado» -/
def postponedHolidayUntil (year : Nat) : Date := civilExpiry ⟨year, 12, 31⟩ (.months 18)

/-- Money instead of holidays only when the service ends for causes foreign to the will of the official.
    [RDLEG:2015:5 art. 50] «no puede ser sustituido por una cuantía económica» «No obstante lo anterior, en los casos de conclusión de la relación de servicios de los funcionarios públicos por causas ajenas a la voluntad de estos, tendrán derecho a solicitar el abono de una compensación económica por las vacaciones devengadas y no disfrutadas» After retirement for incapacity or death the money covers «hasta un máximo de dieciocho meses». -/
def holidayPaidInMoney (serviceEnded againstTheirWill : Bool) : Bool := serviceEnded && againstTheirWill

/-! ## *Excedencia* -/

/-- [RDLEG:2015:5 art. 89] «Excedencia voluntaria por interés particular.» «Excedencia voluntaria por agrupación familiar.» «Excedencia por cuidado de familiares.» «Excedencia por razón de violencia de género o de violencia sexual.» -/
inductive LongLeave where
  | privateInterest (yearsOfServiceJustBefore : Nat) (serviceNeedsAllow underDiscipline : Bool)
  | familyReunion (spouseHoldsPermanentPublicPostElsewhere : Bool)
  | care (personCounts : Bool) (yearsAsked : Nat)
  | violence
  deriving DecidableEq, Repr

/-- Whether the conditions of the article are met; only career officials have these situations. Leave for family reunion: [RDLEG:2015:5 art. 89] «Podrá concederse la excedencia voluntaria por agrupación familiar»: it is no strict right. `minimumYears`: five, or fewer by the statute of the administration.
    `personCounts`: a child, counted from birth or from the decision, or a relative in the official's charge: «hasta el segundo grado inclusive de consanguinidad o afinidad que por razones de edad, accidente, enfermedad o discapacidad no pueda valerse por sí mismo y no desempeñe actividad retribuida».
    [RDLEG:2015:5 art. 89] «durante un periodo mínimo de cinco años inmediatamente anteriores» «No obstante, las leyes de Función Pública que se dicten en desarrollo del presente Estatuto podrán establecer una duración menor del periodo de prestación de servicios exigido» «quedará subordinada a las necesidades del servicio debidamente motivadas. No podrá declararse cuando al funcionario público se le instruya expediente disciplinario.»
    «cuyo cónyuge resida en otra localidad por haber obtenido y estar desempeñando un puesto de trabajo de carácter definitivo como funcionario de carrera o como laboral fijo» «de duración no superior a tres años para atender al cuidado de cada hijo» «sin tener que haber prestado un tiempo mínimo de servicios previos» -/
def LongLeave.available (l : LongLeave) (minimumYears : Nat) : Bool :=
  match l with
  | .privateInterest y ok d => decide (min minimumYears 5 ≤ y) && ok && !d
  | .familyReunion s => s
  | .care ok y => ok && decide (y ≤ 3)
  | .violence => true

inductive Reservation where
  | ownPost | postInSameTownSamePay | none
  deriving DecidableEq, Repr

/-- What is kept after `months` of leave. `extendedByCourt`: months added in steps of three because the court proceedings demand it, up to eighteen.
    [RDLEG:2015:5 art. 89] «El puesto de trabajo desempeñado se reservará, al menos, durante dos años. Transcurrido este periodo, dicha reserva lo será a un puesto en la misma localidad y de igual retribución.» «Durante los seis primeros meses tendrán derecho a la reserva del puesto de trabajo que desempeñarán» «se podrá prorrogar este periodo por tres meses, con un máximo de dieciocho» -/
def LongLeave.reservation (l : LongLeave) (months extendedByCourt : Nat) : Reservation :=
  match l with
  | .care _ _ => if months ≤ 24 then .ownPost else if months ≤ 36 then .postInSameTownSamePay else .none
  | .violence => if months ≤ min 18 (6 + extendedByCourt) then .ownPost else .none
  | .privateInterest _ _ _ | .familyReunion _ => .none

/-- Whether the time counts for seniority and pensions. [RDLEG:2015:5 art. 89] «ni les será computable el tiempo que permanezcan en tal situación» «será computable a efectos de trienios, carrera y derechos en el régimen de Seguridad Social» -/
def LongLeave.countsForSeniority (l : LongLeave) (months extendedByCourt : Nat) : Bool := l.reservation months extendedByCourt != .none

theorem private_leave_keeps_nothing (y m e : Nat) (a b : Bool) : (LongLeave.privateInterest y a b).reservation m e = .none := rfl

/-! ## Discipline -/

inductive Fault where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

inductive Sanction where
  | separation            -- officials; for interim ones the appointment is revoked
  | dismissal             -- labour staff
  | suspension (months : Nat)
  | transfer | demerit | warning
  deriving DecidableEq, Repr

/-- [RDLEG:2015:5 art. 96] «Separación del servicio de los funcionarios, que en el caso de los funcionarios interinos comportará la revocación de su nombramiento, y que sólo podrá sancionar la comisión de faltas muy graves.» «Despido disciplinario del personal laboral, que sólo podrá sancionar la comisión de faltas muy graves» «con una duración máxima de 6 años»
    «Cualquier otra que se establezca por ley.» Which of the others fits which fault is left to the statutes of each administration and to collective agreements: [RDLEG:2015:5 art. 95] «Las faltas graves serán establecidas por ley de las Cortes Generales o de la asamblea legislativa de la correspondiente comunidad autónoma o por los convenios colectivos en el caso de personal laboral» [RDLEG:2015:5 art. 93] «quedan sujetos al régimen disciplinario establecido en el presente título» -/
def Sanction.permitted (s : Sanction) (st : Status) (f : Fault) : Bool :=
  match s with
  | .separation => st != .labour && f == .verySerious
  | .dismissal => st == .labour && f == .verySerious
  | .suspension m => decide (m ≤ 72)
  | .transfer | .demerit | .warning => true

/-- Open disobedience is very serious unless the order itself clearly breaks the law. [RDLEG:2015:5 art. 95] «La desobediencia abierta a las órdenes o instrucciones de un superior, salvo que constituyan infracción manifiesta del Ordenamiento jurídico.» «El abandono del servicio, así como no hacerse cargo voluntariamente de las tareas o funciones que tienen encomendadas.» -/
def disobedienceVerySerious (openDisobedience : Bool) (manifestlyUnlawfulOrder : Finding) : Option Bool :=
  if openDisobedience then manifestlyUnlawfulOrder.decide false true else some false

/-- What follows when the disciplinary dismissal of labour staff is held unfair. Fixed staff go back: the employer cannot choose the indemnity. `none`: for the others labour law decides.
    [RDLEG:2015:5 art. 96] «Procederá la readmisión del personal laboral fijo cuando sea declarado improcedente el despido acordado como consecuencia de la incoación de un expediente disciplinario por la comisión de una falta muy grave.» [RDLEG:2015:5 art. 93] «se regirá, en lo no previsto en el presente título, por la legislación laboral» -/
def readmittedAfterUnfairDismissal (fixed : Bool) : Option Bool := if fixed then some true else none

/-- Limitation in months: of the fault, from its commission (from its end if continued); of the sanction, from the day it became final.
    [RDLEG:2015:5 art. 97] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses; las sanciones impuestas por faltas muy graves prescribirán a los tres años, las impuestas por faltas graves a los dos años y las impuestas por faltas leves al año.» «desde el cese de su comisión cuando se trate de faltas continuadas» -/
def Fault.limitationMonths : Fault → Nat
  | .minor => 6 | .serious => 24 | .verySerious => 36

def Fault.sanctionLimitationMonths : Fault → Nat
  | .minor => 12 | .serious => 24 | .verySerious => 36

def Fault.timeBarred (f : Fault) (committedOrEnded today : Date) : Bool := decide (civilExpiry committedOrEnded (.months f.limitationMonths) < today)

theorem sanction_never_shorter (f : Fault) : f.limitationMonths ≤ f.sanctionLimitationMonths := by cases f <;> decide

/-- A sanction needs proceedings. [RDLEG:2015:5 art. 98] «No podrá imponerse sanción por la comisión de faltas muy graves o graves sino mediante el procedimiento previamente establecido.» «por procedimiento sumario con audiencia al interesado» «encomendándose a órganos distintos» -/
def sanctionValid (f : Fault) (fullProceedings separateOrgans heard : Bool) : Bool :=
  match f with
  | .minor => heard
  | .serious | .verySerious => fullProceedings && separateOrgans && heard

inductive SuspensionBasis where
  | disciplinaryFile (monthsLostByTheOfficial : Nat)
  | courtProceedings (prisonOrOtherMeasure : Bool)     -- the court's measure makes the work impossible
  deriving DecidableEq, Repr

/-- Whether a provisional suspension may still last after `months`. Reading adopted: months lost through the official are added to the six.
    [RDLEG:2015:5 art. 98] «no podrá exceder de 6 meses, salvo en caso de paralización del procedimiento imputable al interesado» «se mantendrá por el tiempo a que se extienda la prisión provisional u otras medidas decretadas por el juez que determinen la imposibilidad de desempeñar el puesto de trabajo» -/
def SuspensionBasis.mayLast (b : SuspensionBasis) (months : Nat) : Bool :=
  match b with
  | .disciplinaryFile lost => decide (months ≤ 6 + lost)
  | .courtProceedings measure => measure

inductive SuspensionKind where
  | final | provisionalInDisciplinaryFile | provisionalInCourtProceedings
  deriving DecidableEq, Repr

/-- A suspension of more than six months costs the post; only the provisional one in court proceedings never does.
    Reading adopted: the general words of article 90 reach the provisional suspension of a disciplinary file that lasts longer through the official, since article 98 spares the other kind alone.
    [RDLEG:2015:5 art. 90] «La suspensión determinará la pérdida del puesto de trabajo cuando exceda de seis meses.» «La suspensión firme por sanción disciplinaria no podrá exceder de seis años.» [RDLEG:2015:5 art. 98] «En este caso, si la suspensión provisional excediera de seis meses no supondrá pérdida del puesto de trabajo.» -/
def losesPost (k : SuspensionKind) (months : Nat) : Bool := k != .provisionalInCourtProceedings && decide (6 < months)

/-- Seven months cost the post in a file delayed by the official, not in custody awaiting trial. -/
example : losesPost .provisionalInDisciplinaryFile 7 = true ∧ losesPost .provisionalInCourtProceedings 30 = false ∧ losesPost .final 6 = false := by decide

/-- Settlement of pay at the end. Basic pay is received meanwhile; it goes back if the suspension becomes final, otherwise the administration pays the difference to full pay.
    [RDLEG:2015:5 art. 98] «tendrá derecho a percibir durante la suspensión las retribuciones básicas y, en su caso, las prestaciones familiares por hijo a cargo» «Cuando la suspensión provisional se eleve a definitiva, el funcionario deberá devolver lo percibido durante el tiempo de duración de aquélla.» «la diferencia entre los haberes realmente percibidos y los que hubiera debido percibir»
    «El tiempo de permanencia en suspensión provisional será de abono para el cumplimiento de la suspensión firme.» First figure: owed by the official; second: owed by the administration. -/
def settlement (confirmed : Bool) (received fullPay : NatCents) : NatCents × NatCents :=
  if confirmed then (received, 0) else (0, fullPay - received)

/-- Time still to serve. -/
def suspensionLeft (sanctionMonths provisionalMonths : Nat) : Nat := sanctionMonths - provisionalMonths

/-- Without a sanction the official ends with full pay. -/
theorem acquitted_gets_full_pay (r f : Nat) (h : r ≤ f) : r + (settlement false r f).2 = f := by
  show r + (f - r) = f; omega

/-- The criminal court goes first: well-founded signs of a crime stop the file, and the facts a final judgment holds proven bind the administration.
    [RDLEG:2015:5 art. 94] «se suspenderá su tramitación poniéndolo en conocimiento del Ministerio Fiscal» «Los hechos declarados probados por resoluciones judiciales firmes vinculan a la Administración.» -/
def fileStops (signsOfCrime : Finding) : Option Bool := signsOfCrime.decide true false

/-- Minor fault of 10 January 2026: it can be pursued until 10 July 2026. -/
example : Fault.timeBarred .minor ⟨2026, 1, 10⟩ ⟨2026, 7, 10⟩ = false ∧ Fault.timeBarred .minor ⟨2026, 1, 10⟩ ⟨2026, 7, 11⟩ = true := by decide

end SpanishLaw.Public.CivilService
