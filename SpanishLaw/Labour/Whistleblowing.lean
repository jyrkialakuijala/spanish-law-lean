import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Protection of persons who report breaches

Act 2/2023: who must keep an internal reporting system (*sistema interno de información*), what its procedure must contain, time limits, data, who is protected against what, and fines; and the internal channels of the financial sector, which have rules of their own.

COVERS L:2023:2 2-13, 15-18, 20, 25-28, 30-33, 35, 36, 38-41, 61-68, dt-2
COVERS L:2014:10 116, 119, 122
COVERS L:2023:6 181
COVERS L:2003:35 48-bis
COVERS L:2010:10 26-bis
LEFT OUT L:2023:2 2: professional secrets, and which breaches of Union law the annex of the Directive lists
LEFT OUT L:2023:2 5, 6, 7, 11, 13: systems of public bodies and groups, recording of oral reports (`Labour/OralReportsAndSupervisors`), joint responsibility for data
LEFT OUT L:2023:2 14, 19, 21-24, 29, 34, 37, 42-60: shared systems of the public sector, inquiry by the Authority, the Authority itself, support
LEFT OUT L:2023:2 16, 17, 18, 20: proceedings before the Authority, but for their time limits
LEFT OUT L:2023:2 25, 30, 31, 32: what the authorities publish, legal bases under the Regulation, rights of the persons concerned
LEFT OUT L:2023:2 27: what a public disclosure is
LEFT OUT L:2023:2 38: special rules on safety at work and of labour law, beside this act
LEFT OUT L:2023:2 39, 41, 61, 62, 66, 67: competence, grading of fines, discipline beside the fine
LEFT OUT L:2023:2 dt-2: external channels
LEFT OUT L:2014:10 119, 122: proceedings before the Banco de España (`Labour/OralReportsAndSupervisors`)
LEFT OUT L:2010:10 26-bis: smaller obliged persons that a regulation exempts; reports of suspicious operations
-/

namespace SpanishLaw.Labour.Whistleblowing

open SpanishLaw.Core

/-! ## Who must have a system -/

inductive Body where
  | privateEmployer (workers : Nat)
  /-- a legal person under the EU acts on financial services, money laundering, transport safety or environment -/
  | companyInRegulatedField
  | partyUnionOrFoundation (publicFunds : Bool) (workers : Nat)
  | publicSector
  deriving DecidableEq, Repr

/-- A person or company of fifty workers; in the regulated fields every legal person, whose system follows the rules of the field first and this act for the rest.
    [L:2023:2 art. 10] «Las personas físicas o jurídicas del sector privado que tengan contratados cincuenta o más trabajadores.» «deberán disponer de un Sistema interno de información que se regulará por su normativa específica con independencia del número de trabajadores con que cuenten. En estos casos, esta ley será de aplicación en lo no regulado por su normativa específica.»
    «Los partidos políticos, los sindicatos, las organizaciones empresariales y las fundaciones creadas por unos y otros, siempre que reciban o gestionen fondos públicos.»
    [L:2023:2 art. 13] «Todas las entidades que integran el sector público estarán obligadas a disponer de un Sistema interno de información» -/
def Body.mustHaveSystem : Body → Bool
  | .privateEmployer w => decide (50 ≤ w)
  | .companyInRegulatedField => true
  | .partyUnionOrFoundation f w => f || decide (50 ≤ w)
  | .publicSector => true

/-- Hiring never frees from the duty. -/
theorem duty_grows_with_workers (a b : Nat) (h : a ≤ b) (d : (Body.privateEmployer a).mustHaveSystem = true) : (Body.privateEmployer b).mustHaveSystem = true := by
  simp only [Body.mustHaveSystem, decide_eq_true_eq] at *; omega

/-- A system set up without a duty has to meet the same requirements.
    [L:2023:2 art. 10] «podrán establecer su propio Sistema interno de información, que deberá cumplir, en todo caso, los requisitos previstos en esta ley» -/
def requirementsApply (b : Body) (hasSystem : Bool) : Bool := hasSystem || b.mustHaveSystem

/-- One system for several: a group of companies, or legal persons of 50 to 249 workers each.
    [L:2023:2 art. 11] «el Sistema interno de información podrá ser uno para todo el grupo»
    [L:2023:2 art. 12] «Las personas jurídicas en el sector privado que tengan entre cincuenta y doscientos cuarenta y nueve trabajadores y que así lo decidan, podrán compartir entre sí el Sistema interno de información» -/
def mayShare (sameGroup allLegalPersons : Bool) (workersOfEach : List Nat) : Bool :=
  sameGroup || (allLegalPersons && workersOfEach.all fun n => decide (50 ≤ n) && decide (n ≤ 249))

/-- Last day for the first setting up. The longer time is for legal persons of the private sector with 249 workers or fewer and for towns of fewer than ten thousand inhabitants; an individual employer does not have it.
    [L:2023:2 art. dt-2] «en el plazo máximo de tres meses a partir de la entrada en vigor de esta ley» «en el caso de las entidades jurídicas del sector privado con doscientos cuarenta y nueve trabajadores o menos, así como de los municipios de menos de diez mil habitantes, el plazo previsto en el párrafo anterior se extenderá hasta el 1 de diciembre de 2023» -/
def firstDue (smallLegalPersonOrTown : Bool) : Date := if smallLegalPersonOrTown then ⟨2023, 12, 1⟩ else (⟨2023, 3, 13⟩ : Date).addMonths 3

/-! ## What the system and its procedure must contain -/

inductive Requirement where
  /-- Set up, and its procedure approved, by the body of administration or government. -/
  | setUpByTheBoard
  /-- The legal representatives of the workers were consulted before, or there are none. -/
  | representativesConsulted
  | allChannelsInOneSystem
  | personResponsible
  | responsibleTakesNoInstructions
  | policyMadeKnown
  | writtenOrOral
  | anonymousReportsTaken
  | externalChannelsTold
  | contactKeptWithReporter
  | personConcernedToldAndHeard
  | presumptionOfInnocence
  /-- Reports that reach the wrong person stay secret and go at once to the person responsible. -/
  | strayReportsPassedOn
  | crimesToProsecutor
  | confidentiality
  | dataProtection
  | registerKept
  /-- Clear information; on the home page, in a section of its own, if there is a web site. -/
  | informationEasyToFind
  | meetingWithinSevenDays
  | receiptWithinSevenDays
  | answerWithinThreeMonths
  | extensionOnlyComplexThreeMonths
  deriving DecidableEq, Repr

/-- An internal rule: the requirements that need no number, and the four numbers. `meetingDays`, `extensionMonths`: `none` if the rule gives no meeting, or no extension. -/
structure System where
  has : Requirement → Bool
  meetingDays : Option Nat
  /-- calendar days -/
  receiptDays : Nat
  answerMonths : Nat
  extensionMonths : Option Nat
  extensionOnlyIfComplex : Bool

/-- [L:2023:2 art. 5] «El órgano de administración u órgano de gobierno de cada entidad u organismo obligado por esta ley será el responsable de la implantación del Sistema interno de información, previa consulta con la representación legal de las personas trabajadoras» «Integrar los distintos canales internos de información» «Contar con un responsable del sistema»
    «que sea debidamente publicitada en el seno de la entidad u organismo» «de modo que se garantice la confidencialidad de la identidad del informante y de cualquier tercero mencionado en la comunicación»
    [L:2023:2 art. 7] «por escrito o verbalmente, o de las dos formas» «A solicitud del informante, también podrá presentarse mediante una reunión presencial dentro del plazo máximo de siete días.» «permitirán incluso la presentación y posterior tramitación de comunicaciones anónimas» «se les informará, de forma clara y accesible, sobre los canales externos de información»
    [L:2023:2 art. 8] «de forma independiente y autónoma respecto del resto de los órganos de la entidad u organismo, no podrá recibir instrucciones de ningún tipo en su ejercicio»
    [L:2023:2 art. 9] «aprobará el procedimiento de gestión de informaciones» «en el plazo de siete días naturales siguientes a su recepción, salvo que ello pueda poner en peligro la confidencialidad de la comunicación» «no podrá ser superior a tres meses» «salvo casos de especial complejidad que requieran una ampliación del plazo, en cuyo caso, este podrá extenderse hasta un máximo de otros
    tres meses adicionales» «Previsión de la posibilidad de mantener la comunicación con el informante» «a que se le informe de las acciones u omisiones que se le atribuyen, y a ser oída en cualquier momento» «la obligación del receptor de la comunicación de remitirla inmediatamente al Responsable del Sistema» «presunción de inocencia» «protección de datos personales» «Remisión de la
    información al Ministerio Fiscal con carácter inmediato cuando los hechos pudieran ser indiciariamente constitutivos de delito.»
    [L:2023:2 art. 25] «En caso de contar con una página web, dicha información deberá constar en la página de inicio, en una sección separada y fácilmente identificable.»
    [L:2023:2 art. 26] «deberán contar con un libro-registro de las informaciones recibidas y de las investigaciones internas» -/
def System.meets (s : System) : Requirement → Bool
  | .meetingWithinSevenDays => match s.meetingDays with | some d => decide (d ≤ 7) | none => false
  | .receiptWithinSevenDays => decide (s.receiptDays ≤ 7)
  | .answerWithinThreeMonths => decide (s.answerMonths ≤ 3)
  | .extensionOnlyComplexThreeMonths => match s.extensionMonths with | some m => decide (m ≤ 3) && s.extensionOnlyIfComplex | none => true
  | r => s.has r

def Requirement.all : List Requirement :=
  [.setUpByTheBoard, .representativesConsulted, .allChannelsInOneSystem, .personResponsible, .responsibleTakesNoInstructions, .policyMadeKnown, .writtenOrOral, .anonymousReportsTaken, .externalChannelsTold, .contactKeptWithReporter, .personConcernedToldAndHeard,
   .presumptionOfInnocence, .strayReportsPassedOn, .crimesToProsecutor, .confidentiality, .dataProtection, .registerKept, .informationEasyToFind, .meetingWithinSevenDays, .receiptWithinSevenDays, .answerWithinThreeMonths, .extensionOnlyComplexThreeMonths]

/-- What is wrong with an internal rule. In a regulated field a special rule can say otherwise (art. 10). -/
def System.missing (s : System) : List Requirement := Requirement.all.filter fun r => !s.meets r
def System.lawful (s : System) : Bool := Requirement.all.all s.meets

/-- One requirement not met is enough. -/
theorem one_gap_is_enough (s : System) (r : Requirement) (h : s.meets r = false) : s.lawful = false := by
  simp only [System.lawful, List.all_eq_false]
  exact ⟨r, by cases r <;> decide, by simp [h]⟩

/-- A rule that throws anonymous reports away is not lawful, whatever else it says. -/
theorem anonymous_reports_must_be_taken (s : System) (h : s.has .anonymousReportsTaken = false) : s.lawful = false := one_gap_is_enough s .anonymousReportsTaken h

/-- Who can be the person responsible in the private sector: a manager independent of the board (the compliance officer, for one); beside another post only if the size or the activity does not justify more, conflicts being avoided. A collegiate body must hand the running to one of its members.
    [L:2023:2 art. 8] «será un directivo de la entidad, que ejercerá su cargo con independencia del órgano de administración o de gobierno de la misma» «Cuando la naturaleza o la dimensión de las actividades de la entidad no justifiquen o permitan la existencia de un directivo Responsable del Sistema, será posible el desempeño ordinario de las funciones del puesto o cargo con las de Responsable del Sistema,
    tratando en todo caso de evitar posibles situaciones de conflicto de interés» «este deberá delegar en uno de sus miembros las facultades de gestión» -/
def mayBeResponsible (naturalPersonOrBodyThatDelegates independentManager sizeAllowsNone conflictAvoided : Bool) : Bool :=
  naturalPersonOrBodyThatDelegates && (independentManager || (sizeAllowsNone && conflictAvoided))

/-- Appointment and removal are told to the authority, a removal with its reasons.
    [L:2023:2 art. 8] «en el plazo de los diez días hábiles siguientes, especificando, en el caso de su cese, las razones que han justificado el mismo» -/
def appointmentNoticeBy (p : Place) (event : Date) : Date := adminDaysExpiry p event 10

/-- Giving the reception of reports to an outside provider. Territorial administrations only if their own means do not suffice. `none`: private body that gives away more than the reception, of which the act does not speak.
    [L:2023:2 art. 6] «se considera gestión del Sistema la recepción de informaciones» «garantías adecuadas de respeto de la independencia, la confidencialidad, la protección de datos y el secreto de las comunicaciones» «ni una atribución de la responsabilidad sobre el mismo en persona distinta del Responsable del Sistema» «tendrá la consideración de encargado del tratamiento»
    [L:2023:2 art. 15] «solo podrá acordarse en aquellos casos en que se acredite insuficiencia de medios propios» «Esta gestión comprenderá únicamente el procedimiento para la recepción de las informaciones» -/
def outsourcingAllowed (territorialAdministration ownMeansInsufficient onlyReception guarantees responsibilityStaysInside processorContract : Bool) : Option Bool :=
  if !(guarantees && responsibilityStaysInside && processorContract) then some false
  else if territorialAdministration then some (ownMeansInsufficient && onlyReception)
  else if onlyReception then some true else none

/-! ## Financial sector -/

inductive FinancialFirm where
  | creditInstitution | investmentFirm | fundManager
  /-- under the act on money laundering, unless a regulation exempts it for its size -/
  | obligedPerson
  deriving DecidableEq, Repr

/-- What the act of the field asks of the internal channel, whatever the number of workers. For the rest, Act 2/2023 (art. 10).
    [L:2014:10 art. 116] «a través de un canal independiente, específico y autónomo» «garantizar la confidencialidad tanto de la persona que informa de las infracciones como de las personas físicas presuntamente responsables»
    [L:2023:6 art. 181] «a través de un canal específico, independiente y autónomo»
    [L:2003:35 art. 48-bis] «a través de un canal independiente, específico y autónomo»
    [L:2010:10 art. 26-bis] «incluso anónimamente» «Estos procedimientos podrán integrarse en los sistemas que hubiera podido establecer el sujeto obligado» «sean protegidos frente a represalias, discriminaciones y cualquier otro tipo de trato injusto» -/
def FinancialFirm.channelGood (separateIndependentChannel confidentialForBoth protectedAgainstReprisal takesAnonymous : Bool) : FinancialFirm → Bool
  | .obligedPerson => protectedAgainstReprisal && takesAnonymous
  | _ => separateIndependentChannel && confidentialForBoth && protectedAgainstReprisal

/-- An employee who tells the Banco de España of a breach of the rules on banking supervision breaks no secrecy clause and owes the bank nothing, even if he had agreed to tell the bank first. Such a report must bear his name.
    [L:2014:10 art. 122] «No constituirá violación o incumplimiento de las restricciones sobre divulgación de información impuestas por vía contractual» «No generará ningún derecho de compensación o indemnización a favor de la empresa a la que presta servicios la persona comunicante o de un tercero, aun cuando se hubiera pactado la obligación de comunicación previa a dicha empresa»
    [L:2014:10 art. 119] «cualquier vía que permita la constancia fehaciente de la identidad del comunicante» -/
def bankMayClaimForReportToSupervisor (_agreedToTellTheBankFirst : Bool) : Bool := false

/-! ## Time limits -/

/-- Internal channel: receipt in seven calendar days, unless it endangers the secrecy; answer in three months from arrival or, if no receipt was sent, from the end of the seven days; three months more only for a specially complex case.
    [L:2023:2 art. 9] «en el plazo de siete días naturales siguientes a su recepción, salvo que ello pueda poner en peligro la confidencialidad de la comunicación» «no podrá ser superior a tres meses a contar desde la recepción de la comunicación o, si no se remitió un acuse
    de recibo al informante, a tres meses a partir del vencimiento del plazo de siete días después de efectuarse la comunicación, salvo casos de especial complejidad que requieran una ampliación del plazo, en cuyo caso, este podrá extenderse hasta un máximo de otros tres meses
    adicionales» -/
def receiptDue (received : Date) : Date := civilExpiry received (.days 7)

def answerDue (received : Date) (receiptSent speciallyComplex : Bool) : Date :=
  civilExpiry (if receiptSent then received else receiptDue received) (.months (if speciallyComplex then 6 else 3))

/-- FINDING: a firm that sends no receipt has a week more to answer than one that does, also when nothing excused it from sending one. -/
theorem no_receipt_gives_time :
    answerDue ⟨2026, 2, 2⟩ true false = ⟨2026, 5, 2⟩ ∧ answerDue ⟨2026, 2, 2⟩ false false = ⟨2026, 5, 9⟩ := by decide

/-- External channel, the Authority: receipt in five working days, admission in ten (told in five more), answer in three months from registration, with no extension.
    [L:2023:2 art. 17] «en un plazo no superior a cinco días hábiles desde dicha recepción se procederá a acusar recibo de la misma, a menos que el informante expresamente haya renunciado»
    [L:2023:2 art. 18] «en un plazo que no podrá ser superior a diez días hábiles desde la fecha de entrada en el registro de la información»
    [L:2023:2 art. 20] «no podrá ser superior a tres meses desde la entrada en registro de la información» -/
def externalReceiptDue (p : Place) (received : Date) : Date := adminDaysExpiry p received 5
def externalAdmissionDue (p : Place) (registered : Date) : Date := adminDaysExpiry p registered 10
def externalAnswerDue (p : Place) (registered : Date) : Date := adminExpiry p registered (.months 3)

/-! ## Data and identity -/

/-- What happens to the data of a report. -/
inductive Storage where
  | keep | erase
  /-- kept without anything personal, as a trace that the system works -/
  | onlyAnonymousTrace
  deriving DecidableEq, Repr

/-- Three months without an inquiry: erased, but for a trace without names. Proved false: erased at once, unless the falsehood may be a crime. After ten years nothing personal. Data that are not needed, on matters outside the act or of the special categories go at once and are not entered here.
    [L:2023:2 art. 32] «transcurridos tres meses desde la recepción de la comunicación sin que se hubiesen iniciado actuaciones de investigación, deberá procederse a su supresión, salvo que la finalidad de la conservación sea dejar evidencia del funcionamiento del sistema. Las comunicaciones a las que no se haya dado curso solamente podrán constar de forma anonimizada»
    «deberá procederse a su inmediata supresión desde el momento en que se tenga constancia de dicha circunstancia, salvo que dicha falta de veracidad pueda constituir un ilícito penal» «Si la información recibida contuviera datos personales incluidos dentro de las categorías especiales de datos, se procederá a su inmediata supresión»
    [L:2023:2 art. 26] «En ningún caso podrán conservarse los datos por un período superior a diez años.» Reading adopted: the ten years count from the arrival; the text does not name their first day. Before them the data may be kept only as long as necessary. -/
def storage (received today : Date) (inquiryBegun provedFalse falsehoodMayBeCrime asTraceOfTheSystem : Bool) : Storage :=
  if received.addYears 10 < today then .erase
  else if provedFalse then (if falsehoodMayBeCrime then .keep else .erase)
  else if inquiryBegun || decide (today ≤ received.addMonths 3) then .keep
  else if asTraceOfTheSystem then .onlyAnonymousTrace else .erase

theorem ten_years_is_the_end (r t : Date) (i f c s : Bool) (h : r.addYears 10 < t) : storage r t i f c s = .erase := by simp [storage, h]

/-- Who can see the data in the system.
    [L:2023:2 art. 32] «El Responsable del Sistema y a quien lo gestione directamente.» «solo cuando pudiera proceder la adopción de medidas disciplinarias contra un trabajador» «si procediera la adopción de medidas legales en relación con los hechos relatados en la comunicación» «Los encargados del tratamiento que eventualmente se designen.» «El delegado de protección de datos.»
    «Será lícito el tratamiento de los datos por otras personas, o incluso su comunicación a terceros, cuando resulte necesario para la adopción de medidas correctoras en la entidad o la tramitación de los procedimientos sancionadores o penales» -/
inductive Reader where
  | responsibleOrManager | humanResources | legalDepartment | processor | dataProtectionDelegate
  /-- direct superior, board, works council -/
  | anybodyElse
  deriving DecidableEq, Repr
def Reader.mayRead (disciplineAgainstWorker legalMeasures neededForCorrectionOrProceedings : Bool) (r : Reader) : Bool :=
  neededForCorrectionOrProceedings || match r with
    | .responsibleOrManager | .processor | .dataProtectionDelegate => true
    | .humanResources => disciplineAgainstWorker
    | .legalDepartment => legalMeasures
    | .anybodyElse => false

/-- The register of reports is open to a court alone, by a reasoned order in proceedings.
    [L:2023:2 art. 26] «Este registro no será público y únicamente a petición razonada de la Autoridad judicial competente, mediante auto, y en el marco de un procedimiento judicial» -/
def registerOpenTo (courtOrderInProceedings : Bool) : Bool := courtOrderInProceedings

/-- Identity of the reporter: only to these three, in an inquiry; he is told before, unless that endangers it. A client, the board or the person concerned never.
    [L:2023:2 art. 33] «solo podrá ser comunicada a la Autoridad judicial, al Ministerio Fiscal o a la autoridad administrativa competente en el marco de una investigación penal, disciplinaria o sancionadora» «se trasladará al informante antes de revelar su identidad, salvo que dicha información pudiera comprometer la investigación o el procedimiento judicial»
    [L:2023:2 art. 31] «La persona a la que se refieran los hechos relatados no será en ningún caso informada de la identidad del informante» -/
inductive Recipient where
  | judge | prosecutor | competentAuthority | personConcerned | management | client
  deriving DecidableEq, Repr
def Recipient.mayLearnIdentity (inInquiry : Bool) : Recipient → Bool
  | .judge | .prosecutor | .competentAuthority => inInquiry
  | _ => false

theorem person_concerned_never_learns (i : Bool) : Recipient.personConcerned.mayLearnIdentity i = false := rfl

/-! ## Who is protected -/

inductive Person where
  | employee | civilServant | selfEmployed | shareholderOrDirector | worksForContractorOrSupplier | formerWorker | volunteerOrTrainee
  /-- what he knows he learnt in the selection or in the talks before the contract -/
  | applicant
  | outsider
  deriving DecidableEq, Repr

/-- Who can be a protected reporter: he learnt it at work or in a profession.
    [L:2023:2 art. 3] «que hayan obtenido información sobre infracciones en un contexto laboral o profesional» «las personas que tengan la condición de empleados públicos o trabajadores por cuenta ajena; b) los autónomos; c) los accionistas, partícipes y personas pertenecientes al órgano de administración, dirección o supervisión de una empresa, incluidos los miembros no
    ejecutivos; d) cualquier persona que trabaje para o bajo la supervisión y la dirección de contratistas, subcontratistas y proveedores» «una relación laboral o estatutaria ya finalizada, voluntarios, becarios, trabajadores en periodos de formación» «cuya relación laboral todavía no
    haya comenzado, en los casos en que la información sobre infracciones haya sido obtenida durante el proceso de selección o de negociación precontractual» -/
def Person.canBeReporter : Person → Bool
  | .outsider => false
  | _ => true

/-- Who shares his protection without having reported.
    [L:2023:2 art. 3] «a los representantes legales de las personas trabajadoras en el ejercicio de sus funciones de asesoramiento y apoyo al informante» «asistan al mismo en el proceso» «que puedan sufrir represalias, como compañeros de trabajo o familiares del informante» «personas jurídicas, para las que trabaje o con las que mantenga cualquier otro tipo de relación en un contexto
    laboral o en las que ostente una participación significativa» -/
inductive AroundTheReporter where
  | supportingRepresentative | helperInTheFirm | colleagueOrRelativeAtRisk | firmOfHis
  | nobodyOfThese
  deriving DecidableEq, Repr
def AroundTheReporter.sharesProtection : AroundTheReporter → Bool
  | .nobodyOfThese => false
  | _ => true

/-- What may be reported.
    [L:2023:2 art. 2] «Cualesquiera acciones u omisiones que puedan constituir infracciones del Derecho de la Unión Europea siempre que:» «Entren dentro del ámbito de aplicación de los actos de la Unión Europea enumerados en el anexo» «Afecten a los intereses financieros de la Unión Europea» «Incidan en el mercado interior» «Acciones u omisiones que puedan ser constitutivas de infracción penal
    o administrativa grave o muy grave.» «no será de aplicación a las informaciones que afecten a la información clasificada»
    [L:2023:2 art. 7] «dichas comunicaciones y sus remitentes quedarán fuera del ámbito de protección dispensado por la misma» (other matters for which the channel is opened, such as the code of conduct) -/
inductive Subject where
  /-- listed in the annex, financial interests of the Union, or internal market -/
  | unionLawListed
  | unionLawOther | crime | veryGraveOffence | graveOffence | lightOffence | breachOfContractOrCode | classifiedInformation
  deriving DecidableEq, Repr
def Subject.covered : Subject → Bool
  | .unionLawListed | .crime | .veryGraveOffence | .graveOffence => true
  | _ => false

inductive Route where
  | internalChannel
  /-- the Authority or its regional counterpart, or a body of the European Union -/
  | externalChannel
  | press
  /-- to the public otherwise -/
  | publicDisclosure (triedInVain : Bool) (imminentDangerOrIrreversibleHarm : Bool) (externalChannelRiskyOrUseless : Bool)
  deriving DecidableEq, Repr

/-- The internal channel is preferred, but nobody loses protection by going to the Authority first: an internal rule that makes the internal channel compulsory limits the rights of this act. The public may be told only in the cases of art. 28; in vain means after both channels, or after the external one. For the press these cases need not be met.
    [L:2023:2 art. 4] «es el cauce preferente» «si el denunciante considera que no hay riesgo de represalia»
    [L:2023:2 art. 16] «ya sea directamente o previa comunicación a través del correspondiente canal interno»
    [L:2023:2 art. 28] «Que haya realizado la comunicación primero por canales internos y externos, o directamente por canales externos» «sin que se hayan tomado medidas apropiadas al respecto en el plazo establecido» «un peligro inminente o manifiesto para el interés público» «en caso de comunicación a través de canal externo de información, exista
    riesgo de represalias o haya pocas probabilidades de que se dé un tratamiento efectivo a la información» «no serán exigibles cuando la persona haya revelado información directamente a la prensa con arreglo al ejercicio de la libertad de expresión y de información veraz»
    [L:2023:2 art. 35] «Las personas que informen ante las instituciones, órganos u organismos pertinentes de la Unión Europea» «en las mismas condiciones que una persona que haya informado por canales externos» -/
def Route.proper : Route → Bool
  | .internalChannel | .externalChannel | .press => true
  | .publicDisclosure a b c => a || b || c

structure Report where
  by_ : Person
  subject : Subject
  route : Route
  /-- he had reasonable grounds to think it true, and covered by the act, when he reported -/
  reasonableGrounds : Finding
  /-- rejected by an internal channel, or by the Authority for one of the causes of art. 18.2.a -/
  rejected : Bool
  /-- a quarrel between persons, or a matter of the reporter and the persons concerned alone -/
  onlyPersonalConflict : Bool
  alreadyPublicOrRumour : Bool
  deriving DecidableEq, Repr

/-- `none` while the grounds are not assessed. An anonymous reporter found out later is protected in the same way. Reading adopted: the general conditions hold for the press too.
    [L:2023:2 art. 35] «tengan motivos razonables para pensar que la información referida es veraz en el momento de la comunicación o revelación, aun cuando no aporten pruebas concluyentes, y que la citada información entra dentro del ámbito de aplicación de esta ley» «Informaciones contenidas en comunicaciones que hayan sido inadmitidas por algún canal interno de
    información o por alguna de las causas previstas en el artículo 18.2.a).» «Informaciones vinculadas a reclamaciones sobre conflictos interpersonales o que afecten únicamente al informante y a las personas a las que se refiera la comunicación o revelación.» «Informaciones que ya estén completamente disponibles para el público o que constituyan meros rumores.» «de forma anónima pero que
    posteriormente hayan sido identificadas» -/
def Report.isProtected (r : Report) : Option Bool :=
  if r.by_.canBeReporter && r.subject.covered && r.route.proper && !r.rejected && !r.onlyPersonalConflict && !r.alreadyPublicOrRumour then r.reasonableGrounds.decide true false else some false

/-- Truth is not needed: what counts is what he could reasonably believe. The fields of a report hold no place for whether it was true. -/
theorem honest_mistake_protected : (Report.mk .employee .graveOffence .externalChannel .established false false false).isProtected = some true := by decide

/-- A breach of the code of conduct alone may be taken by the channel but is not protected. -/
theorem breach_of_code_unprotected (r : Report) (h : r.subject = .breachOfContractOrCode) : r.isProtected = some false := by simp [Report.isProtected, h, Subject.covered]

/-- FINDING: the firm's own channel can end the protection by rejecting the report: for the Authority art. 35 refers to the causes of art. 18, for an internal channel it names no cause, and no review of the rejection. -/
theorem rejection_by_the_firm_ends_protection (r : Report) (h : r.rejected = true) : r.isProtected = some false := by simp [Report.isProtected, h]

/-! ## Retaliation -/

/-- Measures that the act names as retaliation; the list is not closed.
    [L:2023:2 art. 36] «a título enunciativo» «Suspensión del contrato de trabajo, despido o extinción de la relación laboral o estatutaria, incluyendo la no renovación o la terminación anticipada de un contrato de trabajo temporal una vez superado el período de prueba, o terminación anticipada o anulación de contratos de bienes o servicios, imposición de cualquier medida disciplinaria, degradación o
    denegación de ascensos y cualquier otra modificación sustancial de las condiciones de trabajo y la no conversión de un contrato de trabajo temporal en uno indefinido, en caso de que el trabajador tuviera expectativas legítimas» «Evaluación o referencias negativas» «Inclusión en listas negras» «Denegación o anulación de una licencia o permiso.» «Denegación de formación.» «incluidas las amenazas de
    represalia y las tentativas de represalia» -/
inductive Measure where
  | suspensionOrDismissal | temporaryContractEndedOrNotRenewed | temporaryContractNotMadePermanent | supplyContractEnded | discipline | demotionOrNoPromotion | substantialChange
  | harassmentOrHarm | badReference | blacklist | leaveRefused | trainingRefused | otherUnfairTreatment | threat | attempt
  deriving DecidableEq, Repr

/-- Whether the act names the measure in the case at hand. Outside it the general definition of art. 36.2 still has to be weighed. -/
def Measure.named (trialPeriodOver legitimateExpectation : Bool) : Measure → Bool
  | .temporaryContractEndedOrNotRenewed => trialPeriodOver
  | .temporaryContractNotMadePermanent => legitimateExpectation
  | _ => true

/-- Presumed to be retaliation once the report and the harm are shown; the employer must prove duly justified reasons of another kind.
    [L:2023:2 art. 36] «Se prohíben expresamente los actos constitutivos de represalia» «salvo que estas medidas se llevaran a cabo dentro del ejercicio regular del poder de dirección al amparo de la legislación laboral o reguladora del estatuto del empleado público correspondiente, por circunstancias, hechos o infracciones acreditadas, y ajenas a la presentación de la comunicación»
    [L:2023:2 art. 38] «una vez que el informante haya demostrado razonablemente que ha comunicado o ha hecho una revelación pública de conformidad con esta ley y que ha sufrido un perjuicio, se presumirá que el perjuicio se produjo como represalia» «corresponderá a la persona que haya tomado la
    medida perjudicial probar que esa medida se basó en motivos debidamente justificados no vinculados a la comunicación o revelación pública» -/
def isRetaliation (reportProtected reportShown harmShown employerProvedOtherReason : Bool) : Bool := reportProtected && reportShown && harmShown && !employerProvedOtherReason

theorem silence_of_the_employer_loses : isRetaliation true true true false = true := rfl

/-- Administrative acts of retaliation are void by the act itself. For a private employer the act only forbids; that a forbidden act is void is then the general rule of the Civil Code, and for a dismissal the Workers' Statute.
    [L:2023:2 art. 36] «Los actos administrativos que tengan por objeto impedir o dificultar la presentación de comunicaciones y revelaciones, así como los que constituyan represalia o causen discriminación tras la presentación de aquellas al amparo de esta ley, serán nulos de pleno derecho»
    [CC art. 6] «Los actos contrarios a las normas imperativas y a las prohibitivas son nulos de pleno derecho, salvo que en ellas se establezca un efecto distinto para el caso de contravención.» -/
inductive Actor where
  | administration | privateEmployer
  deriving DecidableEq, Repr
def Actor.retaliationVoidByThisAct : Actor → Bool
  | .administration => true
  | .privateEmployer => false

/-- A clause, in a contract or a collective agreement, that limits the rights and guarantees of the act (to report to the firm first or only to it, to give up the channel, to pay a penalty) is not allowed: it is an infringement.
    [L:2023:2 art. 63] «Cualquier actuación que suponga una efectiva limitación de los derechos y garantías previstos en esta ley introducida a través de contratos o acuerdos a nivel individual o colectivo» -/
def clauseAllowed (limitsRightsOfTheAct : Bool) : Bool := !limitsRightsOfTheAct

/-- Whether a duty of secrecy, from the law or a contract, holds against the reporter: not if he had reasonable grounds to think the report necessary to reveal a breach. The same for the representatives of the workers with their duty of secrecy.
    [L:2023:2 art. 38] «hayan infringido ninguna restricción de revelación de información» «siempre que tuvieran motivos razonables para pensar que la comunicación o revelación pública de dicha información era necesaria para revelar una acción u omisión en virtud de esta ley» «se extiende a la comunicación de informaciones realizadas por los representantes de las personas trabajadoras, aunque se encuentren sometidas a
    obligaciones legales de sigilo» -/
def secrecyBindsReporter (reportProtected thoughtNecessary : Bool) : Bool := !(reportProtected && thoughtNecessary)

/-- Whether he can still be made liable. For having told: no, crimes apart. For how he got the information: only if getting it was a crime. For other acts that were not needed to reveal the breach: yes.
    [L:2023:2 art. 38] «no incurrirán en responsabilidad de ningún tipo en relación con dicha comunicación o revelación pública» «Esta medida no afectará a las responsabilidades de carácter penal.» «siempre que dicha adquisición o acceso no constituya un delito» «que no sean necesarios para revelar una infracción en virtud de esta ley será exigible conforme a la normativa aplicable» -/
inductive For where
  | telling (criminalLiability : Bool)
  | access (accessWasCrime : Bool)
  | actNotNeeded
  deriving DecidableEq, Repr
def For.mayBeLiable (reportProtected thoughtNecessary : Bool) : For → Bool
  | .telling c => !(reportProtected && thoughtNecessary) || c
  | .access c => !reportProtected || c
  | .actNotNeeded => true

/-- Two years, and longer only if the authority extends it.
    [L:2023:2 art. 36] «una vez transcurrido el plazo de dos años, podrá solicitar la protección de la autoridad competente que, excepcionalmente y de forma justificada, podrá extender el período de protección» The act does not say from when the two years run; `start` is an input. -/
def withinPeriod (start today : Date) (extendedTo : Option Date) : Bool := decide (today ≤ start.addYears 2) || match extendedTo with | some e => decide (today ≤ e) | none => false

/-- Somebody who took part in an administrative offence and reports it: the authority may, but need not, spare him the sanction if all this holds; with less it may lower it. Not for competition law.
    [L:2023:2 art. 40] «con anterioridad a que hubiera sido notificada la incoación del procedimiento de investigación o sancionador» «podrá eximirle del cumplimiento de la sanción administrativa» «Haber cesado en la comisión de la infracción en el momento de presentación de la comunicación o revelación e identificado, en su caso, al resto de las personas» «Haber cooperado plena, continua y
    diligentemente» «Haber facilitado información veraz y relevante» «Haber procedido a la reparación del daño causado que le sea imputable.» «no será de aplicación a las infracciones establecidas en la Ley 15/2007» -/
def mayBeSpared (beforeNotice ceasedAndNamedOthers cooperated truthful repaired competitionLaw : Bool) : Bool :=
  beforeNotice && ceasedAndNamedOthers && cooperated && truthful && repaired && !competitionLaw

/-! ## Infringements and fines -/

inductive Class where
  | light | grave | veryGrave
  deriving DecidableEq, Repr

inductive Breach where
  | clauseOrActObstructing | retaliation
  /-- also a mere attempt to find out who the anonymous reporter is, and any breach of the duty of secrecy -/
  | identityOrSecrecyBroken
  /-- none, or one that does not meet the requirements -/
  | noSystem
  | knowinglyFalseReport
  | noConfidentialityMeasures
  | lateOrIncompleteReply | noCooperation | anyOther
  deriving DecidableEq, Repr

/-- [L:2023:2 art. 63] «Tendrán la consideración de infracciones muy graves las siguientes acciones u omisiones dolosas» «introducida a través de contratos o acuerdos a nivel individual o colectivo» «La adopción de cualquier represalia» «cualquier acción u omisión tendente a revelar la identidad del informante cuando este haya optado por el anonimato, aunque no se llegue a producir la efectiva
    revelación de la misma» «Vulnerar el deber de mantener secreto» «Comunicar o revelar públicamente información a sabiendas de su falsedad.» «Incumplimiento de la obligación de disponer de un Sistema interno de información en los términos exigidos en esta ley.» «Incumplimiento de la obligación de adoptar las medidas para garantizar la confidencialidad y secreto de las informaciones.» «fuera del plazo
    concedido para ello» «Incumplimiento de la obligación de colaboración con la investigación de informaciones.» «Cualquier incumplimiento de las obligaciones previstas en esta ley que no esté tipificado como infracción muy grave o grave.»
    `none`: a false report that is not knowing is no infringement named; for retaliation without intent the text does not say whether it is grave (a limitation of the guarantees) or light (any other breach). -/
def Breach.classify (withIntent : Bool) : Breach → Option Class
  | .clauseOrActObstructing | .identityOrSecrecyBroken => some (if withIntent then .veryGrave else .grave)
  | .noSystem => some (if withIntent then .veryGrave else .light)
  | .retaliation | .knowinglyFalseReport => if withIntent then some .veryGrave else none
  | .noConfidentialityMeasures => some .grave
  | .lateOrIncompleteReply | .noCooperation | .anyOther => some .light

/-- FINDING: the lack of a system jumps two degrees. Obstruction and broken secrecy are very grave with intent and grave without. For the lack of a system no grave infringement is written, so that by the letter neglect falls to the clause for all other breaches: light, at most 100,000 euros instead of at least 600,001. -/
theorem neglect_is_cheap : Breach.noSystem.classify true = some .veryGrave ∧ Breach.noSystem.classify false = some .light ∧ Breach.clauseOrActObstructing.classify false = some .grave := by decide

/-- Repetition, with two final sanctions in the two years before: a grave one done with intent becomes very grave after two grave or very grave ones, a light one grave after two of any kind.
    [L:2023:2 art. 63] «La comisión de una infracción grave cuando el autor hubiera sido sancionado mediante resolución firme por dos infracciones graves o muy graves en los dos años anteriores» «La comisión de una infracción leve cuando el autor hubiera sido sancionado por dos infracciones leves, graves o muy graves en los dos años anteriores» -/
def Class.afterRepetition (withIntent : Bool) (earlier : List Class) (c : Class) : Class := match c with
  | .grave => if withIntent && decide (2 ≤ (earlier.filter (· ≠ .light)).length) then .veryGrave else .grave
  | .light => if 2 ≤ earlier.length then .grave else .light
  | .veryGrave => .veryGrave

/-- Lowest and highest fine.
    [L:2023:2 art. 65] «1.001 hasta 10.000 euros por la comisión de infracciones leves; de 10.001 hasta 30.000 euros por la comisión de infracciones graves y de 30.001 hasta 300.000 euros por la comisión de infracciones muy graves» «hasta 100.000 euros en caso de infracciones leves, entre 100.001 y 600.000 euros
    en caso de infracciones graves y entre 600.001 y 1.000.000 de euros en caso de infracciones muy graves» -/
def fine (legalPerson : Bool) : Class → NatCents × NatCents
  | .light => if legalPerson then (0, euros 100000) else (euros 1001, euros 10000)
  | .grave => if legalPerson then (euros 100001, euros 600000) else (euros 10001, euros 30000)
  | .veryGrave => if legalPerson then (euros 600001, euros 1000000) else (euros 30001, euros 300000)

theorem fines_do_not_overlap (l : Bool) : (fine l .light).2 < (fine l .grave).1 ∧ (fine l .grave).2 < (fine l .veryGrave).1 := by cases l <;> decide

/-- The limits look at the legal form, not at the size: a company with 50 workers that wants no system faces at least 600,001 euros, an individual employer with 500 at most 300,000. -/
theorem legal_form_decides : (fine false .veryGrave).2 < (fine true .veryGrave).1 := by decide

/-- Beside the fine, for very grave ones: a public reprimand, no subsidies up to four years, no public contracts up to three; and a legal person's fine may be published once final. The numbers are the years of the two bans.
    [L:2023:2 art. 65] «La amonestación pública.» «La prohibición de obtener subvenciones u otros beneficios fiscales durante un plazo máximo de cuatro años.» «La prohibición de contratar con el sector público durante un plazo máximo de tres años» «podrán ser publicadas en el “Boletín Oficial del Estado”, tras la firmeza» -/
def bans : Class → Option (Nat × Nat)
  | .veryGrave => some (4, 3)
  | _ => none

/-- Last day before the infringement is time-barred, from the day of the breach or, for a lasting one, from its end; proceedings of which the person knows interrupt it.
    [L:2023:2 art. 64] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses.» «la fecha inicial del cómputo será la de finalización de la actividad o la del último acto con el que la infracción se consume» -/
def limitedOn (c : Class) (doneOrEnded : Date) : Date := match c with
  | .veryGrave => doneOrEnded.addYears 3
  | .grave => doneOrEnded.addYears 2
  | .light => doneOrEnded.addMonths 6

/-- The sanction itself, from the day after it can be enforced: three years, two, and one (not six months) for a light one.
    [L:2023:2 art. 68] «Las sanciones impuestas por infracciones muy graves prescribirán a los tres años, las impuestas por infracciones graves a los dos años y las impuestas por infracciones leves al año.» -/
def Class.sanctionYears : Class → Nat
  | .veryGrave => 3
  | .grave => 2
  | .light => 1

/-! ## Worked cases -/

example : (Body.privateEmployer 49).mustHaveSystem = false ∧ (Body.privateEmployer 50).mustHaveSystem = true ∧ mayShare false true [60, 250] = false ∧ mayShare true true [60, 250] = true := by decide
example : answerDue ⟨2026, 11, 30⟩ true false = ⟨2027, 2, 28⟩ ∧ answerDue ⟨2026, 11, 30⟩ false false = ⟨2027, 3, 7⟩ ∧ answerDue ⟨2026, 11, 30⟩ true true = ⟨2027, 5, 30⟩ := by decide
/-- An internal rule complete but for ten days for the receipt and a meeting within a fortnight. -/
example : (System.mk (fun _ => true) (some 14) 10 3 (some 3) true).missing = [.meetingWithinSevenDays, .receiptWithinSevenDays] := by decide
example : (Report.mk .formerWorker .crime (.publicDisclosure false false false) .established false false false).isProtected = some false := by decide
example : storage ⟨2026, 3, 2⟩ ⟨2026, 6, 2⟩ false false false false = .keep ∧ storage ⟨2026, 3, 2⟩ ⟨2026, 6, 3⟩ false false false true = .onlyAnonymousTrace := by decide
example : firstDue true = ⟨2023, 12, 1⟩ ∧ firstDue false = ⟨2023, 6, 13⟩ := by decide
example : limitedOn .light ⟨2026, 8, 31⟩ = ⟨2027, 2, 28⟩ := by decide

end SpanishLaw.Labour.Whistleblowing
