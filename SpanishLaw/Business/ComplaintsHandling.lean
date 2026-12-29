import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.ClientClassification

/-!
# Complaints of clients of banks, investment firms and fund managers

The customer service department and the ombudsman of the client, how a complaint is made, admitted and answered, the days for each step, and the way to the
complaints services of the Banco de España, the securities commission and the insurance directorate. The law of 2002 was rewritten on 28 December 2025.

COVERS L:2002:44 29, 29-bis, 29-ter, 29-quater, 29-quinquies, 29-sexies, 29-septies, 30
COVERS BOE-A-2004-5290 1-5, 7-8, 17
COVERS BOE-A-2012-14363 7, 10-14
COVERS L:2017:7 13, 18
COVERS L:2023:6 da-1
COVERS RDL:2018:19 69
LEFT OUT L:2002:44 29: accessibility in detail, staff training, reliefs that the regulations are to give to cooperatives and savings banks
LEFT OUT RDL:2018:19 69: cooperation across borders
LEFT OUT L:2002:44 29-quinquies: power to ask for data; the time for the firm's allegations before the ombudsman is in the internal rules
LEFT OUT L:2002:44 30: yearly report of the services
LEFT OUT BOE-A-2004-5290 1, 2, 3, 17: object, entities, duty in general, contents of the yearly report
LEFT OUT BOE-A-2004-5290 8: which authority verifies the internal rules
LEFT OUT BOE-A-2012-14363 12: what happens when the service itself is late
LEFT OUT BOE-A-2012-14363 8, 10, 11, 13, 14: joining of files, reasons of inadmission, course of the proceedings before the services
LEFT OUT L:2017:7 13, 18: accredited bodies of alternative dispute resolution, which in this sector are the complaints services themselves for now
The general law on customer service (L:2025:10, see `CustomerService`) is only supplementary for financial services and its articles 13.8, 18, 19, 21, 22 and 23 do not apply to them. The twelve months that it gave businesses to adapt ended on 28 December 2026.
Whether its figure for telephones (95 % of calls within three minutes) fills in the words of article 29 of the law of 2002, which asks only for the greatest possible speed, is not said: it is left open.
Articles 29 and 29-septies of the law of 2002 change again in April and May of 2027; the wording here is that of today.
-/

namespace SpanishLaw.Business.ComplaintsHandling

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ProviderKind)

/-! ## Department and ombudsman -/

/-- Whether a provider of investment services falls under these rules. [L:2002:44 art. 29] «Las entidades de crédito» «las sociedades gestoras de instituciones de inversión colectiva» «las empresas de servicios de inversión» A national advice firm is no investment firm and the list does not name it: `none`. A manager of closed funds only is not named either. -/
def boundByComplaintRules (k : ProviderKind) : Option Bool := if k == .nationalAdviceFirm then none else some true

/-- How the firm organises its complaints. -/
structure Organisation where
  /-- [L:2002:44 art. 29] «las entidades deberán contar con un departamento o servicio de atención a la clientela encargado de atender y resolver las quejas y reclamaciones» One for the whole group is
      enough. -/
  department : Bool
  /-- [L:2002:44 art. 29] «separar el departamento o servicio de atención a la clientela de los restantes servicios comerciales u operativos de la organización, de modo que se garantice que aquél tome de
      manera autónoma sus decisiones» -/
  separateFromSalesAndOperations : Bool
  /-- [L:2002:44 art. 29] «Dicho servicio de atención a la clientela, que será gratuito» -/
  freeOfCharge : Bool
  /-- [BOE-A-2004-5290 art. 8] «Cada entidad o grupo aprobará un Reglamento para la Defensa del Cliente» «será aprobado por el consejo de administración u órgano equivalente» -/
  rulesApprovedByBoard : Bool
  /-- [L:2002:44 art. 29] «se prohíbe el empleo de contestadores automáticos u otros medios análogos como medio exclusivo de atención a la clientela, sin perjuicio de la presentación de la queja» on paper or
      by electronic means. -/
  onlyAutomaticAnswers : Bool
  /-- [L:2002:44 art. 29] «se prohíbe la derivación, por cualquier medio, de un teléfono gratuito a números que impliquen un coste para la clientela» -/
  divertsFreeCallsToPaidNumbers : Bool
  /-- [L:2002:44 art. 29] «no suponga para el consumidor un coste superior al coste de una llamada a una línea telefónica fija geográfica o móvil estándar» or else another number and the costs are told. -/
  callCostStandardOrAlternativeTold : Bool
  /-- [L:2002:44 art. 29] «en todas y cada una de las oficinas abiertas al público, así como en sus páginas web, en un apartado específico de fácil identificación» existence and address of the department, time for the answer, channels, internal rules, hours. -/
  informationAtBranchesAndWeb : Bool
  deriving DecidableEq, Repr

def Organisation.lawful (o : Organisation) : Bool :=
  o.department && o.separateFromSalesAndOperations && o.freeOfCharge && o.rulesApprovedByBoard && !o.onlyAutomaticAnswers &&
    !o.divertsFreeCallsToPaidNumbers && o.callCostStandardOrAlternativeTold && o.informationAtBranchesAndWeb

/-- Hours of the service. [L:2002:44 art. 29] «se prestará en horario de atención comercial. No obstante, se deberá garantizar la prestación de un servicio de una atención de forma continuada las 24 horas del día todos los días del año, cuando sea necesario para atender las quejas o reclamaciones derivadas de la desatención de las incidencias relativas al mantenimiento de aquellos servicios que exijan una
    prestación continuada.» -/
def hoursLawful (businessHours roundTheClock incidentOfContinuousService : Bool) : Bool := roundTheClock || (businessHours && !incidentOfContinuousService)

/-- Last day of the yearly report of department and ombudsman to the board. [BOE-A-2004-5290 art. 17] «Dentro del primer trimestre de cada año» -/
def yearlyReportBy (year : Int) : Date := ⟨year, 3, 31⟩

/-- An offer made during a complaint. [L:2002:44 art. 29] «En ningún caso los servicios de atención a la clientela de las entidades aprovecharán la formulación de quejas o reclamaciones para ofrecer bienes, servicios u
    ofertas comerciales, salvo que estas estuvieran directa y claramente relacionadas con la resolución de la queja o reclamación, e implicara, en todo caso, una mejora en las condiciones de prestación del servicio
    o del precio.» -/
def offerDuringComplaintAllowed (directlyRelatedToSolution improvesTerms : Bool) : Bool := directlyRelatedToSolution && improvesTerms

/-- The ombudsman (*defensor de la clientela*) is voluntary, and outside the house. [BOE-A-2004-5290 art. 7] «una persona o entidad de reconocido prestigio en el ámbito jurídico, económico o financiero, ajena a la organización de la
    entidad» [BOE-A-2004-5290 art. 4] «Las entidades podrán designar un defensor del cliente» -/
def ombudsmanEligible (reputed insideOrganisation : Bool) : Bool := reputed && !insideOrganisation

/-- Head of the department and ombudsman. [BOE-A-2004-5290 art. 5] «deberán ser personas con honorabilidad comercial y profesional, y con conocimiento y experiencia adecuados para ejercer sus funciones» «serán designados por el consejo de
    administración u órgano equivalente de la entidad» -/
def headEligible (honourable knowledgeable appointedByBoard : Bool) : Bool := honourable && knowledgeable && appointedByBoard

inductive Decider where
  | department
  | ombudsman
  deriving DecidableEq, Repr

/-- Whom a decision binds. [L:2002:44 art. 29] «La decisión del Defensor de la Clientela favorable a la reclamación vinculará a la entidad. Esta vinculación no será obstáculo a la plenitud de tutela judicial» The client is never bound. -/
def bindsFirm (d : Decider) (favourableToClient : Bool) : Bool :=
  match d with
  | .ombudsman => favourableToClient
  | .department => false

/-- Shortest time that the internal rules may give the client to complain, counted from knowledge of the facts. [BOE-A-2004-5290 art. 8] «a contar desde la fecha en que el cliente tuviera conocimiento de los hechos causantes de la queja o reclamación,
    sin que pueda ser inferior a dos años» -/
def internalPeriodLawful (months : Nat) : Bool := decide (24 ≤ months)

/-! ## The complaint -/

inductive Channel where
  | paperAtAnyBranch
  | paperToDepartmentOrOmbudsman
  | emailOfFirm
  | onlineService
  | telephone
  deriving DecidableEq, Repr

/-- [L:2002:44 art. 29-ter] «en soporte papel o por medios informáticos, electrónicos o telemáticos, siempre que éstos permitan la lectura, impresión y conservación de los documentos, no pudiendo presentarse las quejas o reclamaciones por vía telefónica» «en
    cualquier oficina abierta al público de la entidad, a través de cualquier aplicación o servicio en línea cuya finalidad consista en la prestación de servicios a la clientela, así como en la dirección de correo electrónico que cada entidad
    habrá de habilitar a este fin» -/
def Channel.valid : Channel → Bool
  | .telephone => false
  | _ => true

/-- What the client gets on delivery. [L:2002:44 art. 29-quater] «En todo caso, se deberá acusar recibo por escrito, en papel o en cualquier otro soporte duradero, y dejar constancia del contenido, la hora y la fecha de presentación» «se asignará una clave
    identificativa a cualquier queja o reclamación interpuesta por el cliente» «La queja o reclamación se presentará una sola vez por el interesado, sin que pueda exigirse su reiteración ante distintos órganos de la entidad.» «sin perjuicio de que el
    cómputo del plazo máximo de resolución comenzará a contar desde la presentación ante las entidades afectadas» -/
structure Receipt where
  acknowledgedInWriting : Bool
  contentHourAndDate : Bool
  identificationKey : Bool
  repetitionDemanded : Bool
  deriving DecidableEq, Repr

def Receipt.lawful (r : Receipt) : Bool := r.acknowledgedInWriting && r.contentHourAndDate && r.identificationKey && !r.repetitionDemanded

/-- Reasons a firm may think of for not admitting a complaint. -/
inductive Reason where
  /-- Essential data missing that cannot be mended. -/
  | essentialDataMissing
  /-- Matter for authorities, arbitrators or courts, or pending or decided there. -/
  | pendingOrDecidedElsewhere
  | noConcreteOperation
  /-- Same client, same facts, already decided. -/
  | repeated
  /-- Outside the period of the internal rules. -/
  | internalPeriodOver
  /-- Action lapsed by limitation, or five years since the facts. -/
  | prescribedOrFiveYears
  /-- The client did not complain at the branch first, owes money, is a former client, the amount is small, the complaint is unfounded. -/
  | anyOther
  deriving DecidableEq, Repr

/-- [L:2002:44 art. 29-quater] «Sólo podrá rechazarse la admisión a trámite de las quejas y reclamaciones en los casos siguientes: a) Cuando se omitan datos esenciales para la tramitación no subsanables.» «y en todo caso cuando haya transcurrido un plazo de 5 años desde la producción de
    los hechos sin que se haya presentado la reclamación o queja» -/
def Reason.admissible : Reason → Bool
  | .anyOther => false
  | _ => true

/-- First day after the limit of five years since the facts: from then on the complaint may be refused. -/
def tooOld (facts complaint : Date) : Bool := decide (civilExpiry facts (.years 5) < complaint)

/-- Refusal needs a reasoned decision and a hearing. [L:2002:44 art. 29-quater] «se pondrá de manifiesto al interesado mediante decisión motivada, dándole un plazo de diez días naturales para que presente sus alegaciones» -/
def refusalLawful (r : Reason) (reasoned hearingTenDays : Bool) : Bool := r.admissible && reasoned && hearingTenDays

/-- Last day to complete a complaint that lacks identity or clear facts, and to answer a refusal. Natural days: [L:2002:44 art. 29-quater] «en el plazo de diez días naturales, con apercibimiento de que si así no lo hiciese se archivará la queja o reclamación sin más
    trámite» -/
def completionBy (requested : Date) : Date := civilExpiry requested (.days 10)

/-! ## The decision -/

/-- Last day for the decision, when nothing had to be completed. [L:2002:44 art. 29-septies] «El expediente deberá finalizar en el plazo máximo de un mes, o en el plazo de resolución previsto en el artículo 69 del Real Decreto-ley 19/2018, de 23 de noviembre, a partir
    de la fecha en que la queja o reclamación fuera presentada por el cliente ante la entidad.» [L:2002:44 art. 29-bis] «dispondrán de un plazo de un mes» The month includes both the department and the ombudsman. Payment services: `paymentAnswerBy`. -/
def decisionBy (presented : Date) : Date := civilExpiry presented (.months 1)

/-- Last day for the answer to a complaint on payment services: fifteen working days from its receipt, or, `exceptionalAndProvisionalSent`, a month. [RDL:2018:19 art. 69] «a más tardar quince días hábiles después de la recepción de la reclamación» «En situaciones excepcionales, si no puede ofrecerse una respuesta en el plazo de quince días hábiles por razones ajenas a la voluntad del proveedor de servicios de pago, éste deberá enviar una respuesta provisional»
    «En cualquier caso, el plazo para la recepción de la respuesta definitiva no excederá de un mes.» READING: working days are counted as in administrative procedure; the act does not say what a working day is. -/
def paymentAnswerBy (p : Place) (received : Date) (exceptionalAndProvisionalSent : Bool) : Date :=
  if exceptionalAndProvisionalSent then civilExpiry received (.months 1) else adminDaysExpiry p received 15

/-- What governs the time of one complaint. -/
inductive Matter where
  | general
  /-- Rights and duties of titles II and III of the act on payment services. -/
  | paymentService (place : Place) (exceptionalAndProvisionalSent : Bool)

def Matter.decisionBy (m : Matter) (presented : Date) : Date :=
  match m with
  | .general => ComplaintsHandling.decisionBy presented
  | .paymentService p e => paymentAnswerBy p presented e

/-- When the time cannot be kept for reasons that are not of the firm. [L:2002:44 art. 29-septies] «por motivos no imputables a la empresa que forma parte de la relación contractual, se informará a la persona interesada de las medidas adoptadas para su resolución dentro de ese mismo plazo» The notice excuses the delay; it does not close the way to the authority after a month. -/
def delayExcused (notDueToFirm : Finding) (measuresToldInTime : Bool) : Option Bool := if measuresToldInTime then notDueToFirm.decide true false else some false

/-- The same when the client needed time to complete it: [L:2002:44 art. 29-quater] «interrumpirá el cómputo del plazo previsto en el artículo 29 bis» The ten days to answer a refusal interrupt it in the same way. In the law of terms an interruption may mean that the count begins anew or only stands still; the text does not say. Both readings are
    given: `(standing still, beginning anew)`. -/
def decisionByAfterCompletion (presented requested completed : Date) : Date × Date :=
  ((decisionBy presented).addDays (completed.toEpochDays - requested.toEpochDays), decisionBy completed)

/-- Content and notice of the decision. -/
structure Decision where
  reasoned : Bool
  answersEveryQuestion : Bool
  favourable : Bool
  /-- The decision departs from what was decided in earlier like cases. -/
  departsFromEarlier : Bool
  /-- [L:2002:44 art. 29-septies] «deberán aportarse las razones que lo justifiquen» -/
  departureExplained : Bool
  /-- Says that the client may go to the complaints service of the authority, and how. -/
  tellsNextStep : Bool
  /-- Written or in another durable medium, in the client's channel. -/
  inDurableMedium : Bool
  sameLanguage : Bool
  made : Date
  notified : Date
  deriving DecidableEq, Repr

/-- [L:2002:44 art. 29-septies] «La decisión será notificada a los interesados en el plazo de diez días naturales a contar desde su fecha» -/
def notificationBy (made : Date) : Date := civilExpiry made (.days 10)

/-- [L:2002:44 art. 29-septies] «La decisión estará siempre debidamente motivada y contendrá unas conclusiones claras sobre la solicitud planteada en cada queja o reclamación, contestando a todas las cuestiones expuestas por la clientela» «En caso de ser contraria a las pretensiones de la
    clientela, se comunicará en la misma de forma expresa la posibilidad abierta al cliente de acudir a servicios de reclamaciones» «La notificación se realizará en la misma lengua en la que se haya presentado la queja y reclamación» -/
def Decision.lawful (d : Decision) (m : Matter) (presented : Date) : Bool :=
  d.reasoned && d.answersEveryQuestion && (!d.departsFromEarlier || d.departureExplained) && (d.favourable || d.tellsNextStep) && d.inDurableMedium && d.sameLanguage &&
    decide (d.made ≤ m.decisionBy presented) && decide (d.notified ≤ notificationBy d.made)

/-- The end without decision. [L:2002:44 art. 29-sexies] «salvo que existiere desistimiento expreso del interesado» «Los interesados podrán desistir de sus quejas y reclamaciones en cualquier momento.» «No obstante, el defensor de la clientela podrá acordar la continuación del mismo» A complaint may be
    archived when the firm mended the matter to the client's satisfaction and proves it by documents, or when the client gave it up expressly. -/
def mayArchive (mendedToSatisfaction provedByDocuments expressWithdrawal : Bool) : Bool :=
  (mendedToSatisfaction && provedByDocuments) || expressWithdrawal

/-! ## To the authority -/

/-- What the complaints service of the authority asks for first. [L:2002:44 art. 30] «Asimismo, la persona reclamante deberá acreditar que ha transcurrido el plazo de un mes desde la fecha de presentación de la reclamación sin que haya sido resuelta o que ha sido denegada la admisión de la
    reclamación o desestimada su petición.» -/
structure Escalation where
  complainedToFirmInWriting : Bool
  presented : Date
  /-- Admission refused, or the petition rejected. -/
  refusedOrRejected : Bool
  deriving DecidableEq, Repr

/-- The month holds for payment services too, although the firm must answer them sooner: article 30 does not name their shorter time. -/
def Escalation.admissibleOn (e : Escalation) (day : Date) : Bool :=
  e.complainedToFirmInWriting && (e.refusedOrRejected || decide (decisionBy e.presented < day))

/-- The same day by the order of 2012, still printed with two months. [BOE-A-2012-14363 art. 7] «transcurrido el plazo de dos meses desde la fecha de su presentación en el servicio de atención al cliente» -/
def admissibleByOrder (e : Escalation) (day : Date) : Bool :=
  e.complainedToFirmInWriting && (e.refusedOrRejected || decide (civilExpiry e.presented (.months 2) < day))

/-- Last day for the report of the service. [L:2002:44 art. 30] «El plazo máximo para la resolución del expediente será de 90 días naturales contados desde la fecha de la presentación de la reclamación o, en su caso, desde la fecha en que conste en soporte duradero que se ha recibido la
    documentación completa y necesaria» The order of 2012 has four months: [BOE-A-2012-14363 art. 12] «en el plazo máximo de cuatro meses»; the law stands above it. -/
def reportBy (complete : Date) : Date := civilExpiry complete (.days 90)

/-- The same by the order of 2012; the 90 days of the law hold for complaints of both kinds and stand above the longer times. [BOE-A-2012-14363 art. 13] «en el plazo máximo de tres meses, desde la fecha de presentación de las quejas» «en un plazo máximo de un mes y medio» for a complaint (*queja*) on the delay or breach of a favourable decision of the firm; claims (*reclamaciones*) have four months. The text does not say in which days half a month is counted: `none`. -/
inductive Filing where
  | claim
  | grievance (onBreachOfFavourableDecision : Bool)
  deriving DecidableEq, Repr

def reportByOrder (filed : Date) : Filing → Option Date
  | .claim => some (civilExpiry filed (.months 4))
  | .grievance false => some (civilExpiry filed (.months 3))
  | .grievance true => none

/-- No new complaint to the firm is needed when the firm does not keep its own favourable decision. [BOE-A-2012-14363 art. 7] «No será preciso para la admisión y tramitación de reclamaciones o quejas» «cuando tengan por objeto la demora o incumplimiento de una decisión del departamento o servicio de atención al cliente» «en sentido favorable al cliente» -/
def priorComplaintNeeded (aboutBreachOfFavourableDecision : Bool) : Bool := !aboutBreachOfFavourableDecision

/-- Force of the report. [L:2002:44 art. 30] «mediante informes motivados, que no tendrán en ningún caso carácter de acto administrativo recurrible» [BOE-A-2012-14363 art. 12] «El informe final del servicio de reclamaciones no tiene carácter vinculante» -/
def reportBinds : Bool := false

/-- Last day for the firm to say whether it mended the matter after an unfavourable report. [L:2002:44 art. 30] «en un plazo no superior a un mes desde su notificación» -/
def firmAnswersReportBy (notified : Date) : Date := civilExpiry notified (.months 1)

/-- Which service hears complaints on securities, until a single body exists. [L:2023:6 art. da-1] «el servicio de reclamaciones de la CNMV y del Banco de España, regulados en el artículo 30 de la Ley 44/2002, de 22 de noviembre, de Medidas de Reforma del Sistema Financiero, actuarán como entidades de
    resolución alternativa de litigios en el ámbito del mercado de valores» A client may send the complaint to any of them: [L:2002:44 art. 30] «Los servicios de reclamaciones funcionarán bajo el principio de ventanilla única» -/
def wrongServiceIsFatal : Bool := false

/-- An agreement made before the dispute to go to a body whose result does not bind. [L:2017:7 art. 13] «No serán vinculantes para el consumidor los acuerdos suscritos antes del surgimiento de un litigio» -/
def priorAgreementBindsConsumer : Bool := false

/-! ## Theorems -/

theorem month_fits (d : Date) : decisionBy d = civilExpiry d (.months 1) := rfl

/-- FINDING: the law lets the client go to the authority after one month without an answer; the order of 2012 that works the law out still asks for two. In the second month the letter of the order would refuse a complaint that the law admits. -/
theorem order_behind_law : ∃ (e : Escalation) (day : Date), e.admissibleOn day = true ∧ admissibleByOrder e day = false :=
  ⟨⟨true, ⟨2026, 9, 1⟩, false⟩, ⟨2026, 10, 15⟩, by decide⟩

/-- FINDING: the order of 2004 still lets the internal rules send a complaint from the department to the ombudsman subject to a time of two months in its article 10.3, which has been repealed; the time is now one month for both steps together.
    [BOE-A-2004-5290 art. 8] «sin perjuicio del plazo de dos meses para dictar una decisión definitiva para el reclamante a los efectos de lo establecido en el artículo 10.3 de esta Orden» -/
theorem two_month_rule_dead : ∃ presented day : Date, decisionBy presented < day ∧ day ≤ civilExpiry presented (.months 2) :=
  ⟨⟨2026, 3, 2⟩, ⟨2026, 4, 20⟩, by decide⟩

/-- An unfavourable decision that is silent on the next step is unlawful, however well reasoned. -/
theorem silent_on_next_step (d : Decision) (p : Date) (h1 : d.favourable = false) (h2 : d.tellsNextStep = false) (m : Matter) : d.lawful m p = false := by
  simp [Decision.lawful, h1, h2]

/-- A decision after the month is out of time, whatever the internal rules say. -/
theorem late_decision (d : Decision) (p : Date) (h : decisionBy p < d.made) : d.lawful .general p = false := by
  have h' : ¬ (d.made ≤ decisionBy p) := by
    intro hc
    change (decisionBy p).toEpochDays < d.made.toEpochDays at h
    change d.made.toEpochDays ≤ (decisionBy p).toEpochDays at hc
    omega
  simp [Decision.lawful, Matter.decisionBy, h']

/-- Without a written complaint to the firm the way to the authority is closed. -/
theorem first_to_the_firm (e : Escalation) (d : Date) (h : e.complainedToFirmInWriting = false) : e.admissibleOn d = false := by
  simp [Escalation.admissibleOn, h]

/-- Only the ombudsman binds the firm, and only when he agrees with the client. -/
theorem binding_cases (d : Decider) (f : Bool) : bindsFirm d f = true ↔ d = .ombudsman ∧ f = true := by cases d <;> simp [bindsFirm]

/-! ## Worked cases -/

/-- Complaint of 2 November 2026: decision by 2 December, notice within ten natural days of it, at the authority from 3 December. -/
example : decisionBy ⟨2026, 11, 2⟩ = ⟨2026, 12, 2⟩ ∧ notificationBy ⟨2026, 12, 2⟩ = ⟨2026, 12, 12⟩ ∧
    (Escalation.mk true ⟨2026, 11, 2⟩ false).admissibleOn ⟨2026, 12, 2⟩ = false ∧ (Escalation.mk true ⟨2026, 11, 2⟩ false).admissibleOn ⟨2026, 12, 3⟩ = true := by decide

/-- Complaint of 31 January 2027: by 28 February. -/
example : decisionBy ⟨2027, 1, 31⟩ = ⟨2027, 2, 28⟩ := by decide

/-- A complaint on a card payment of Monday 2 March 2026: fifteen working days end on 23 March, long before the month. -/
example : paymentAnswerBy .plain ⟨2026, 3, 2⟩ false = ⟨2026, 3, 23⟩ ∧ paymentAnswerBy .plain ⟨2026, 3, 2⟩ true = ⟨2026, 4, 2⟩ := by decide

/-- Internal rules with one year to complain are unlawful. -/
example : internalPeriodLawful 12 = false := by decide

end SpanishLaw.Business.ComplaintsHandling
