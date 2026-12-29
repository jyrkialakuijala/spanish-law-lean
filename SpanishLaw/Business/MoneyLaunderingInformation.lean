import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Business.MoneyLaundering

/-!
# Prevention of money laundering: files, reports of the staff, stopping of operations, frozen money

Files on persons with public responsibility, data protection in this field, the way of a suspicion from an employee to the *Servicio Ejecutivo* (SEPBLAC), the power to
stop an operation or an account before and after 25 January 2027, and the freezing and release of the money of designated persons.
Who is a person with public responsibility, the duty to report, the silence towards the client and the abstention from executing are in `Business/MoneyLaundering`.

COVERS L:2010:10 15, 18, 30, 32, 32-bis, 32-ter, 42, 46-bis, 48-bis
COVERS RD:2014:304 14, 24-26, 47-50
LEFT OUT L:2010:10 15, 18, 30: reference to the general rules on data protection, format of the reports, appearance of the representative in proceedings, ethics in hiring
LEFT OUT L:2010:10 32, 32-bis, 32-ter: central bodies of prevention as processors, systems shared by several categories with leave of the commission, correction of entries
LEFT OUT L:2010:10 42: the list of countermeasures against third countries, protocols for firms owned by a designated person, supervision
LEFT OUT L:2010:10 46-bis, 48-bis: appeals against the order of the court, exchange of information between authorities
LEFT OUT RD:2014:304 24, 25, 26: training, vote of the control body, controlled deliveries, contact data of small firms without a representative
LEFT OUT RD:2014:304 47, 49, 50: appeal to the director general, what the applicant writes, who runs the register of accounts
-/

namespace SpanishLaw.Business.MoneyLaunderingInformation

open SpanishLaw.Core
open SpanishLaw.Business.MoneyLaundering (Post Tie Hearer Seat mayTell execution)

/-! ## Files on persons with public responsibility -/

/-- Who makes the file. -/
inductive Maker where
  | obligedSubject
  /-- Somebody else who sells or gives the file to obliged subjects. -/
  | thirdParty
  deriving DecidableEq, Repr

/-- Whether a person may stand in the file. The persons with public responsibility may, clients or not. For the family and close associates the article is silent: it names only the persons with public responsibility, so `none`.
A person without any such tie has no place in it.
[L:2010:10 art. 15] «los sujetos obligados podrán proceder a la creación de ficheros donde se contengan los datos identificativos de las personas con responsabilidad pública, aun cuando no mantuvieran con las mismas una relación de negocios.» «Será igualmente posible la creación por terceros distintos de los sujetos obligados» -/
def mayBeListed (p : Post) (t : Tie) : Option Bool :=
  if !p.isPublic || !t.reached then some false
  else if t == .self then some true
  else none

/-- What the file holds on the person. Only what identifies the person may be kept. [L:2010:10 art. 15] «donde se contengan los datos identificativos de las personas con responsabilidad pública» -/
inductive Datum where
  /-- Name, date of birth, office held. -/
  | identification
  | politicalOpinion
  | creditHistory
  deriving DecidableEq, Repr

def Datum.mayBeKept : Datum → Bool
  | .identification => true
  | _ => false

/-- Neither consent nor public access of the source is needed to collect the data.
[L:2010:10 art. 15] «podrán recabar la información disponible acerca de las personas con responsabilidad pública sin contar con el consentimiento del interesado, aun cuando dicha información no se encuentre disponible en fuentes accesibles al público.» This sentence speaks of the obliged subjects; for a third party the consent is not
mentioned, although the file itself is allowed: `none` without consent. -/
def collectionLawful (m : Maker) (consent _publicSource : Bool) : Option Bool :=
  match m with
  | .obligedSubject => some true
  | .thirdParty => if consent then some true else none

/-- Must the person be told of the entry? Not for either maker. [L:2010:10 art. 15] «no será preciso informar a los afectados acerca de la inclusión de sus datos en los ficheros a los que se refiere este artículo.» -/
def mustTellListedPerson (_ : Maker) : Bool := false

/-- What the data are used for. -/
inductive Purpose where
  /-- The enhanced measures of due diligence of the act. -/
  | enhancedDueDiligence
  | marketing
  | creditDecision
  /-- Any other aim, also one of the law. -/
  | other
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 15] «únicamente podrán ser utilizados para el cumplimiento de las medidas reforzadas de diligencia debida previstas en esta Ley.» «no podrán emplear los datos para ninguna otra finalidad distinta» Consent to another use is not foreseen. -/
def useLawful : Purpose → Bool
  | .enhancedDueDiligence => true
  | _ => false

/-- Duties of whoever keeps the file. [L:2010:10 art. 15] «deberán establecer procedimientos que permitan la actualización continua de los datos» «deberán aplicarse las medidas técnicas y organizativas apropiadas para garantizar un nivel de seguridad adecuado al riesgo.» -/
def fileKeptLawfully (continuousUpdating suitableSecurity : Bool) : Bool := continuousUpdating && suitableSecurity

/-- Access of an obliged subject to the file of another. [RD:2014:304 art. 14] «los sujetos obligados podrán acceder a los ficheros creados al amparo de lo establecido en el artículo 15.1» «los acuerdos que formalicen dicho acceso incluirán las respectivas obligaciones de las partes» «en particular en lo referido a la seguridad en la transmisión de los datos y a los procedimientos a adoptar para garantizar la actualización continua» -/
def accessToOthersFile (agreement securityOfTransfer updatingAgreed : Bool) : Bool := agreement && securityOfTransfer && updatingAgreed

/-- FINDING: the regulation opens the files to find out whether somebody is such a person, or family or close associate of one ([RD:2014:304 art. 14] «Para la determinación de la condición de persona con responsabilidad pública, familiar o allegado de aquél»), and the enhanced measures reach the family and close associates too, but the act lets the file hold only the data of the persons with public responsibility themselves. Whether a wife or a partner in business may be listed is left open. -/
theorem family_reached_but_not_named_in_files :
    MoneyLaundering.politicianMeasures .memberOfParliament .spouse none ⟨2026, 12, 29⟩ = true ∧ mayBeListed .memberOfParliament .spouse = none := by decide

/-- A councillor of a small town may not be listed, and nor may the brother of a minister. -/
theorem not_everybody_may_be_listed :
    mayBeListed (.localCouncil 9000 false) .self = some false ∧ mayBeListed .governmentMember .brotherOrSister = some false := by decide

/-- No secret file for selling: neither the maker nor a client's consent makes marketing with it lawful. -/
theorem marketing_never (m : Maker) : useLawful .marketing = false ∧ mustTellListedPerson m = false := ⟨rfl, rfl⟩

/-! ## Data protection -/

/-- The two groups of duties for which data of clients are processed. -/
inductive Processing where
  /-- Chapter II: identification, owner, purpose, monitoring. -/
  | dueDiligence
  /-- Chapter III: special examination, reports, answers to the authority, keeping of papers. -/
  | reportingAndExamination
  deriving DecidableEq, Repr

/-- Consent is needed for neither. [L:2010:10 art. 32] «no precisando del consentimiento del interesado.» [L:2010:10 art. 32-bis] «no precisando del consentimiento del interesado.» -/
def consentNeeded (_ : Processing) : Bool := false

/-- Must the client be informed of the processing? For due diligence yes, before the relation begins; for the reports never.
[L:2010:10 art. 32-bis] «Con carácter previo al establecimiento de la relación de negocios o la realización de una transacción ocasional, los sujetos obligados deberán facilitar a los nuevos clientes la información» «un aviso general sobre las obligaciones legales de los sujetos obligados con respecto al tratamiento de datos personales»
[L:2010:10 art. 32] «no será de aplicación al tratamiento de datos la obligación de información prevista en el artículo 14 del mencionado Reglamento» -/
def informationDue : Processing → Bool
  | .dueDiligence => true
  | .reportingAndExamination => false

/-- What a firm answers to a request of access, correction or erasure. -/
inductive Answer where
  | attendAsUsual
  /-- Only show what article 32 says; whether there is a file is not told. -/
  | onlyPointToTheArticle
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 32] «no procederá la atención de los derechos establecidos en los artículos 15 a 22 del Reglamento en relación con los citados tratamientos. En caso de ejercicio de los citados derechos por el interesado, los sujetos obligados se limitarán a ponerle de manifiesto lo dispuesto en este artículo.» -/
def answerToRequest : Processing → Answer
  | .dueDiligence => .attendAsUsual
  | .reportingAndExamination => .onlyPointToTheArticle

/-- Use of the data of due diligence for something else. [L:2010:10 art. 32-bis] «no podrán ser utilizados para fines distintos de los relacionados con la prevención del blanqueo de capitales y la financiación del terrorismo sin el consentimiento del interesado, salvo que el tratamiento de dichos datos sea necesario para la gestión ordinaria de la relación de negocios.» -/
def otherUseLawful (consent neededForOrdinaryManagement : Bool) : Bool := consent || neededForOrdinaryManagement

/-- Assessment of the impact on data protection, owed for both. [L:2010:10 art. 32] «deberán realizar una evaluación de impacto en la protección de datos de los tratamientos» [L:2010:10 art. 32-bis] «deberán realizar una evaluación de impacto en la protección de datos» For the reports there is also a limit of persons: [L:2010:10 art. 32] «el tratamiento deberá llevarse únicamente a cabo por los órganos a los que se refiere el artículo 26 ter de esta ley.» -/
def processingInOrder (p : Processing) (impactAssessed accessTraceable byControlBodies : Bool) : Bool :=
  impactAssessed && accessTraceable && (p == .dueDiligence || byControlBodies)

/-- A shared system of papers on due diligence. -/
structure SharedSystem where
  /-- All members belong to one category of article 2. -/
  sameCategory : Bool
  /-- It also holds the continuous monitoring of the relation. -/
  holdsMonitoring : Bool
  toldCommission : Date
  begins : Date
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 32-ter] «con excepción de la relacionada con el seguimiento continuo de la relación de negocios» «al menos sesenta días antes de su puesta en funcionamiento.» READING: calendar days, for the text gives a distance between two acts of the firms and no time for a proceeding.
Systems of several categories need leave of the commission, which also says what they may share, monitoring perhaps included: not decided here. [L:2010:10 art. 32-ter] «podrá autorizar el establecimiento de sistemas comunes en que participen varias categorías de sujetos obligados, delimitando dichas categorías y la información que podrá ser compartida.» -/
def SharedSystem.lawful (s : SharedSystem) : Option Bool :=
  if !s.sameCategory then none else some (!s.holdsMonitoring && decide (s.toldCommission.addDays 60 ≤ s.begins))

/-- Whether a member may look at what another put in. The person must be told of each access beforehand.
[L:2010:10 art. 32-ter] «solo podrán acceder a la información facilitada por otro sujeto obligado en los supuestos en que la persona a la que se refieran los datos sea su cliente o el acceso a la información sea necesario para el cumplimiento de las obligaciones de identificación previas al establecimiento de la relación de negocios previstas en el artículo 3.» «los interesados deberán ser informados acerca de la comunicación de los datos al sistema, así como del acceso que pretendiese llevarse a cabo con carácter previo a que el mismo se produzca.» -/
def SharedSystem.accessLawful (ownClient neededToIdentifyNewClient personToldBefore askedByControlBody : Bool) : Bool :=
  (ownClient || neededToIdentifyNewClient) && personToldBefore && askedByControlBody

/-- What was read in the shared system serves only the due diligence of chapter II. Consent opens no other use, unlike for the data that the firm collected itself (`otherUseLawful`).
[L:2010:10 art. 32-ter] «Los datos obtenidos como consecuencia del acceso al sistema únicamente podrán ser empleados para el cumplimiento por los sujetos obligados de lo dispuesto en el capítulo II de esta ley.» -/
def sharedDataUseLawful (forDueDiligence _consent : Bool) : Bool := forDueDiligence

/-- With his consent a bank may advertise to a client with its own data of due diligence, never with those of another bank. -/
theorem consent_opens_own_data_only : otherUseLawful true false = true ∧ sharedDataUseLawful false true = false := ⟨rfl, rfl⟩

/-- A client who asks what was reported learns nothing, and is told of no refusal beyond the text of the article; a client who asks for the copy of the identity card is served. -/
theorem silence_has_its_own_answer :
    answerToRequest .reportingAndExamination = .onlyPointToTheArticle ∧ informationDue .reportingAndExamination = false ∧
    answerToRequest .dueDiligence = .attendAsUsual := by decide

/-! ## From the employee to the authority -/

/-- What the firm arranges for its staff. [RD:2014:304 art. 24] «Difundirán internamente una relación de operaciones susceptibles de estar relacionadas con el blanqueo de capitales o la financiación del terrorismo.» «Establecerán un cauce de comunicación con los órganos de control interno» «Aprobarán un formulario orientativo del contenido mínimo» «Garantizarán la confidencialidad de las comunicaciones de operaciones de riesgo realizadas por los empleados, directivos o agentes.» «Proporcionarán formación adecuada» -/
structure StaffArrangements where
  listOfOperationsCirculated : Bool
  channelWithInstructions : Bool
  formApproved : Bool
  confidential : Bool
  training : Bool
  deriving DecidableEq, Repr

def StaffArrangements.complete (a : StaffArrangements) : Bool :=
  a.listOfOperationsCirculated && a.channelWithInstructions && a.formApproved && a.confidential && a.training

/-- Suspicious patterns that every list must contain. -/
inductive Pattern where
  /-- Kind or volume does not fit the activity or the past of the client. -/
  | doesNotFitClient
  /-- Without a reason: cash paid in by many persons, or many times by the same. -/
  | manyCashPayments
  /-- Many senders to one receiver abroad, or one sender abroad to many receivers in Spain, without visible business between them. -/
  | manyTransfersAcrossBorder
  | countryOfRisk
  /-- A transfer without the identity of the sender or the number of the account it comes from. -/
  | transferWithoutSender
  /-- Business with agents which differs much from the usual. -/
  | unusualAgentBusiness
  /-- A type set by the commission. -/
  | setByCommission
  deriving DecidableEq, Repr

/-- A list may hold more, but never less; and it covers what was only tried.
[RD:2014:304 art. 24] «se incluirán, en todo caso, entre otros, los siguientes supuestos» «Se incluirán asimismo las operaciones que, con las características anteriormente señaladas, se hubieran intentado y no ejecutado.» -/
def listComplete (listed : List Pattern) (coversAttempts : Bool) : Bool :=
  coversAttempts && [.doesNotFitClient, .manyCashPayments, .manyTransfersAcrossBorder, .countryOfRisk, .transferWithoutSender, .unusualAgentBusiness, .setByCommission].all listed.contains

inductive AskingForName where
  | client | colleague
  /-- An authority or a court in proceedings on the report. -/
  | proceedings
  deriving DecidableEq, Repr

/-- May the firm name the employee who raised the alarm? The act makes no exception in the article; in proceedings the representative appears in the place of the employee, but whether a court may order the name is not said here: `none`.
[L:2010:10 art. 30] «Los sujetos obligados adoptarán las medidas adecuadas para mantener la confidencialidad sobre la identidad de los empleados, directivos o agentes que hayan realizado una comunicación» «El representante a que se refiere el artículo 26 ter será la persona que comparecerá en toda clase de procedimientos administrativos o judiciales» -/
def mayNameEmployee : AskingForName → Option Bool
  | .client | .colleague => some false
  | .proceedings => none

/-- Must the employee be told what was decided on the operation? [RD:2014:304 art. 25] «la decisión final adoptada sobre si procede o no la comunicación por indicio de la operación, será puesta en conocimiento del comunicante.» -/
def tellEmployeeDecision (operationCameFromEmployee : Bool) : Bool := operationCameFromEmployee

/-- What the firm does after the special examination. -/
structure AfterExamination where
  /-- The report goes to the authority. -/
  report : Bool
  /-- Extra measures against the risk, at once, weighed so that the client is not warned by them. -/
  extraMeasures : Bool
  /-- The report says whether the relation goes on or ends, and why. -/
  sayWhetherRelationGoesOn : Bool
  /-- Reasons written in the file, also when nothing is reported. -/
  reasonsWritten : Bool
  deriving DecidableEq, Repr

/-- [RD:2014:304 art. 26] «se efectuará sin dilación la comunicación por indicio» «el sujeto obligado adoptará inmediatamente medidas adicionales de gestión y mitigación del riesgo, que deberán tomar en consideración el riesgo de revelación.» «se incluirá información sobre la decisión adoptada o que previsiblemente se adoptará por el sujeto obligado respecto a la continuación o interrupción de la relación de negocios» [RD:2014:304 art. 25] «haciéndose constar la motivación en el expediente de examen especial.»
Neither text orders the end of the relation: the firm decides and gives its reasons. -/
def afterExamination (signsFound : Bool) : AfterExamination :=
  ⟨signsFound, signsFound, signsFound, true⟩

/-- What a report holds in every case. [L:2010:10 art. 18] «Relación e identificación de las personas físicas o jurídicas que participan en la operación y concepto de su participación en ella.» «Actividad conocida de las personas físicas o jurídicas que participan en la operación» «Relación de operaciones vinculadas y fechas a que se refieren» «Gestiones realizadas por el sujeto obligado comunicante para investigar la operación comunicada.» «Exposición de las circunstancias de toda índole de las que pueda inferirse el indicio o certeza» -/
structure Report where
  persons : Bool
  knownActivity : Bool
  linkedOperations : Bool
  ownInquiries : Bool
  circumstances : Bool
  /-- See `AfterExamination`. -/
  futureOfRelation : Bool
  /-- A structured special examination came before it. -/
  examinedBefore : Bool
  deriving DecidableEq, Repr

inductive Reception where
  | complete
  /-- Sent back with the reasons and what is still to be examined. -/
  | sentBack
  | incomplete
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 18] «En los casos en que el Servicio Ejecutivo de la Comisión estime que el examen especial realizado resulta insuficiente, devolverá la comunicación al sujeto obligado» -/
def Report.received (r : Report) (examinationEnough : Bool) : Reception :=
  if !(r.persons && r.knownActivity && r.linkedOperations && r.ownInquiries && r.circumstances && r.futureOfRelation) then .incomplete
  else if r.examinedBefore && examinationEnough then .complete else .sentBack

/-- How an operation that was only tried is entered. [L:2010:10 art. 18] «En el caso de operaciones meramente intentadas, el sujeto obligado registrará la operación como no ejecutada, comunicando al Servicio Ejecutivo de la Comisión la información que se haya podido obtener.» -/
inductive Entry where
  | executed | notExecuted
  deriving DecidableEq, Repr

def entryOf (onlyTried : Bool) : Entry := if onlyTried then .notExecuted else .executed

/-- An entry of the register of special examinations. [RD:2014:304 art. 25] «por orden cronológico, se recogerán para cada expediente de examen especial realizado, entre otros datos, sus fechas de apertura y cierre, el motivo que generó su realización, una descripción de la operativa analizada, la conclusión alcanzada tras el examen y las razones en que se basa. Asimismo se hará constar la decisión sobre su comunicación o no» -/
structure ExaminationEntry where
  opened : Date
  closed : Date
  /-- The day of the decision whether to report. -/
  decided : Date
  /-- The day of the report, if one was made. -/
  reported : Option Date
  reasonDescriptionConclusion : Bool
  deriving DecidableEq, Repr

/-- The dates of an entry in their order: opened before closed, decided after it was opened, reported after the decision. The text does not say whether the file is closed before or after the decision. -/
def ExaminationEntry.consistent (e : ExaminationEntry) : Bool :=
  decide (e.opened ≤ e.closed) && decide (e.opened ≤ e.decided) && e.reasonDescriptionConclusion && (match e.reported with | none => true | some r => decide (e.decided ≤ r))

/-- An examination that ends without a report still leaves written reasons. -/
theorem reasons_also_when_nothing_reported : (afterExamination false).reasonsWritten = true ∧ (afterExamination false).report = false := by decide

/-- The employee learns the decision, while the client may not learn even that there was an examination. -/
theorem employee_yes_client_no (s : Seat) : tellEmployeeDecision true = true ∧ mayTell .client s = false := ⟨rfl, rfl⟩

/-! ## Stopping an operation or an account

A firm itself abstains from executing (`MoneyLaundering.execution`). The authority may order more. -/

/-- What is stopped. -/
inductive Target where
  | transaction
  /-- A bank, payment or crypto-asset account, or the whole relation. -/
  | accountOrRelation
  deriving DecidableEq, Repr

inductive Origin where
  /-- A report of a firm under article 19: it executed or abstained and reported at once. -/
  | reportOfFirm (notified : Date)
  | ownAnalysis
  | policeRequest
  /-- The financial intelligence unit of another member state. -/
  | unitOfMemberState
  /-- `reciprocityAndSecrecy`: a treaty or reciprocity covers it, and that authority is bound to the same secrecy (article 48 bis.2). -/
  | unitOfThirdState (reciprocityAndSecrecy : Bool)
  deriving DecidableEq, Repr

/-- First day of the general power to stop. -/
def newPowerFrom : Date := ⟨2027, 1, 25⟩

/-- Is there a power of the *Servicio Ejecutivo* to stop this on `today`? Until 24 January 2027 only for a transaction under way, and only when the unit of another member state asks. `signs`: there are signs of laundering or of the financing of terrorism; both wordings ask for them.
[L:2010:10@2026-12-29 art. 48-bis] «A requerimiento de la Unidad de Inteligencia Financiera de otro Estado miembro de la Unión Europea, el Servicio Ejecutivo de la Comisión estará facultado para suspender una transacción en curso, cuando concurran indicios de blanqueo de capitales o financiación del terrorismo»
[L:2010:10@2027-01-25 art. 46-bis] «Cuando, a juicio del Servicio Ejecutivo de la Comisión, concurran indicios de que una transacción en curso, una cuenta bancaria de pago o de criptoactivos o una relación de negocios podría estar relacionada con el blanqueo de capitales o la financiación del terrorismo, podrá suspender o no autorizar la transacción, el uso de la cuenta o la relación de negocios» «podrán ejecutarse también a solicitud de las Fuerzas y Cuerpos de Seguridad, así como a petición de la Unidad de Inteligencia Financiera de otro Estado miembro de la Unión Europea o de un tercer Estado en virtud de los principios recogidos en el artículo 48 bis.2» -/
def mayBeStopped (t : Target) (o : Origin) (signs : Bool) (today : Date) : Bool :=
  signs && if today < newPowerFrom then t == .transaction && o == .unitOfMemberState else o != .unitOfThirdState false

/-- Last day on which the order can be given after a report under article 19, for a transaction. The sentence stands in the paragraph on transactions; for accounts and relations none names a day. Before 25 January 2027 there is no such order. [L:2010:10@2027-01-25 art. 46-bis] «deberá imponer la orden de suspensión en el plazo máximo de tres días hábiles desde la notificación de la comunicación.» Otherwise there is no number of days, so `none`: «se deberá ordenar la suspensión lo antes posible.» -/
def orderBy (p : Place) : Target → Origin → Option Date
  | .transaction, .reportOfFirm notified => if notified < newPowerFrom then none else some (adminDaysExpiry p notified 3)
  | _, _ => none

/-- Last day of the stop, counted from the day of the order; the wording of that day governs it, READING, for no transitional rule speaks of orders that run on 25 January 2027. A court may ratify or prolong it if the prosecutor asks before that day.
[L:2010:10@2027-01-25 art. 46-bis] «La suspensión o no autorización de transacciones en curso no podrá ser superior a diez días hábiles.» «no podrá ser superior a cinco días hábiles, debiéndose levantar antes en caso de que ya no sea necesaria»
[L:2010:10@2026-12-29 art. 48-bis] «será efectiva por un periodo máximo de un mes.» -/
def stoppedUntil (p : Place) (t : Target) (ordered : Date) : Date :=
  if ordered < newPowerFrom then civilExpiry ordered (.months 1)
  else match t with
    | .transaction => adminDaysExpiry p ordered 10
    | .accountOrRelation => adminDaysExpiry p ordered 5

/-- May the firm execute again on `today`? [L:2010:10@2027-01-25 art. 46-bis] «Transcurridos los plazos previstos en los apartados 2 y 3 cesará la suspensión, salvo que fuera ratificada o prorrogada judicialmente a solicitud del Ministerio Fiscal.» [L:2010:10@2026-12-29 art. 48-bis] «Transcurrido dicho plazo, cesará la suspensión salvo que fuera ratificada o prorrogada judicialmente a solicitud del Ministerio Fiscal.»
The end of the stop does not lift the duty of the firm itself to abstain: see `MoneyLaundering.execution`. -/
def stopEnded (p : Place) (t : Target) (ordered today : Date) (liftedEarlier prolongedByCourt : Bool) : Bool :=
  liftedEarlier || (!prolongedByCourt && decide (stoppedUntil p t ordered < today))

/-- Is the firm that obeys the order liable to its client for the delay? [L:2010:10@2027-01-25 art. 46-bis] «no acarreará responsabilidad de ningún tipo para el Servicio Ejecutivo de la Comisión, sus directivos o empleados, ni tampoco para los sujetos obligados cuando actúen en cumplimiento de una orden» Only for an order that keeps to the article: [L:2010:10@2027-01-25 art. 46-bis] «cuando haya sido acordada de conformidad con lo establecido en el presente artículo» Before that day no text on the order itself says so: `none`. -/
def liableForObeying (ordered : Date) (orderKeepsToTheArticle : Bool) : Option Bool :=
  if ordered < newPowerFrom || !orderKeepsToTheArticle then none else some false

/-- FINDING: on request of another member state, a single transaction can be stopped for one month until 24 January 2027 and for ten working days from the next day on, while the power itself becomes far wider. -/
theorem shorter_stop_wider_power :
    stoppedUntil .plain .transaction ⟨2027, 1, 22⟩ = ⟨2027, 2, 22⟩ ∧ stoppedUntil .plain .transaction ⟨2027, 1, 25⟩ = ⟨2027, 2, 8⟩ ∧
    mayBeStopped .accountOrRelation .ownAnalysis true ⟨2027, 1, 22⟩ = false ∧ mayBeStopped .accountOrRelation .ownAnalysis true ⟨2027, 1, 25⟩ = true := by decide

/-- Today a Spanish suspicion alone lets the authority stop nothing by this act: the firm's own abstention is the only brake. -/
theorem today_only_the_firm_brakes (t : Target) :
    mayBeStopped t .ownAnalysis true ⟨2026, 12, 29⟩ = false ∧ execution true false false = .abstain := by cases t <;> decide

/-! ## Money of designated persons -/

/-- Where a restrictive measure comes from. -/
inductive Measure where
  /-- Regulation of the Union or agreement of the council of ministers. -/
  | unionOrMinisters
  /-- A resolution of the Security Council that the Union has not taken over (yet). `treasuryKeepsIt`: the director general of the Treasury resolved to keep it. -/
  | securityCouncilOnly (treasuryKeepsIt : Bool)
  deriving DecidableEq, Repr

/-- Is the money frozen on `today`? The wording is that in force since 22 March 2026. `humanitarian`: the use falls under the humanitarian exception of the resolutions of the Security Council, a question for those texts. It binds everybody, not only the obliged subjects, from the designation on, without an order to the holder of the money.
[L:2010:10 art. 42] «serán de obligada aplicación para cualquier persona física o jurídica con efectos inmediatos desde el momento en que se produzca la designación, sin perjuicio de la observancia de la excepción humanitaria prevista en las Resoluciones del Consejo de Seguridad de Naciones Unidas.» «En el caso de no adoptarse tal designación por parte de la Unión Europea en el plazo de un mes, el mantenimiento de la obligación de congelación o bloqueo requerirá resolución expresa»
[RD:2014:304 art. 48] «dicha medida de congelación se llevará a cabo de forma inmediata por cualquier persona física o jurídica.» -/
def frozen (m : Measure) (humanitarian : Bool) (designated today : Date) : Bool :=
  !humanitarian && decide (designated ≤ today) && match m with
    | .unionOrMinisters => true
    | .securityCouncilOnly keeps => keeps || decide (today ≤ civilExpiry designated (.months 1))

/-- May anybody pay to, or put goods or financial services at the disposal of, a designated person meanwhile? The measure has two halves: what he has is frozen, and nothing new may reach him. `bans`: the measure at hand holds the second half too, as a rule.
[L:2010:10 art. 42] «la congelación o bloqueo de fondos u otros activos así como la prohibición de puesta a disposición de fondos y otros activos, recursos económicos o servicios financieros» -/
def mayProvideFunds (m : Measure) (bans humanitarian : Bool) (designated today : Date) : Bool := !(bans && frozen m humanitarian designated today)

/-- Which money. [RD:2014:304 art. 48] «todos los fondos y recursos económicos cuya propiedad, control o tenencia corresponda a personas, entidades u organismos» -/
def reachedByFreeze (owns controls holds : Bool) : Bool := owns || controls || holds

/-- Must it be written to the Treasury at once? [RD:2014:304 art. 48] «La congelación o bloqueo realizado será inmediatamente comunicado por parte de los sujetos obligados recogidos en el artículo 2.1» -/
def mustTellTreasury (obligedSubject : Bool) : Bool := obligedSubject

/-- Who can start the release of frozen money, and who grants it. The bank cannot release it on its own. [RD:2014:304 art. 49] «La Dirección General del Tesoro y Política Financiera, a través de la Subdirección General de Inspección y Control de Movimientos de Capitales, podrá autorizar la liberación» «se realizará, a instancias del titular de los fondos o recursos económicos congelados o bloqueados, por la entidad depositaria de aquéllos» -/
structure ReleaseRequest where
  askedByHolder : Bool
  sentByDepositary : Bool
  /-- The regulation or agreement foresees a release in this case. -/
  conditionsMet : Bool
  deriving DecidableEq, Repr

def ReleaseRequest.mayBeGranted (r : ReleaseRequest) : Bool := r.askedByHolder && r.sentByDepositary && r.conditionsMet

/-- Last day to notify the decision on a release, or on a transfer that needs leave. [RD:2014:304 art. 49] «debiendo notificarse la resolución en el plazo máximo de seis meses desde la solicitud.» [RD:2014:304 art. 47] «deberá resolverse y notificarse en el plazo de seis meses desde la solicitud» -/
def decisionBy (p : Place) (requested : Date) : Date := adminExpiry p requested (.months 6)

/-- Leave for a transfer under countermeasures: the financial institution asks, not the client. [RD:2014:304 art. 47] «la solicitud se realizará por la entidad financiera que emita o reciba la transferencia de fondos a autorizar.» «Se denegará la autorización cuando existan medidas de congelación de fondos acordadas contra alguna de las personas o entidades intervinientes en la transferencia o cuando el objeto de la misma contravenga las prohibiciones» -/
def transferLeaveRefused (partyFrozen objectForbidden : Bool) : Bool := partyFrozen || objectForbidden

/-- What the register of accounts (*Fichero de Titularidades Financieras*) is for. [RD:2014:304 art. 50] «creado con la finalidad de prevenir e impedir el blanqueo de capitales y la financiación del terrorismo.» -/
def accountsRegisterServes (preventionOfLaunderingOrTerrorism : Bool) : Bool := preventionOfLaunderingOrTerrorism

/-- A designation by the Security Council alone runs out after a month if the Treasury is silent. -/
theorem silent_treasury_frees :
    frozen (.securityCouncilOnly false) false ⟨2026, 10, 1⟩ ⟨2026, 11, 1⟩ = true ∧ frozen (.securityCouncilOnly false) false ⟨2026, 10, 1⟩ ⟨2026, 11, 2⟩ = false ∧
    frozen (.securityCouncilOnly true) false ⟨2026, 10, 1⟩ ⟨2026, 11, 2⟩ = true := by decide

/-- A payment to a person designated by the Union is forbidden from the day of the designation, unless the humanitarian exception covers it. -/
theorem no_payment_to_the_designated (d : Date) :
    mayProvideFunds .unionOrMinisters true false d d = false ∧ mayProvideFunds .unionOrMinisters true true d d = true := by
  have h : d ≤ d := Int.le_refl _
  simp [mayProvideFunds, frozen, h]

/-! ## Worked cases -/

/-- A firm reports a transaction on Tuesday 2 February 2027: the order must come by Friday 5 February. An account stopped that day is free again on Saturday 13 February. -/
example : orderBy .plain .transaction (.reportOfFirm ⟨2027, 2, 2⟩) = some ⟨2027, 2, 5⟩ ∧ orderBy .plain .accountOrRelation (.reportOfFirm ⟨2027, 2, 2⟩) = none ∧ stoppedUntil .plain .accountOrRelation ⟨2027, 2, 5⟩ = ⟨2027, 2, 12⟩ ∧
    stopEnded .plain .accountOrRelation ⟨2027, 2, 5⟩ ⟨2027, 2, 13⟩ false false = true := by decide

/-- A shared system told to the commission on 1 June may begin on 31 July, not on 30 July. -/
example : (SharedSystem.mk true false ⟨2026, 6, 1⟩ ⟨2026, 7, 31⟩).lawful = some true ∧ (SharedSystem.mk true false ⟨2026, 6, 1⟩ ⟨2026, 7, 30⟩).lawful = some false := by decide

end SpanishLaw.Business.MoneyLaunderingInformation
