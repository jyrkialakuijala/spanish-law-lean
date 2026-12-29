import SpanishLaw.Business.ClientClassification
import SpanishLaw.Core.Days

/-!
# Information to clients, costs, recordings, tariffs and standard contracts

What the client is told before the contract, how costs are shown, how paper may be replaced by electronic form, how calls are recorded and how long the
records are kept, periodic reports, tariffs that must be public, the contracts of custody and portfolio management with retail clients.

COVERS L:2023:6 177, 197, 200-202, 210
COVERS RD:2023:813 90, 96, 118-119, 143-145
COVERS BOE-A-2010-9961 1-9
LEFT OUT RD:2023:813 96: durable medium other than paper, by article 3 of Delegated Regulation (EU) 2017/565
LEFT OUT RD:2023:813 145: list of costs by article 50 of the same regulation
LEFT OUT RD:2023:813 119: empowers the minister, who used the power of the decree before in Orden EHA/1665/2010
LEFT OUT BOE-A-2010-9961 1, 8: list of foreign entities bound, control of the contracts by the commission
LEFT OUT BOE-A-2010-9961 2: contents of the brochure of tariffs
The notice to the client of a fall of 10 % in a managed portfolio or in a leveraged position is in article 62 of Delegated Regulation (EU) 2017/565; no Spanish text read
here repeats it. Nor do they repeat the intervals of the periodic statements. Reports on suitability are in `Business/SuitabilityAppropriateness`.
None of these articles of the decree is in the list for banks (article 22.3) or for fund managers (article 23): for them the functions built on articles 90, 118 and
143 to 145 answer `none`, or keep only what the law itself says. The order on tariffs and contracts binds investment firms, banks and fund managers alike, with retail clients.
-/

namespace SpanishLaw.Business.ClientInformation

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ClientClass Service ProviderKind)

/-! ## Fair information -/

/-- [L:2023:6 art. 197] «actuarán con honestidad, imparcialidad y profesionalidad, en el mejor interés de su clientela» [L:2023:6 art. 200] «Toda información dirigida a la clientela, incluida la de carácter publicitario, deberá ser imparcial, clara y no engañosa. Las comunicaciones publicitarias
    deberán ser identificables con claridad como tales.» -/
structure Message where
  fairClearNotMisleading : Bool
  advertising : Bool
  identifiableAsAdvertising : Bool
  deriving DecidableEq, Repr

def Message.lawful (m : Message) : Bool := m.fairClearNotMisleading && (!m.advertising || m.identifiableAsAdvertising)

/-! ## Before the service -/

/-- What an adviser tells in good time before it advises. [RD:2023:813 art. 143] «Si el asesoramiento se presta de forma independiente o no» «si el asesoramiento se basa en un análisis
    general o más restringido de los diferentes tipos de instrumentos financieros» «si la empresa de servicios de inversión proporcionará al cliente una evaluación periódica de la
    idoneidad de los instrumentos financieros recomendados para ese cliente» -/
structure AdviceNotice where
  independentOrNot : Bool
  breadthOfAnalysis : Bool
  linksWithProviders : Bool
  periodicAssessmentOrNot : Bool
  deriving DecidableEq, Repr

def AdviceNotice.complete (n : AdviceNotice) (k : ProviderKind) : Option Bool :=
  if k.decreeBinds 143 then some (n.independentOrNot && n.breadthOfAnalysis && n.linksWithProviders && n.periodicAssessmentOrNot) else none

/-- What every client is told in good time. [L:2023:6 art. 200] «se le proporcionará con suficiente antelación información conveniente con respecto a la empresa de servicios de inversión,
    los instrumentos financieros y las estrategias de inversión propuestas, los centros de ejecución de órdenes y todos los costes y gastos asociados» [L:2023:6 art. 201] «deberá incluir
    orientaciones y advertencias apropiadas sobre los riesgos asociados a tales instrumentos o estrategias» [RD:2023:813 art. 143] «si el instrumento financiero está pensado para clientes
    minoristas o profesionales» -/
structure ServiceNotice where
  firm : Bool
  instrumentsAndStrategies : Bool
  risks : Bool
  intendedForRetailOrProfessional : Bool
  venues : Bool
  costs : Bool
  inGoodTime : Bool
  deriving DecidableEq, Repr

/-- Whether the duties on costs reach the client. [RD:2023:813 art. 143] «Los requisitos establecidos en el apartado 1, letra c), no se aplicarán a los servicios prestados a clientes
    profesionales distintos del asesoramiento en materia de inversión y la gestión de carteras.» That exception is in the decree: the client of a bank or fund manager has the rule of the
    law, «todos los costes y gastos asociados», without it. -/
def costsOwed (k : ProviderKind) (c : ClientClass) (s : Service) : Bool :=
  match c with
  | .retail => true
  | .professional => !k.decreeBinds 143 || s == .advice || s == .portfolioManagement
  | .eligibleCounterparty => false

def ServiceNotice.complete (n : ServiceNotice) (k : ProviderKind) (c : ClientClass) (s : Service) : Bool :=
  c == .eligibleCounterparty ||
    (n.firm && n.instrumentsAndStrategies && n.risks && (n.intendedForRetailOrProfessional || !k.decreeBinds 143) && n.venues && n.inGoodTime &&
      (n.costs || !costsOwed k c s))

/-- Bank bonds beside deposits. [L:2023:6 art. 201] «En el caso de valores distintos de acciones emitidos por una entidad de crédito, la información que se entregue a los inversores deberá
    incluir información adicional para destacar al inversor las diferencias de estos productos y los depósitos bancarios ordinarios en términos de rentabilidad, riesgo y liquidez.» -/
def depositComparisonDue (issuerIsBank share : Bool) : Bool := issuerIsBank && !share

/-! ## Reports on the service given -/

/-- Reports after the contract. [L:2023:6 art. 202] «proporcionará a la clientela en un soporte duradero informes adecuados sobre el servicio prestado. Dichos informes incluirán comunicaciones
    periódicas a sus clientes» «e incluirán, en su caso, los costes de las operaciones y servicios realizados por cuenta del cliente» -/
structure ServiceReports where
  inDurableMedium : Bool
  periodic : Bool
  costsOfOperations : Bool
  /-- [L:2023:6 art. 202] «Las empresas llevarán un registro de las comunicaciones a los clientes» -/
  registerKept : Bool
  deriving DecidableEq, Repr

/-- A professional has them only if it asked: [L:2023:6 art. 202] «no se aplicarán a servicios prestados a clientes profesionales salvo que estos informen en formato electrónico o en papel a la
    empresa de que desean beneficiarse de los derechos previstos en esas disposiciones». A counterparty has none by article 196. How often is not said by the Spanish texts. -/
def ServiceReports.lawful (r : ServiceReports) (c : ClientClass) (professionalAsked : Bool) : Bool :=
  let owed := c == .retail || (c == .professional && professionalAsked)
  !owed || (r.inDurableMedium && r.periodic && r.costsOfOperations && r.registerKept)

/-! ## Costs -/

/-- Costs of an investment in cents. -/
structure Costs where
  services : NatCents
  ancillaryServices : NatCents
  advice : NatCents
  instrument : NatCents
  /-- Payments that third parties make or get. -/
  thirdPartyPayments : NatCents
  deriving DecidableEq, Repr

/-- The one figure that the client must see. [RD:2023:813 art. 143] «La información sobre todos los costes y gastos, incluidos los relacionados con el servicio de inversión y el instrumento
    financiero, que no sean causados por la existencia de un riesgo de mercado subyacente, estará agregada de forma que el cliente pueda comprender el coste total, así como el efecto
    acumulativo sobre el rendimiento de la inversión» «así como cualesquiera pagos relacionados con terceros». Payments of third parties that are already inside another item are entered
    once. -/
def Costs.total (c : Costs) : NatCents := c.services + c.ancillaryServices + c.advice + c.instrument + c.thirdPartyPayments

/-- How the costs were shown. -/
structure CostNotice where
  shownTotal : NatCents
  cumulativeEffectOnReturn : Bool
  clientAskedForBreakdown : Bool
  breakdownGiven : Bool
  deriving DecidableEq, Repr

/-- A breakdown is owed when asked for, the total always. [RD:2023:813 art. 143] «facilitándose, a solicitud del cliente, un desglose por conceptos» `none` for banks and fund managers, whose detail is in article 50 of the European regulation. -/
def CostNotice.lawful (n : CostNotice) (c : Costs) (k : ProviderKind) : Option Bool :=
  if k.decreeBinds 143 then some (n.shownTotal == c.total && n.cumulativeEffectOnReturn && (!n.clientAskedForBreakdown || n.breakdownGiven)) else none

/-- Last day for the next periodic notice of costs, when there is one to give. [RD:2023:813 art. 143] «Cuando proceda, esta información se facilitará al cliente de manera
    periódica, y como mínimo una vez al año, durante toda la vida de la inversión.» -/
def nextCostNoticeBy (k : ProviderKind) (previous : Date) : Option Date := if k.decreeBinds 143 then some (previous.addYears 1) else none

/-- Costs told after a contract at a distance. -/
structure DistanceSale where
  /-- The means of communication makes delivery beforehand impossible. -/
  deliveryImpossible : Bool
  offeredDelay : Bool
  clientConsented : Bool
  withoutUndueDelayAfter : Bool
  /-- The client could hear the information on the telephone before the operation. -/
  offeredByTelephone : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 143] «sin demora indebida tras la conclusión de la operación, siempre y cuando concurran las condiciones siguientes: a) La empresa de servicios de inversión ha dado al
    cliente la opción de demorar la conclusión de la operación hasta que el cliente haya recibido la información, y b) el cliente ha consentido en recibir la información sin retraso indebido
    después de la conclusión de la operación» «deben ofrecer a la clientela la posibilidad de recibir esta información por teléfono con carácter previo a la conclusión de la operación» -/
def DistanceSale.costsMayFollow (d : DistanceSale) (k : ProviderKind) : Option Bool :=
  if !k.decreeBinds 143 then none else some <| d.deliveryImpossible && d.offeredDelay && d.clientConsented && d.withoutUndueDelayAfter && d.offeredByTelephone

/-! ## Paper and electronic form -/

/-- The form due. [L:2023:6 art. 200] «en formato electrónico, entendiendo por tal un soporte duradero distinto al papel, salvo cuando el cliente o cliente potencial sea un cliente minorista
    que haya solicitado recibir la información en papel, en cuyo caso esa información se proporcionará en papel de forma gratuita» This is in the law and binds every provider, for potential clients too. -/
def paperOwed (c : ClientClass) (askedForPaper : Bool) : Bool := c == .retail && askedForPaper

/-- What may be charged for paper to a retail client who asked for it. -/
def paperCharge (c : ClientClass) (askedForPaper : Bool) (tariff : NatCents) : NatCents := if paperOwed c askedForPaper then 0 else tariff

/-- First day on which a retail client who got paper may get electronic form instead. [RD:2023:813 art. 144] «salvo cuando el cliente o cliente potencial sea un cliente minorista
    o cliente minorista potencial que haya solicitado recibir la información en papel» «al menos ocho semanas antes de mandar la información en formato electrónico» -/
def electronicFrom (noticeGiven : Date) : Date := noticeGiven.addDays 56

/-- The change of a client who got paper. [RD:2023:813 art. 144] «se producirá un cambio automático al formato electrónico siempre que no se solicite la continuación de la provisión de
    información en papel en el mencionado plazo de ocho semanas» «No es necesario informar a los clientes minoristas existentes que ya reciben la información […] en formato electrónico.» Whoever asked to keep paper keeps it with every provider; the notice of eight weeks is written for those under the decree. -/
def mayStopPaper (k : ProviderKind) (noticeGiven : Option Date) (saidThatPaperMayGoOn saidThatChangeIsAutomatic clientAskedToKeepPaper : Bool) (day : Date) : Option Bool :=
  if clientAskedToKeepPaper then some false
  else if !k.decreeBinds 144 then none
  else match noticeGiven with
    | none => some false
    | some n => some (saidThatPaperMayGoOn && saidThatChangeIsAutomatic && decide (electronicFrom n ≤ day))

/-! ## Recording of conversations -/

/-- A conversation or electronic message. -/
structure Conversation where
  /-- About dealing on own account or about reception, transmission or execution of orders of clients. -/
  aboutOrdersOrOwnAccount : Bool
  /-- It led to no operation, but was meant to. -/
  intendedToLeadToOperation : Bool
  ledToOperation : Bool
  /-- Over equipment given or allowed by the firm. -/
  firmEquipment : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 90] «figurarán también aquellas cuya intención sea dar lugar a operaciones realizadas en el marco de una negociación por cuenta propia o en la prestación de servicios que
    estén relacionados con la recepción, transmisión y ejecución de órdenes de clientes, incluso si esas conversaciones o comunicaciones no dieran lugar a la realización de tales
    operaciones» -/
def Conversation.mustBeRecorded (c : Conversation) : Bool := c.aboutOrdersOrOwnAccount && (c.ledToOperation || c.intendedToLeadToOperation)

/-- Private telephones and messengers. [RD:2023:813 art. 90] «tomará todas las medidas razonables para impedir que el personal empleado o una persona contratada realice, envíe o reciba
    llamadas telefónicas o comunicaciones electrónicas en material de su propiedad que la empresa no pueda registrar o copiar» -/
def deviceAllowed (ownedByStaff firmCanRecord : Bool) : Bool := !ownedByStaff || firmCanRecord

/-- Whether an order may be taken by telephone. [RD:2023:813 art. 90] «no prestarán por teléfono servicios ni ejercerán actividades de inversión con aquella clientela a la que no hayan
    notificado por adelantado la grabación de sus comunicaciones o conversaciones telefónicas» «Dicha notificación podrá realizarse una sola vez, antes de la prestación de servicios de
    inversión a clientes nuevos y actuales.» The text asks for notice, not for consent. For a bank `none`: the law has it only as a matter that the regulations will order ([L:2023:6 art. 177] «Reglamentariamente se
    desarrollará la obligación prevista en este artículo, que incluirá, al menos, los siguientes aspectos»), and article 90 of the decree is not in the list for banks. -/
def telephoneOrderAllowed (k : ProviderKind) (notifiedInAdvance recorded : Bool) : Option Bool :=
  if k.decreeBinds 90 then some (notifiedInAdvance && recorded) else none

inductive OrderChannel where
  | telephone
  | post
  | fax
  | email
  /-- Meeting face to face. -/
  | meeting
  deriving DecidableEq, Repr

/-- The proof needed by channel. [RD:2023:813 art. 90] «tales comunicaciones deberán hacerse en un soporte duradero, como correo postal, fax, correo electrónico, o documentación de órdenes de
    clientes formuladas en reuniones» «el contenido de conversaciones pertinentes cara a cara con un cliente podrá registrarse por escrito en actas o notas» -/
def orderProofOk (k : ProviderKind) (c : OrderChannel) (notified recorded writtenMinutes : Bool) : Option Bool :=
  if !k.decreeBinds 90 then none else match c with
  | .telephone => telephoneOrderAllowed k notified recorded
  | .post | .fax | .email => some true
  | .meeting => some writtenMinutes

/-- Last day on which a record must still be kept. [RD:2023:813 art. 90] «se conservarán durante un período de cinco años desde el momento de su generación y, cuando la CNMV lo solicite,
    durante un período de siete años y se pondrán a disposición de aquella clientela que lo solicite» [L:2023:6 art. 177] «durante un período de hasta siete años» The longer time is counted
    from the making of the record too, not from the request; the law says up to seven, the decree seven. The five years are in the law too and so bind banks and fund managers. -/
def recordKeptUntil (made : Date) (commissionAsked : Bool) : Date := made.addYears (if commissionAsked then 7 else 5)

/-- Who may ask for a record. The client may, at any time while it is kept, without giving a reason. -/
def clientMayHaveRecord (made day : Date) (commissionAsked : Bool) : Bool := decide (day ≤ recordKeptUntil made commissionAsked)

/-! ## Contracts -/

/-- Services with a retail client for which the standard contract is compulsory. [BOE-A-2010-9961 art. 5] «Será necesaria la utilización de un contrato-tipo para prestar los siguientes servicios: a)
    Gestión de carteras. b) Custodia y administración de instrumentos financieros. c) Aquellos otros servicios o supuestos en los que, por estimar conveniente su normalización, la CNMV
    determine» -/
def standardContractRequired (retail portfolioManagement custody determinedByCommission : Bool) : Bool :=
  retail && (portfolioManagement || custody || determinedByCommission)

/-- What the compulsory contracts must deal with, where it applies. [BOE-A-2010-9961 art. 6] «a) La salvaguarda de los instrumentos financieros y los fondos, b) La utilización de los
    instrumentos financieros de los clientes, c) El depósito de fondos de los clientes, d) Mención al fondo de garantía, e) Mención al régimen de incentivos, f) Mención a la evaluación de la
    idoneidad o conveniencia del cliente» «g) La puesta a disposición de valores y fondos de los clientes.» The commission fixes the wording of each. -/
inductive ContractTopic where
  | safeguarding
  | useOfInstruments
  | depositOfFunds
  | guaranteeFund
  | inducements
  | suitabilityOrAppropriateness
  | returnOfSecuritiesAndFunds
  deriving DecidableEq, Repr

def topics : List ContractTopic :=
  [.safeguarding, .useOfInstruments, .depositOfFunds, .guaranteeFund, .inducements, .suitabilityOrAppropriateness, .returnOfSecuritiesAndFunds]

/-- `applicable` are the topics that matter for the contract at hand, `dealtWith` those in its text. -/
def standardContractComplete (applicable dealtWith : List ContractTopic) : Bool := applicable.all dealtWith.contains

/-- The custody contract contains the opening of the securities account. [BOE-A-2010-9961 art. 5] «ésta operación deberá incluirse dentro del contrato-tipo de custodia y administración de instrumentos
    financieros» Tariffs and contracts are open to all: [BOE-A-2010-9961 art. 9] «en todas sus oficinas y representaciones y en su página web». -/
def publicationComplete (inAllOffices onWebPage : Bool) : Bool := inAllOffices && onWebPage

/-- The register of contracts. [L:2023:6 art. 210] «deberán crear un registro que incluya los acuerdos en los que se establezca, por escrito y en papel o en cualquier otro soporte duradero, los
    derechos y obligaciones esenciales de la empresa y del cliente, así como las condiciones en las que la empresa de servicios de inversión prestará servicios al cliente» [RD:2023:813 art. 118]
    «podrán incluirse mediante una referencia a otros documentos o textos legales» -/
def agreementFormOk (writtenOrDurable essentialRightsStatedOrReferredTo inRegister : Bool) : Bool :=
  writtenOrDurable && essentialRightsStatedOrReferredTo && inRegister

/-- Contract of portfolio management with a retail client. [BOE-A-2010-9961 art. 7] «Descripción pormenorizada de los criterios generales de inversión» «Deberá constar la autorización del cliente en
    forma separada sobre cada uno de dichos valores, instrumentos o tipos de operación.» «Identificación concreta de las cuentas de valores y de efectivo afectas a la gestión.» «El
    procedimiento a seguir para que el cliente pueda modificar los criterios generales de inversión.» -/
structure Mandate where
  criteria : Bool
  separateAuthorisationForEachType : Bool
  accountsIdentified : Bool
  procedureToChangeCriteria : Bool
  conflictsPolicyMentioned : Bool
  evaluationMethod : Bool
  returnOfAssetsAtEnd : Bool
  /-- Promises individual and discretionary management. -/
  individualManagementPromised : Bool
  /-- Says that the manager needs authorisation for deals in its own house above a quarter. -/
  priorAuthorisationMentioned : Bool
  /-- States the ceiling of what may be managed. -/
  ceilingStated : Bool
  delegated : Bool
  /-- The client is told of the delegation and that the manager's liability is not less. -/
  delegationToldWithFullLiability : Bool
  /-- Says that the client may end the contract only at certain dates or with a penalty. -/
  terminationRestricted : Bool
  deriving DecidableEq, Repr

/-- [BOE-A-2010-9961 art. 7] «los clientes conservarán en todo momento la facultad de resolverlo unilateralmente, sin perjuicio del derecho de la entidad a percibir las comisiones por las operaciones
    realizadas pendientes de liquidar en el momento de la resolución del contrato y otros gastos pactados contractualmente» «la delegación no disminuirá la responsabilidad del gestor de carteras» -/
def Mandate.lawful (m : Mandate) : Bool :=
  m.criteria && m.separateAuthorisationForEachType && m.accountsIdentified && m.procedureToChangeCriteria && m.conflictsPolicyMentioned && m.evaluationMethod &&
    m.individualManagementPromised && m.priorAuthorisationMentioned && m.ceilingStated && (!m.delegated || m.delegationToldWithFullLiability) && m.returnOfAssetsAtEnd && !m.terminationRestricted

/-- Whether the manager needs the client's authorisation before it buys an instrument of its own house: issued by it or its group, a fund that it manages, one that the group underwrites or
    places, or one bought from the own account of the group. [BOE-A-2010-9961 art. 7] «cuando, por sí, o sumadas a las posiciones de esos mismos valores o instrumentos financieros ya existentes en
    la cartera gestionada de un cliente, pueda representar más de un 25 por 100 del importe total de la cartera gestionada» Exactly a quarter needs none by this rule. -/
def priorAuthorisationNeeded (ownHouse : Bool) (held purchase portfolio : NatCents) : Bool :=
  ownHouse && decide (portfolio < (held + purchase) * 4)

/-- The most that may be managed. [BOE-A-2010-9961 art. 7] «no podrá superar en ningún momento, salvo en los supuestos y límites que establezca la CNMV, la suma de los dos conceptos siguientes: 1.º El
    patrimonio aportado inicialmente o en sucesivas ocasiones por el cliente. 2.º El importe de créditos obtenidos del gestor, si estuviera habilitado para ello, o de un tercero igualmente
    habilitado con esta finalidad.» A credit counts only with its own contract signed beforehand. -/
def mandateCeiling (contributed credit : NatCents) (creditContractSignedBefore : Bool) : NatCents :=
  contributed + (if creditContractSignedBefore then credit else 0)

/-- Last day to give account after the end of the contract. [BOE-A-2010-9961 art. 7] «los gestores de carteras dispondrán de un plazo máximo de quince días para rendir y dar razón de las cuentas de la
    gestión» Days of a private relation are natural days. -/
def accountsDueBy (ended : Date) : Date := civilExpiry ended (.days 15)

/-! ## Tariffs -/

/-- One fee charged to a retail client. -/
structure Charge where
  amount : NatCents
  /-- Maximum in the brochure in force; `none` when the brochure does not mention the item. -/
  brochureMaximum : Option NatCents
  /-- *Operación singular*. -/
  singularOperation : Bool
  serviceReallyGiven : Bool
  acceptedOrFirmlyRequested : Bool
  necessary : Bool
  /-- The brochure was sent to the commission and made public. -/
  brochureSentAndPublic : Bool
  deriving DecidableEq, Repr

/-- [BOE-A-2010-9961 art. 3] «Las entidades no podrán cargar a los clientes comisiones o gastos superiores a los fijados en sus tarifas, aplicar condiciones más gravosas, ni repercutir gastos no
    previstos o por conceptos no mencionados en las mismas. Se exceptúan de esta regla las comisiones de operaciones singulares.» «En ningún caso podrán cargarse comisiones o gastos por
    operaciones innecesarias, servicios que no hayan sido efectivamente prestados o por aquéllos que no hayan sido aceptados o solicitados en firme por el cliente.» «serán requisitos previos para su aplicación» the sending to the commission and the publicity. -/
def Charge.lawful (c : Charge) : Bool :=
  c.serviceReallyGiven && c.acceptedOrFirmlyRequested && c.necessary && c.brochureSentAndPublic &&
    (c.singularOperation || (match c.brochureMaximum with | none => false | some m => decide (c.amount ≤ m)))

/-- First day on which new tariffs may be applied: the thirty days after the commission received the brochure have run. [BOE-A-2010-9961 art. 4] «dentro de los 30 días siguientes a la recepción del
    folleto» «El folleto resultará aplicable transcurrido el plazo de 30 días. No obstante lo establecido en el párrafo anterior, la CNMV podrá, en cualquier momento» object. The order does not
    say of which kind the days are; as a term of an authority they are working days when nothing else is said, so the place of the authority is a parameter. -/
def tariffsApplyFrom (p : Place) (received : Date) : Date := (adminDaysExpiry p received 30).addDays 1

/-- A price offered in advertising: [BOE-A-2010-9961 art. 4] «Las tarifas que se hagan públicas con ocasión de campañas publicitarias» «deberán coincidir en sus conceptos y contenido con los del folleto de
    tarifas, y no deberá exceder de aquéllas» -/
def advertisedTariffLawful (sameItemAsBrochure : Bool) (advertised brochure : NatCents) : Bool := sameItemAsBrochure && decide (advertised ≤ brochure)

/-! ## Theorems -/

/-- FINDING: a professional client that only gives orders must be told all costs by a bank and not by an investment firm, because the exception of the decree is not in the list of articles for banks.
    [RD:2023:813 art. 143] «no se aplicarán a los servicios prestados a clientes profesionales distintos del asesoramiento» [L:2023:6 art. 200] «todos los costes y gastos asociados» -/
theorem finding_costs_for_professionals : costsOwed .creditInstitution .professional .execution = true ∧ costsOwed .securitiesCompany .professional .execution = false := by decide

/-- Neither a professional nor a counterparty can demand paper; a retail client never pays for it. -/
theorem paper_rules (asked : Bool) (t : NatCents) : paperOwed .professional asked = false ∧ paperOwed .eligibleCounterparty asked = false ∧
    paperCharge .retail true t = 0 := by
  cases asked <;> simp [paperOwed, paperCharge]

/-- Whoever asked in time to keep paper cannot be switched, however long the firm waits. -/
theorem kept_paper_stays (k : ProviderKind) (n : Option Date) (a b : Bool) (d : Date) : mayStopPaper k n a b true d = some false := by
  simp [mayStopPaper]

/-- A professional is told the costs in advice and portfolio management by every provider. -/
theorem professional_costs (k : ProviderKind) : costsOwed k .professional .advice = true ∧ costsOwed k .professional .portfolioManagement = true := by
  cases k <;> decide

/-- A client who is told all costs of a retail service but one has not been told the total. -/
theorem hidden_retrocession (n : CostNotice) (c : Costs) (h : n.shownTotal + c.thirdPartyPayments = c.total) (hp : 0 < c.thirdPartyPayments) :
    n.lawful c .securitiesCompany = some false := by
  have : n.shownTotal ≠ c.total := by unfold NatCents at *; omega
  simp [CostNotice.lawful, ProviderKind.decreeBinds, this]

/-- No fee without a service, not even with the tariff on its side. -/
theorem no_service_no_fee (c : Charge) (h : c.serviceReallyGiven = false) : c.lawful = false := by simp [Charge.lawful, h]

/-- An item that the brochure does not mention cannot be charged outside singular operations. -/
theorem unmentioned_item (c : Charge) (h1 : c.brochureMaximum = none) (h2 : c.singularOperation = false) : c.lawful = false := by
  simp [Charge.lawful, h1, h2]

/-- Without notice no telephone order, although everything is recorded; without a recording none either. -/
theorem telephone_needs_both (k : ProviderKind) (n r : Bool) (h : n = false ∨ r = false) : telephoneOrderAllowed k n r ≠ some true := by
  unfold telephoneOrderAllowed
  split <;> rcases h with h | h <;> simp [h]

/-- Buying more of the house's own instruments never removes the need for authorisation. -/
theorem authorisation_monotone (held p q portfolio : NatCents) (hpq : p ≤ q) (h : priorAuthorisationNeeded true held p portfolio = true) :
    priorAuthorisationNeeded true held q portfolio = true := by
  simp only [priorAuthorisationNeeded, Bool.true_and, decide_eq_true_eq] at *
  unfold NatCents at *
  omega

/-! ## Worked cases -/

/-- Notice of the change to electronic form on 2 November 2026: paper until 27 December, electronic from 28 December. -/
example : electronicFrom ⟨2026, 11, 2⟩ = ⟨2026, 12, 28⟩ := by decide

/-- A call of 15 March 2024 is kept until 15 March 2029, and until 15 March 2031 when the commission asks. -/
example : recordKeptUntil ⟨2024, 3, 15⟩ false = ⟨2029, 3, 15⟩ ∧ recordKeptUntil ⟨2024, 3, 15⟩ true = ⟨2031, 3, 15⟩ := by decide

/-- 20 000 euros of a house fund held and 5 000 more in a portfolio of 100 000: exactly a quarter, no authorisation; one cent more needs it. -/
example : priorAuthorisationNeeded true (euros 20000) (euros 5000) (euros 100000) = false ∧
    priorAuthorisationNeeded true (euros 20000) (euros 5000 + 1) (euros 100000) = true := by decide

/-- A contract ended on 1 December 2026: account by 16 December. -/
example : accountsDueBy ⟨2026, 12, 1⟩ = ⟨2026, 12, 16⟩ := by decide

end SpanishLaw.Business.ClientInformation
