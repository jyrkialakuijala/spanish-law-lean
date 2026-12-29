import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Clients of investment services: retail, professional, eligible counterparty

The kinds of provider and which articles of the law and of the decree bind each; the three classes of client, how one passes from one to another, and
which rules of conduct each class loses. Banks and fund managers that give investment services classify too.

COVERS L:2023:6 191-196
COVERS RD:2023:813 2, 22-24, 112-114
LEFT OUT L:2023:6 128, 176: what each class of firm may do (`Business/InvestmentServices`) and organisation (`Business/ConflictsAndControl`)
LEFT OUT RD:2023:813 76, 93: content; cited only for the banks they mention
LEFT OUT L:2023:6 191: codes of conduct and internal rules
LEFT OUT RD:2023:813 2: banks of other states, data providers
LEFT OUT RD:2023:813 22: authorisation of banks, articles of the law outside 175-181 and 191-224
LEFT OUT RD:2023:813 23: article 32.4 and the European regulation
LEFT OUT L:2023:6 196: conditions of article 71 of Delegated Regulation (EU) 2017/565, which the Spanish text only names; the outcome is an input
-/

namespace SpanishLaw.Business.ClientClassification

open SpanishLaw.Core

/-! ## Providers and the articles that bind them -/

/-- Who gives the investment service. Most rules of this field bind only some of these. -/
inductive ProviderKind where
  /-- *Sociedad de valores*, S.V. -/
  | securitiesCompany
  /-- *Agencia de valores*, A.V. -/
  | securitiesAgency
  /-- *Sociedad gestora de carteras*, S.G.C. -/
  | portfolioManager
  /-- *Empresa de asesoramiento financiero*, E.A.F. -/
  | adviceFirm
  /-- *Empresa de asesoramiento financiero nacional*, E.A.F.N.; not an investment firm. -/
  | nationalAdviceFirm
  /-- *Entidad de crédito*. -/
  | creditInstitution
  /-- *Sociedad gestora* of collective investment, open or closed, when it gives the investment services that its own law allows. -/
  | fundManager
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 128] «Son empresas de servicios de inversión las siguientes: a) Las sociedades de valores» «b) Las agencias de valores»
    «c) Las sociedades gestoras de carteras» «d) Las empresas de asesoramiento financiero» [RD:2023:813 art. 5] «Las empresas de asesoramiento financiero
    nacional no tendrán la consideración de empresa de servicios de inversión» -/
def ProviderKind.isInvestmentFirm : ProviderKind → Bool
  | .securitiesCompany | .securitiesAgency | .portfolioManager | .adviceFirm => true
  | .nationalAdviceFirm | .creditInstitution | .fundManager => false

/-- Whether an article of the law on organisation (175-181) or on conduct (191-224) binds a kind of provider. [RD:2023:813 art. 22] «Los siguientes
    preceptos serán de aplicación a las entidades de crédito cuando presten uno o varios servicios o realicen una o varias actividades de inversión»
    «Los títulos VIII, y IX» [RD:2023:813 art. 23] «Serán de aplicación a las sociedades gestoras de instituciones de inversión colectiva» gives the list
    for managers, which ends with article 217: the rules on orders and best execution (218-224) are not in it. Of article 176 a manager keeps only
    some letters, and a bank is free of one ban in it ([L:2023:6 art. 176] «A las citadas entidades no les resultará aplicable la prohibición de
    utilizar por cuenta propia los fondos de sus clientes que se establece en la letra d) anterior.»). A national advice firm has the rules of an advice firm:
    [RD:2023:813 art. 5] «con sujeción al resto de preceptos de la citada ley y todos sus desarrollos reglamentarios que sean aplicables a las empresas de
    asesoramiento financiero». Outside those two ranges the function says nothing (`none`). -/
def ProviderKind.lawBinds (k : ProviderKind) (article : Nat) : Option Bool :=
  if (decide (175 ≤ article) && decide (article ≤ 181)) || (decide (191 ≤ article) && decide (article ≤ 224)) then
    match k with
    | .creditInstitution => some (decide (article ≠ 175))
    | .fundManager => some (article == 176 || article == 177 || (decide (192 ≤ article) && decide (article ≤ 217)))
    | _ => some true
  else none

/-- Whether an article of Royal Decree 813/2023 binds a kind of provider. [RD:2023:813 art. 2] «A las entidades de crédito que presten servicios y actividades de
    inversión y servicios auxiliares» «les serán de aplicación las disposiciones recogidas en el artículo 22.3 y el artículo 24.» [RD:2023:813 art. 22]
    «Del presente real decreto, los siguientes artículos: 33, 34, apartados 7 y 8; 35.5; 37, apartados 2 y 3; 38, apartado 4; 43, apartado 2; 52,
    apartados 1 y 2; 83; 97; 98; 99, y 142.» [RD:2023:813 art. 23] «Del presente real decreto, el artículo 4.1» «y el artículo 32.4.» So the rules of the decree
    on inducements, client assets, conflicts, pay, product governance and reports bind neither banks nor fund managers, who have the articles
    of the law and the European regulation. Articles 14 to 18 reach banks by article 15.3. -/
def ProviderKind.decreeBinds (k : ProviderKind) (article : Nat) : Bool :=
  match k with
  | .creditInstitution => [2, 14, 15, 16, 17, 18, 22, 24, 33, 34, 35, 37, 38, 43, 52, 83, 97, 98, 99, 142].contains article
  | .fundManager => [2, 4, 23, 32].contains article
  | _ => true

/-- Conduct articles of the law that hold for the sale of structured deposits or advice on them, and who is bound. [RD:2023:813 art. 24] «Serán de aplicación a las
    entidades de crédito, a las sociedades de valores y a las agencias de valores cuando vendan o asesoren a su clientela depósitos estructurados»
    Of article 176 only letters a) to e) of paragraph 2, of 202 only paragraph 1, of 218 only paragraph 1.b). -/
def structuredDepositRule (k : ProviderKind) (article : Nat) : Bool :=
  (k == .creditInstitution || k == .securitiesCompany || k == .securitiesAgency) &&
    [176, 177, 181, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 214, 215, 216, 217, 218].contains article

/-! ## Classes and services -/

inductive ClientClass where
  | retail
  | professional
  | eligibleCounterparty
  deriving DecidableEq, Repr

/-- What the client is served with. -/
inductive Service where
  /-- Reception and transmission of orders. -/
  | receptionTransmission
  /-- Execution of orders on behalf of clients. -/
  | execution
  /-- Dealing on own account. -/
  | ownAccount
  /-- Ancillary service directly related to one of the three above. -/
  | relatedAncillary
  | portfolioManagement
  | advice
  | other
  deriving DecidableEq, Repr

/-- Services in which the class of eligible counterparty exists. [L:2023:6 art. 192] «La categoría de contraparte elegible solo resulta aplicable en
    relación con el servicio de recepción y trasmisión de órdenes, ejecución de órdenes por cuenta de terceros o negociación por cuenta propia y
    los servicios auxiliares directamente relacionados con estos. Esta categorización no es posible cuando se presten servicios distintos de los
    anteriores como es el caso de gestión de carteras y asesoramiento.» -/
def Service.admitsCounterparty : Service → Bool
  | .receptionTransmission | .execution | .ownAccount | .relatedAncillary => true
  | .portfolioManagement | .advice | .other => false

/-- Who must classify its clients. [L:2023:6 art. 192] «las empresas de servicios de inversión clasificarán a su clientela en minoristas, profesionales
    y contrapartes elegibles. Igual obligación será aplicable a las demás empresas que presten servicios y actividades de inversión respecto de la
    clientela a la que presten u ofrezcan dichos servicios.» So the duty reaches clients to whom a service is only offered. -/
structure Firm where
  investmentFirm : Bool
  otherProviderOfInvestmentServices : Bool
  deriving DecidableEq, Repr

def Firm.mustClassify (f : Firm) : Bool := f.investmentFirm || f.otherProviderOfInvestmentServices

/-- The same by kind of provider: all of them classify. [RD:2023:813 art. 23] lists «192.» for fund managers and [RD:2023:813 art. 22] «Los títulos VIII, y IX»
    for banks. READING: the articles 112 to 114 of the decree are not in the lists of articles 22 and 23, but the law sends to them for the very
    notion of professional client ([L:2023:6 art. 194] «Reglamentariamente se determinarán los tipos de clientes»), so that they are used here for all. -/
def ProviderKind.mustClassify (k : ProviderKind) : Bool :=
  Firm.mustClassify ⟨k.isInvestmentFirm, !k.isInvestmentFirm⟩

/-! ## Professional by law -/

/-- Yearly figures of one enterprise, taken alone, not with its group. -/
structure Enterprise where
  assets : NatCents
  turnover : NatCents
  ownFunds : NatCents
  deriving DecidableEq, Repr

def million (n : Nat) : NatCents := euros (n * 1000000)

/-- [RD:2023:813 art. 112] «Los empresarios que individualmente reúnan, al menos, dos de las siguientes condiciones: 1.º Que el total de las partidas
    del activo sea igual o superior a 20 millones de euros. 2.º Que el importe de su cifra anual de negocios sea igual o superior a 40 millones de
    euros. 3.º Que sus recursos propios sean iguales o superiores a 2 millones de euros.» -/
def Enterprise.large (e : Enterprise) : Bool :=
  let a := decide (million 20 ≤ e.assets)
  let t := decide (million 40 ≤ e.turnover)
  let o := decide (million 2 ≤ e.ownFunds)
  (a && t) || (a && o) || (t && o)

/-- What a client is by nature. -/
inductive Nature where
  /-- Bank, investment firm, national advice firm, insurer, collective investment, private equity, pension fund, and their managers. -/
  | regulatedFinancialEntity
  /-- Securitisation funds and their managers, dealers in commodities and their derivatives, dealers in their own name. -/
  | securitisationOrDealer
  /-- National government and its services, central bank, supranational body. -/
  | stateOrCentralBank
  | autonomousCommunity
  /-- *Entidad Local*. -/
  | localEntity
  /-- Other body of the public sector. -/
  | otherPublicBody
  | enterprise (figures : Enterprise)
  /-- Institutional investor whose habitual activity is investing. -/
  | institutionalInvestor
  | naturalPerson
  /-- Association, foundation, community of owners and other legal persons that are not enterprises. -/
  | otherPerson
  deriving DecidableEq, Repr

/-- Professional without having asked. [L:2023:6 art. 194] «Tendrán la consideración de clientes profesionales aquellos a quienes se les presuma la
    experiencia, conocimientos y cualificación necesarios para tomar sus propias decisiones de inversión y valorar correctamente sus riesgos.»
    «Reglamentariamente se determinarán los tipos de clientes que tendrán en todo caso la consideración de cliente profesional.»
    [RD:2023:813 art. 112] «Las entidades financieras y demás personas jurídicas que para poder operar en los mercados financieros hayan de ser autorizadas
    o reguladas por Estados, sean o no miembros de la Unión Europea.» «Los Estados y Administraciones regionales» «Los inversores institucionales que, no
    estando incluidos en la letra a), tengan como actividad habitual invertir en valores u otros instrumentos financieros.»
    A town is not a regional administration: [L:2023:6 art. 195] puts among those who must ask «los organismos del sector público, las Entidades Locales y
    el resto de inversores minoristas». A public body that manages the public debt at national or regional level is professional by law
    ([RD:2023:813 art. 112] «los organismos públicos que gestionen la deuda pública a escala nacional y regional»): enter it as state or as Community. -/
def Nature.professionalByLaw : Nature → Bool
  | .regulatedFinancialEntity | .securitisationOrDealer | .stateOrCentralBank | .autonomousCommunity | .institutionalInvestor => true
  | .enterprise e => e.large
  | .localEntity | .otherPublicBody | .naturalPerson | .otherPerson => false

/-- Eligible counterparty without having asked. [L:2023:6 art. 196] «tendrán la consideración de contrapartes elegibles las siguientes entidades: a) Las
    empresas de servicios de inversión; b) las entidades de crédito; c) las entidades aseguradoras y reaseguradoras;» «los gobiernos nacionales y sus
    servicios correspondientes, incluidos los que negocian deuda pública a escala nacional, Bancos Centrales y organismos supranacionales. También tendrán
    dicha consideración las entidades de terceros países equivalentes y las Comunidades Autónomas.» Securitisation funds enter only when they are
    «otras entidades financieras autorizadas o reguladas por la legislación europea o por el Derecho nacional de un Estado miembro»: enter such a one as a
    regulated financial entity. -/
def Nature.counterpartyByLaw : Nature → Bool
  | .regulatedFinancialEntity | .stateOrCentralBank | .autonomousCommunity => true
  | _ => false

/-! ## Professional on request -/

/-- What the firm has checked about a client who asks. -/
structure Assessment where
  /-- Operations of significant volume in the relevant market in each of the last four quarters. -/
  operations : Fin 4 → Nat
  /-- Cash deposits and financial instruments. -/
  portfolio : NatCents
  /-- Months in a professional post in the financial sector that needs knowledge of the operations or services foreseen. -/
  monthsInRelevantPost : Nat

/-- [RD:2023:813 art. 113] «Que el cliente ha realizado operaciones de volumen significativo en el mercado relevante del instrumento financiero en cuestión
    o de instrumentos financieros similares, con una frecuencia media de 10 por trimestre durante los cuatro trimestres anteriores.» An average of 10
    over four quarters is a sum of 40: no single quarter needs to reach 10. -/
def Assessment.active (a : Assessment) : Bool :=
  decide (40 ≤ a.operations 0 + a.operations 1 + a.operations 2 + a.operations 3)

/-- [RD:2023:813 art. 113] «Que el tamaño de la cartera de instrumentos financieros del cliente, formada por depósitos de efectivo e instrumentos
    financieros, sea superior a 500.000 euros.» Exactly 500 000 is not enough; a house or a business is not counted. -/
def Assessment.wealthy (a : Assessment) : Bool := decide (euros 500000 < a.portfolio)

/-- [RD:2023:813 art. 113] «Que el cliente ocupe o haya ocupado durante, al menos, un año, un cargo profesional en el sector financiero que requiera
    conocimientos sobre las operaciones o servicios previstos.» Read here with the year for the present post too. -/
def Assessment.experienced (a : Assessment) : Bool := decide (12 ≤ a.monthsInRelevantPost)

/-- [RD:2023:813 art. 113] «la empresa deberá comprobar que se cumplen al menos dos de los siguientes requisitos» -/
def Assessment.twoOfThree (a : Assessment) : Bool :=
  (a.active && a.wealthy) || (a.active && a.experienced) || (a.wealthy && a.experienced)

/-- What the request covers. [RD:2023:813 art. 114] «bien con carácter general, bien para un servicio o transacción determinada, o para un tipo de
    producto o transacción específico» -/
inductive Extent where
  | general
  /-- One service, transaction or kind of product, by a number of the firm's choice. -/
  | only (subject : Nat)
  deriving DecidableEq, Repr

def Extent.reaches : Extent → Nat → Bool
  | .general, _ => true
  | .only s, t => s == t

/-- The file of a client who asks to be treated as professional. -/
structure Request where
  /-- The client itself asked, in writing. -/
  writtenRequestOfClient : Bool
  /-- Made before the treatment begins. -/
  beforehand : Bool
  extent : Extent
  /-- Clear written warning of the protections and rights lost. -/
  writtenWarning : Bool
  /-- The client's written declaration that it knows the consequences. -/
  writtenDeclaration : Bool
  /-- The declaration stands in a document other than the contract. -/
  declarationApartFromContract : Bool
  assessment : Assessment
  /-- The firm's own judgement: the client can take its own decisions and understands the risks. -/
  understandsRisks : Finding

/-- The three papers. [RD:2023:813 art. 114] «El cliente deberá pedir por escrito a la entidad su clasificación como cliente profesional» «La entidad deberá
    advertirle claramente por escrito de las protecciones y posibles derechos de los que se vería privado.» «El cliente deberá declarar por escrito, en
    un documento distinto al del contrato, que conoce las consecuencias derivadas de su renuncia a la clasificación como cliente minorista.»
    [L:2023:6 art. 195] «que lo soliciten con carácter previo y renuncien de forma expresa a su tratamiento como clientes minoristas» -/
def Request.papersComplete (r : Request) : Bool :=
  r.writtenRequestOfClient && r.beforehand && r.writtenWarning && r.writtenDeclaration && r.declarationApartFromContract

/-- When the firm may accept. The decision is the firm's and the two of three requirements do not replace its judgement: [RD:2023:813 art. 113] «La admisión de
    la solicitud y dicha renuncia quedará condicionada a que la empresa que preste el servicio de inversión efectúe la adecuada evaluación de la
    experiencia y conocimientos del cliente en relación con las operaciones y servicios que solicite y se asegure de que puede tomar sus propias
    decisiones de inversión y comprende sus riesgos.» [RD:2023:813 art. 114] «Antes de decidir si aceptan la solicitud de renuncia, las empresas de servicios de
    inversión estarán obligadas a adoptar todas las medidas razonables para asegurarse de que el cliente que pide ser tratado como cliente profesional
    cumple los requisitos expuestos en el artículo 113.» No article obliges the firm to accept. -/
def Request.mayBeAccepted (r : Request) : Bool :=
  r.papersComplete && r.assessment.twoOfThree && r.understandsRisks.isEstablished

/-- Whose knowledge is assessed. [RD:2023:813 art. 113] «en el caso de las pequeñas entidades, se efectuará sobre la persona autorizada a realizar operaciones
    en nombre de estas y en el resto se efectuará al personal de alta dirección y gestores» -/
inductive AssessedPerson where
  | clientItself
  | personAuthorisedToDeal
  | seniorManagement
  deriving DecidableEq, Repr

def assessedPerson (isEntity smallEntity : Bool) : AssessedPerson :=
  if isEntity then (if smallEntity then .personAuthorisedToDeal else .seniorManagement) else .clientItself

/-- Whether knowledge may be presumed. [L:2023:6 art. 195] «No obstante, en ningún caso se considerará que los clientes que soliciten ser tratados como profesionales poseen
    unos conocimientos y una experiencia del mercado comparables a las categorías de clientes profesionales establecidas reglamentariamente en virtud
    del artículo 194» -/
def knowledgePresumed (n : Nature) (onRequest : Bool) : Bool := n.professionalByLaw && !onRequest

/-! ## The class for one operation -/

/-- Everything that decides the class of a client for one service and one subject. -/
structure Client where
  nature : Nature
  /-- Accepted request to be professional, with its extent. -/
  acceptedAsProfessional : Option Extent
  /-- The firm knows that the conditions of the accepted request have ceased. -/
  knownToHaveCeased : Bool
  /-- A client that is professional or counterparty by law has asked for the treatment of a client with more protection and it was agreed, for this
      operation or in general: retail treatment. -/
  retailTreatmentAgreed : Bool
  /-- A counterparty by law has asked to be treated as a client. -/
  counterpartyAskedToBeClient : Bool
  /-- An enterprise meets the conditions of the European regulation to be counterparty on request, asked for it and confirmed it expressly. -/
  enterpriseCounterpartyConfirmed : Bool
  deriving DecidableEq, Repr

/-- Whether the accepted request still works for a subject. [RD:2023:813 art. 114] «cuando la entidad tenga conocimiento de que un cliente ha dejado de cumplir los
    requisitos para ser tratado como profesional, lo considerará con carácter inmediato, a todos los efectos, cliente minorista» -/
def Client.professionalOnRequest (c : Client) (subject : Nat) : Bool :=
  match c.acceptedAsProfessional with
  | none => false
  | some e => e.reaches subject && !c.knownToHaveCeased

/-- The class of a client. The counterparty comes first, but only in its services; then the professional; the rest are retail: [L:2023:6 art. 193]
    «Se considerarán clientes minoristas todos aquellos que no sean profesionales.» [RD:2023:813 art. 112] «tendrán en todo caso la consideración de cliente
    profesional, en la medida en que no sea una contraparte elegible» «sin perjuicio de que puedan solicitar un trato no profesional y de que las empresas de
    servicios de inversión puedan acordar concederles un nivel de protección superior». [L:2023:6 art. 196] «sin perjuicio del derecho de estas entidades a
    solicitar, bien de forma general o bien para cada operación, el trato como cliente» «solo serán reconocidas como contrapartes elegibles en lo relativo a
    los servicios u operaciones para los que puedan ser tratadas como cliente profesional» «requerirá que la empresa de servicios de inversión obtenga la
    confirmación expresa de que la empresa accede a ser tratada como una contraparte elegible, de forma general o para cada operación». Which protection a
    counterparty by law gets when it asks to be a client is in the European regulation; here that of a professional unless retail treatment was agreed. -/
def Client.classFor (c : Client) (s : Service) (subject : Nat) : ClientClass :=
  if c.retailTreatmentAgreed then .retail
  else
    let professional := c.nature.professionalByLaw || c.professionalOnRequest subject
    if professional then
      if s.admitsCounterparty &&
          ((c.nature.counterpartyByLaw && !c.counterpartyAskedToBeClient) || c.enterpriseCounterpartyConfirmed)
      then .eligibleCounterparty else .professional
    else .retail

/-- What a professional by law must be told. [RD:2023:813 art. 112] «La empresa de servicios de inversión debe también informar al cliente de que puede pedir una
    modificación de las condiciones del acuerdo para obtener un mayor grado de protección.» -/
def mustTellOfHigherProtection (n : Nature) : Bool := n.professionalByLaw

/-- How the firm came to know that a client no longer meets the requirements. -/
inductive Source where
  | client
  | ownRecords
  | thirdParty
  deriving DecidableEq, Repr

/-- Whether the firm must reclassify. [RD:2023:813 art. 114] «Las entidades deberán elaborar y aplicar políticas y procedimientos internos, por escrito, para
    clasificar a su clientela, correspondiendo a los clientes profesionales informar a la entidad de cualquier cambio que pudiera modificar su
    clasificación. En cualquier caso, cuando la entidad tenga conocimiento de que un cliente ha dejado de cumplir los requisitos» The firm may not wait
    for the client's notice: any knowledge is enough. -/
def reclassificationDue : Option Source → Bool
  | none => false
  | some _ => true

/-- A client of another member state. [L:2023:6 art. 196] «Cuando la operación se realice en relación con una empresa domiciliada en otro Estado miembro de la
    Unión Europea, se deberá respetar la clasificación de la empresa que determine la legislación de dicho Estado.» Written for counterparties only. -/
def counterpartyClassByState (domiciledInOtherMemberState : Bool) (homeStateSaysCounterparty hereCounterparty : Bool) : Bool :=
  if domiciledInOtherMemberState then homeStateSaysCounterparty else hereCounterparty

/-! ## What a counterparty loses -/

/-- Articles of the law on conduct towards clients that need not be kept with an eligible counterparty. [L:2023:6 art. 196] «sin necesidad de cumplir las
    obligaciones establecidas en los artículos 197, 199, 200, a excepción del apartado 4, 201, 202, 203, 204, 205, 206, 207, 208, 210, 211, 213, 214,
    215, 216, 217, 218 y 219» -/
def disapplied : List Nat := [197, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 210, 211, 213, 214, 215, 216, 217, 218, 219]

/-- Whether an article (and paragraph) of the conduct rules has to be kept with a client of a class. The duty of honesty stays: [L:2023:6 art. 196]
    «En su relación con las contrapartes elegibles, las empresas de servicios de inversión actuarán con honestidad, imparcialidad y profesionalidad y
    comunicarán información imparcial, clara y no engañosa, teniendo en cuenta la naturaleza de la contraparte elegible y su actividad.» For a professional
    single paragraphs fall away; see `Business/SuitabilityAppropriateness` and `Business/ClientInformation`. -/
def articleApplies (c : ClientClass) (article paragraph : Nat) : Bool :=
  match c with
  | .eligibleCounterparty => (article == 200 && paragraph == 4) || !disapplied.contains article
  | .retail | .professional => true

/-! ## Theorems -/

/-- Portfolio managers and advisers have no eligible counterparties, not even banks. -/
theorem no_counterparty_in_advice (c : Client) (subject : Nat) (s : Service) (h : s.admitsCounterparty = false) :
    c.classFor s subject ≠ .eligibleCounterparty := by
  unfold Client.classFor
  simp only [h, Bool.false_and]
  split <;> (try split) <;> simp

/-- Nobody is an eligible counterparty who could not be professional for the same subject. -/
theorem counterparty_is_professional (c : Client) (s : Service) (subject : Nat) (h : c.classFor s subject = .eligibleCounterparty) :
    c.nature.professionalByLaw = true ∨ c.professionalOnRequest subject = true := by
  unfold Client.classFor at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hp; simpa using hp
    · cases h

/-- A natural person is never professional without an accepted request, whatever its wealth. -/
theorem natural_person_needs_request (c : Client) (s : Service) (subject : Nat) (hn : c.nature = .naturalPerson)
    (ha : c.acceptedAsProfessional = none) : c.classFor s subject = .retail := by
  simp [Client.classFor, hn, Nature.professionalByLaw, Client.professionalOnRequest, ha]

/-- Once the firm knows that the conditions ceased, a client on request is retail for everything, at once. -/
theorem ceased_is_retail (c : Client) (s : Service) (subject : Nat) (hn : c.nature.professionalByLaw = false)
    (hk : c.knownToHaveCeased = true) : c.classFor s subject = .retail := by
  have : c.professionalOnRequest subject = false := by
    unfold Client.professionalOnRequest; split <;> simp [hk]
  simp [Client.classFor, hn, this]

/-- A request for one product leaves the client retail for every other. -/
theorem partial_request_is_partial (c : Client) (s : Service) (a b : Nat) (hab : a ≠ b) (hn : c.nature.professionalByLaw = false)
    (hr : c.acceptedAsProfessional = some (.only a)) : c.classFor s b = .retail := by
  simp [Client.classFor, hn, Client.professionalOnRequest, hr, Extent.reaches, hab]

/-- One requirement alone is never enough: great wealth without activity and without experience does not make a professional. -/
theorem wealth_alone_not_enough (a : Assessment) (h1 : a.active = false) (h2 : a.experienced = false) : a.twoOfThree = false := by
  simp [Assessment.twoOfThree, h1, h2]

/-- The papers without the firm's judgement are not enough, and the two of three without the papers neither. -/
theorem acceptance_needs_all (r : Request) (h : r.mayBeAccepted = true) :
    r.papersComplete = true ∧ r.assessment.twoOfThree = true ∧ r.understandsRisks.isEstablished = true := by
  simpa [Request.mayBeAccepted, and_assoc] using h

/-- A declaration inside the contract spoils the request. -/
theorem declaration_in_contract_fails (r : Request) (h : r.declarationApartFromContract = false) : r.mayBeAccepted = false := by
  simp [Request.mayBeAccepted, Request.papersComplete, h]

/-- Growing never costs an enterprise its class. -/
theorem large_monotone (e f : Enterprise) (ha : e.assets ≤ f.assets) (ht : e.turnover ≤ f.turnover) (ho : e.ownFunds ≤ f.ownFunds)
    (h : e.large = true) : f.large = true := by
  simp only [Enterprise.large, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  unfold NatCents at *
  omega

/-- Even with an eligible counterparty the rule on conflicts of interest (198), the sale of bail-inable liabilities (209) and paragraph 4 of
    article 200 stay. -/
theorem counterparty_keeps : articleApplies .eligibleCounterparty 198 1 = true ∧ articleApplies .eligibleCounterparty 200 4 = true ∧
    articleApplies .eligibleCounterparty 200 1 = false ∧ articleApplies .eligibleCounterparty 209 1 = true ∧
    articleApplies .eligibleCounterparty 218 1 = false := by decide

/-- Every kind of provider classifies its clients. -/
theorem all_classify (k : ProviderKind) : k.mustClassify = true := by cases k <;> decide

/-- Whoever is an investment firm has the whole decree and the whole law. -/
theorem investment_firm_fully_bound (k : ProviderKind) (h : k.isInvestmentFirm = true) (n : Nat) :
    k.decreeBinds n = true ∧ k.lawBinds n ≠ some false := by
  cases k <;> simp_all [ProviderKind.isInvestmentFirm, ProviderKind.decreeBinds, ProviderKind.lawBinds]

/-- FINDING: article 76 of the decree makes an exception for banks and article 93 sends their paper to the Banco de España, although articles 2.2 and 22.3,
    which list what binds banks, name neither; by the list the two mentions have no object. The theorem gives the scope.
    [RD:2023:813 art. 76] «salvo en el caso de las entidades de crédito» [RD:2023:813 art. 22] «83; 97; 98; 99, y 142» -/
theorem decree_mentions_banks_it_does_not_bind :
    ProviderKind.creditInstitution.decreeBinds 76 = false ∧ ProviderKind.creditInstitution.decreeBinds 93 = false := by decide

/-- Conflicts of interest bind all by the law, but by the decree neither banks nor fund managers; best execution binds banks and not fund managers. -/
theorem scope_examples : ProviderKind.creditInstitution.lawBinds 198 = some true ∧ ProviderKind.creditInstitution.decreeBinds 115 = false ∧
    ProviderKind.creditInstitution.lawBinds 218 = some true ∧ ProviderKind.fundManager.lawBinds 218 = some false ∧
    ProviderKind.fundManager.lawBinds 217 = some true ∧ ProviderKind.nationalAdviceFirm.lawBinds 197 = some true := by decide

/-! ## Worked cases -/

/-- 20 million of assets and 2 million of own funds make a professional; 19 and 39 with 50 of own funds do not. -/
example : (Enterprise.mk (million 20) (million 5) (million 2)).large = true ∧
    (Enterprise.mk (million 19) (million 39) (million 50)).large = false := by decide

/-- A dentist with 2 million euros, no post in finance and five operations a quarter stays retail; an ex-trader with 500 000.01 euros passes the test. -/
example : (Assessment.mk (fun _ => 5) (euros 2000000) 0).twoOfThree = false ∧
    (Assessment.mk (fun _ => 0) (euros 500000 + 1) 12).twoOfThree = true ∧
    (Assessment.mk (fun _ => 0) (euros 500000) 12).twoOfThree = false := by decide

/-- 25, 15, 0 and 0 operations are an average of ten. -/
example : (Assessment.mk (fun i => if i = 0 then 25 else if i = 1 then 15 else 0) (euros 500001) 0).twoOfThree = true := by decide

/-- A town hall is retail until its request is accepted; a Community is counterparty for orders and professional for advice. -/
example : (Client.mk .localEntity none false false false false).classFor .execution 0 = .retail ∧
    (Client.mk .autonomousCommunity none false false false false).classFor .execution 0 = .eligibleCounterparty ∧
    (Client.mk .autonomousCommunity none false false false false).classFor .advice 0 = .professional := by decide

end SpanishLaw.Business.ClientClassification
