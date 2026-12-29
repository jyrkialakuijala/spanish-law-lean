import SpanishLaw.Business.ClientClassification
import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Who may provide investment services

Reserved activities and names, exempt persons, what each class of firm may do, capital, authorisation and its days, tied agents, national advice firms, firms from
other countries and services at the client's own initiative. Which other rules bind each class is in `ClientClassification` (`ProviderKind`); advertising in `InvestmentAdvertising`.

COVERS L:2023:6 123, 125-132, 135, 138, 145, 147, 149-151
COVERS RD:2023:813 4-11, 13-19, 39-41, 54, 60, 63, 66
LEFT OUT L:2023:6 123: trade in commodities, emission rights and energy networks, whose conditions stand in the decree and in European acts
LEFT OUT RD:2023:813 4: the same persons; to whom a person exempt by paragraph 4.c) may transmit orders
LEFT OUT L:2023:6 127: power of the Government to change the lists
LEFT OUT RD:2023:813 7: foreign firms, which keep their name but must say what they are
LEFT OUT RD:2023:813 11: control of the weight and of the risks of accessory activities
LEFT OUT RD:2023:813 13: reasons of refusal
LEFT OUT RD:2023:813 19: contents of the application, report of the Banco de España
LEFT OUT L:2023:6 149: firms in the register of the European authority, whose services stand in a European regulation; `foreignMayServe` does not speak of them
LEFT OUT L:2023:6 128: own-account trade of dealers under EU law, delegation of rules to the decree
LEFT OUT L:2023:6 131: multilateral systems, advice firms that are natural persons, and the general requirements
LEFT OUT L:2023:6 135, 138, 145, 147, 150: procedures for registers and notices between authorities
LEFT OUT L:2023:6 151: use of a Spanish branch as a base for other states of the Union
LEFT OUT RD:2023:813 5: scope of the instruments on which a national advice firm may advise
LEFT OUT RD:2023:813 9: hearing before the order and other penalties
LEFT OUT RD:2023:813 14, 16-18: further conditions of the commission, form of the control of agents, files
LEFT OUT RD:2023:813 39, 40, 41: contents of applications, conditions of a branch from a third country
LEFT OUT RD:2023:813 60, 63: forms
-/

namespace SpanishLaw.Business.InvestmentServices

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ClientClass)

/-! ## Services -/

/-- The services of [L:2023:6 art. 125] «a) La recepción y transmisión de órdenes de clientes en relación con uno o más instrumentos financieros» «b) La ejecución de órdenes por cuenta de clientes. c) La negociación por cuenta propia. d) La gestión de carteras. e) La colocación de instrumentos financieros sin base en un compromiso firme. f) El
    aseguramiento de instrumentos financieros» «g) El asesoramiento en materia de inversión.» and the ancillary ones: [L:2023:6 art. 126] «Se consideran servicios auxiliares de inversión:» -/
inductive Activity where
  | receptionTransmission
  | execution
  | ownAccount
  | portfolioManagement
  | placingWithoutCommitment
  | underwriting
  | advice
  | multilateralOrOrganisedSystem
  /-- Art. 126 a). -/
  | custody
  /-- Art. 126 b). -/
  | creditToInvestors
  /-- Art. 126 c). -/
  | corporateAdvice
  /-- Art. 126 d). -/
  | underwritingRelated
  /-- Art. 126 e). -/
  | research
  /-- Art. 126 f). -/
  | currencyExchange
  /-- Art. 126 g). -/
  | nonFinancialUnderlying
  deriving DecidableEq, Repr

def Activity.isAncillary : Activity → Bool
  | .custody | .creditToInvestors | .corporateAdvice | .underwritingRelated | .research | .currencyExchange | .nonFinancialUnderlying => true
  | _ => false

/-- [L:2023:6 art. 129] «desarrollar con carácter profesional o habitual las actividades previstas en los artículos 125 y 126.a), b), d), f) y g)» Corporate advice and research are thus free. -/
def Activity.reserved : Activity → Bool
  | .corporateAdvice | .research => false
  | _ => true

/-- What a person says about investments. [L:2023:6 art. 125] «No se considerará que constituya asesoramiento, a los efectos de lo dispuesto en este apartado, las recomendaciones de carácter genérico y no personalizadas» «tampoco se considerará recomendación personalizada las recomendaciones que se divulguen exclusivamente al público» -/
def isAdvice (personalised onlyToThePublic : Bool) : Bool := personalised && !onlyToThePublic

/-- [RD:2023:813 art. 8] «se entenderá que concurre la nota de habitualidad cuando las actividades vayan acompañadas de actuaciones comerciales, publicitarias o de otro tipo, tendentes a crear relaciones de clientela, o se basen en la utilización de relaciones de clientela o interés de otro origen; y se entiende que concurre la nota de la profesionalidad cuando las
    actividades sean realizadas a clientes en general y de forma remunerada» Either is enough. -/
structure Practice where
  commercialActs : Bool
  usesExistingClientele : Bool
  toClientsInGeneral : Bool
  paid : Bool
  deriving DecidableEq, Repr

def Practice.habitual (p : Practice) : Bool := p.commercialActs || p.usesExistingClientele
def Practice.professional (p : Practice) : Bool := p.toClientsInGeneral && p.paid

/-- A person who deals on own account in instruments other than commodity derivatives and emission rights. -/
structure OwnAccountDealer where
  otherInvestmentService : Bool
  marketMaker : Bool
  /-- Member of a regulated market or multilateral system, or with direct electronic access. -/
  memberOrDirectAccess : Bool
  /-- Non-financial entity that only reduces, in an objectively measurable way, the risks of its business or treasury. -/
  nonFinancialHedger : Bool
  highFrequency : Bool
  executesClientOrders : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 4] «a no ser que tales personas: 1.º Sean creadores de mercado, 2.º sean miembros o participantes de un mercado regulado» «excepto las entidades no financieras que ejecuten en un centro de negociación operaciones que reduzcan de manera objetivamente mensurable los riesgos» «3.º apliquen una técnica de negociación algorítmica de alta frecuencia, o 4.º negocien por cuenta propia cuando
    ejecutan órdenes de clientes.» -/
def OwnAccountDealer.exempt (o : OwnAccountDealer) : Bool :=
  !o.otherInvestmentService && !o.marketMaker && (!o.memberOrDirectAccess || o.nonFinancialHedger) && !o.highFrequency && !o.executesClientOrders

/-- Some of the persons to whom the law does not apply, with the conditions of each. -/
inductive Exemption where
  /-- [L:2023:6 art. 123] «Las personas que presten servicios de inversión exclusivamente a sus empresas matrices, a sus filiales o a otras filiales de sus empresas matrices.» -/
  | onlyWithinGroup
  /-- [L:2023:6 art. 123] «Las personas que presten un servicio de inversión, cuando dicho servicio se preste de manera accesoria en el marco de una actividad profesional.» [RD:2023:813 art. 4] «y siempre que esta última esté regulada por disposiciones legales o reglamentarias o por un código deontológico profesional que no excluyan la prestación de dicho servicio» -/
  | incidentalToProfession (regulatedAndNotExcluded : Bool)
  /-- [L:2023:6 art. 123] «Las personas que prestan asesoramiento en materia de inversión en el ejercicio de otra actividad profesional no regulada por esta ley, siempre que la prestación de dicho asesoramiento no esté específicamente remunerada.» -/
  | adviceWithinOtherProfession (specificallyPaid : Bool)
  /-- Dealing for one's own account alone, [L:2023:6 art. 123] «con las excepciones que se señalen reglamentariamente». -/
  | onlyOwnAccount (dealer : OwnAccountDealer)
  /-- [L:2023:6 art. 123] «cuando ejerzan las actividades contempladas en dicha ley», the law on insurers. -/
  | insurer (activityOfInsuranceLaw : Bool)
  /-- [L:2023:6 art. 123] «consistentes exclusivamente en la gestión de sistemas de participación de las y los trabajadores» -/
  | employeeShareSchemes
  /-- [L:2023:6 art. 123] «Los miembros del Sistema Europeo de Bancos Centrales» and public bodies that manage the public debt. -/
  | centralBanks
  /-- [L:2023:6 art. 123] «Las instituciones de inversión colectiva, entidades de inversión colectiva de tipo cerrado y los fondos de pensiones» «ni a los depositarios y entidades gestoras de dichas instituciones» A manager that gives investment services comes back under the articles of [RD:2023:813 art. 23]. -/
  | collectiveInvestment
  /-- [L:2023:6 art. 123] «Personas y entidades que no estén autorizadas a: 1.º Tener fondos o valores de clientes y que, por tal motivo, no puedan en ningún momento colocarse en posición deudora con respecto a sus clientes, y 2.º prestar servicios y actividades de inversión, a no ser la recepción y transmisión de órdenes sobre valores negociables o la prestación de asesoramiento
      en materia de inversión en relación con dichos instrumentos financieros.» -/
  | noAssetsOnlyOrdersOrAdvice
  deriving DecidableEq, Repr

/-- Whether the exemption works. For the last group `none`: see `finding_exemption_against_reservation`. -/
def Exemption.holds : Exemption → Option Bool
  | .onlyWithinGroup | .employeeShareSchemes | .centralBanks | .collectiveInvestment => some true
  | .incidentalToProfession r => some r
  | .adviceWithinOtherProfession paid => some !paid
  | .onlyOwnAccount d => some d.exempt
  | .insurer own => some own
  | .noAssetsOnlyOrdersOrAdvice => none

/-! ## Classes of firm -/

inductive FirmClass where
  /-- *Sociedad de valores*, S.V. -/
  | securitiesCompany
  /-- *Agencia de valores*, A.V. -/
  | securitiesAgency
  /-- *Sociedad gestora de carteras*, S.G.C. -/
  | portfolioManager
  /-- *Empresa de asesoramiento financiero*, E.A.F., a legal person. -/
  | adviceFirm
  /-- *Empresa de asesoramiento financiero nacional*, E.A.F.N., natural or legal person. -/
  | nationalAdviceFirm
  | creditInstitution
  /-- *Sociedad gestora* of collective investment that also gives investment services. -/
  | fundManager
  deriving DecidableEq, Repr

/-- The same person as a provider in `ClientClassification`, for the rules that bind it. -/
def FirmClass.toProvider : FirmClass → ClientClassification.ProviderKind
  | .securitiesCompany => .securitiesCompany
  | .securitiesAgency => .securitiesAgency
  | .portfolioManager => .portfolioManager
  | .adviceFirm => .adviceFirm
  | .nationalAdviceFirm => .nationalAdviceFirm
  | .creditInstitution => .creditInstitution
  | .fundManager => .fundManager

/-- What the class may do at most. [L:2023:6 art. 128] «Las sociedades de valores, que pueden operar profesionalmente, tanto por cuenta ajena como por cuenta propia, y realizar todos los servicios» «con excepción de los previstos en el artículo 125.1.c) y f), y en el artículo 126.b)» «que exclusivamente pueden prestar los servicios y actividades de inversión previstos en el
    artículo 125.1.d) y g)» «que exclusivamente pueden prestar el servicio de inversión previsto en el artículo 125.1.g) y los servicios auxiliares previstos en el artículo 126.c) y e)» For fund managers: «recepción y transmisión de órdenes, gestión de carteras, asesoramiento en materia de inversión y custodia y administración de instrumentos financieros», if their own law allows it. -/
def FirmClass.mayDo : FirmClass → Activity → Bool
  | .securitiesCompany, _ => true
  | .creditInstitution, _ => true
  | .securitiesAgency, .ownAccount | .securitiesAgency, .underwriting | .securitiesAgency, .creditToInvestors => false
  | .securitiesAgency, _ => true
  | .portfolioManager, .portfolioManagement | .portfolioManager, .advice | .portfolioManager, .corporateAdvice | .portfolioManager, .research => true
  | .portfolioManager, _ => false
  | .adviceFirm, .advice | .adviceFirm, .corporateAdvice | .adviceFirm, .research => true
  | .adviceFirm, _ => false
  | .nationalAdviceFirm, .advice | .nationalAdviceFirm, .corporateAdvice | .nationalAdviceFirm, .research => true
  | .nationalAdviceFirm, _ => false
  | .fundManager, .receptionTransmission | .fundManager, .portfolioManagement | .fundManager, .advice | .fundManager, .custody => true
  | .fundManager, _ => false

/-- [L:2023:6 art. 128] «Estas empresas no estarán autorizadas a tener fondos o valores de clientes por lo que, en ningún caso, podrán colocarse en posición deudora con respecto a sus clientes.» [RD:2023:813 art. 5] «que no estén autorizadas a tener fondos o valores de clientes» -/
def FirmClass.mayHoldClientAssets : FirmClass → Bool
  | .portfolioManager | .adviceFirm | .nationalAdviceFirm => false
  | _ => true

/-- A provider with its authorisation. -/
structure Provider where
  cls : FirmClass
  /-- Authorised and entered in the register of the securities commission or of the Banco de España. -/
  registered : Bool
  /-- The services in the authorisation; for a bank also its law, statutes and specific authorisation. -/
  authorised : List Activity
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 129] «Ninguna persona o entidad podrá, sin haber obtenido la preceptiva autorización y hallarse inscrita en los correspondientes registros administrativos de la CNMV o del Banco de España» [L:2023:6 art. 131] «no podrán realizar servicios y actividades de inversión, ni servicios auxiliares sobre instrumentos financieros que no consten expresamente en la
    autorización» [L:2023:6 art. 128] «siempre que su régimen jurídico, sus estatutos y su autorización específica les habiliten para ello» [RD:2023:813 art. 10] «no podrán realizar servicios o actividades no incluidos en su autorización, ni hacerlo con un alcance diferente» -/
def Provider.mayProvide (p : Provider) (a : Activity) : Bool := p.registered && p.cls.mayDo a && p.authorised.contains a

/-- An outsider without authorisation; `none` when only the disputed exemption could help. -/
def outsiderMayDo (a : Activity) (p : Practice) (exempt : Option Exemption) : Option Bool :=
  if !a.reserved || !(p.habitual || p.professional) then some true
  else match exempt with
    | none => some false
    | some e => e.holds

/-- Selling services to clients and winning clients is reserved too, whatever the service. [L:2023:6 art. 129] «la comercialización de servicios y actividades de inversión y la captación de clientela sólo podrán realizarlas profesionalmente, por sí mismas o a través de los agentes regulados en el artículo 127, las entidades que estuvieran autorizadas a prestar tales servicios y actividades» So an authorised firm
    canvasses only for what it may provide itself. -/
def mayCanvass (provider : Option Provider) (registeredAgentOfOne : Bool) (a : Activity) (professionally : Bool) : Bool :=
  !professionally || registeredAgentOfOne || (match provider with | none => false | some p => p.mayProvide a)

/-- Words kept for one class each: sociedad de valores, agencia de valores, sociedad gestora de carteras, empresa de asesoramiento financiero (nacional), with S.V., A.V., S.G.C., E.A.F., E.A.F.N. `none` for classes without a reserved name in these articles. -/
def FirmClass.reservedName : FirmClass → Option String
  | .securitiesCompany => some "S.V."
  | .securitiesAgency => some "A.V."
  | .portfolioManager => some "S.G.C."
  | .adviceFirm => some "E.A.F."
  | .nationalAdviceFirm => some "E.A.F.N."
  | .creditInstitution | .fundManager => none

/-- Use of a reserved name, and duty to use it. [L:2023:6 art. 129] «quedan reservadas a las empresas de servicios de inversión señaladas en el artículo 128.1 de esta ley e inscritas en los correspondientes registros de la CNMV, las cuales están obligadas a incluirlas en su denominación. Ninguna otra persona o entidad podrá utilizar tales denominaciones o abreviaturas»
    [RD:2023:813 art. 7] «en la correspondencia, comunicaciones electrónicas, impresos, publicidad, contratos y, en general, en todas las referencias públicas» -/
def nameLawful (cls : Option FirmClass) (registered : Bool) (used : Option String) : Bool :=
  match cls.bind FirmClass.reservedName with
  | some own => if registered then used == some own else used == none
  | none => used == none

/-- Accessory activities are told beforehand: day of effect at the earliest. [RD:2023:813 art. 11] «será comunicada por las empresas de servicios de inversión o empresas de asesoramiento financiero nacional a la CNMV con quince días hábiles de antelación a la fecha en que vayan a ser efectivas» -/
def accessoryNoticeInTime (p : Place) (notice effective : Date) : Bool := decide (adminDaysExpiry p notice 15 ≤ effective)

/-- Positions of an agency left over from client orders. [RD:2023:813 art. 6] «Que tales posiciones deriven únicamente de la imposibilidad de la empresa de inversión de cumplir las órdenes precisas recibidas de clientes, b) que el valor total de mercado de tales posiciones no supere el 15 por ciento del capital inicial de la empresa» «revistan un carácter fortuito y provisional»
    Condition c), of a European regulation, is an input. -/
structure LeftoverPosition where
  onlyFromUnfillableOrders : Bool
  marketValue : NatCents
  initialCapital : NatCents
  meetsEuropeanConditions : Bool
  fortuitousAndProvisional : Bool
  deriving DecidableEq, Repr

def LeftoverPosition.lawful (l : LeftoverPosition) : Bool :=
  l.onlyFromUnfillableOrders && decide (100 * l.marketValue ≤ 15 * l.initialCapital) && l.meetsEuropeanConditions && l.fortuitousAndProvisional

/-- [L:2023:6 art. 131] «en ningún caso se concederá la autorización para la prestación únicamente de servicios auxiliares» -/
def authorisationPossible (asked : List Activity) (c : FirmClass) : Bool := asked.any (fun a => !a.isAncillary) && asked.all c.mayDo

/-- Own money of the firm. [L:2023:6 art. 128] «Las agencias de valores, las sociedades gestoras de carteras y las empresas de asesoramiento financiero no podrán realizar operaciones sobre valores o efectivo en nombre propio, salvo para, con sujeción a las limitaciones que reglamentariamente se establezcan, administrar su propio patrimonio.» Not named there: `none` for fund managers. National advice firms have «los mismos requisitos» as advice firms by paragraph 5. The limits are in `OrderExecution`. -/
def mayTradeInOwnName (c : FirmClass) (onlyOwnPatrimony : Bool) : Option Bool :=
  match c with
  | .securitiesCompany | .creditInstitution => some true
  | .fundManager => none
  | _ => some onlyOwnPatrimony

/-! ## Capital and board -/

/-- Least initial capital, `none` for banks and fund managers, whose rules are others. A national advice firm may have insurance in its place. [RD:2023:813 art. 66] «a) Las sociedades de valores; 750.000 euros.» «c) Las agencias de valores; 150.000 euros. d) Las agencias de valores no autorizadas a tener en depósito fondos o valores mobiliarios de su clientela; 75.000 euros. e) Las sociedades gestoras de carteras y las empresas de asesoramiento financiero deberán tener
    un capital inicial de 75.000 euros.» [RD:2023:813 art. 5] «Un capital inicial de 50.000 euros» -/
def minimumCapital (c : FirmClass) (holdsClientAssets : Bool) : Option NatCents :=
  match c with
  | .securitiesCompany => some (euros 750000)
  | .securitiesAgency => some (if holdsClientAssets then euros 150000 else euros 75000)
  | .portfolioManager | .adviceFirm => some (euros 75000)
  | .nationalAdviceFirm => some (euros 50000)
  | .creditInstitution | .fundManager => none

/-- Cover of a national advice firm. -/
structure NationalAdviceCover where
  naturalPerson : Bool
  capital : NatCents
  insuredPerClaim : NatCents
  insuredPerYear : NatCents
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 5] «con una cobertura mínima de 1.000.000 euros por reclamación de daños, y un total de 1.500.000 euros anuales para todas las reclamaciones. Las personas físicas que ofrezcan servicios de asesoramiento financiero deberán contar con el seguro» -/
def NationalAdviceCover.sufficient (n : NationalAdviceCover) : Bool :=
  (decide (euros 1000000 ≤ n.insuredPerClaim) && decide (euros 1500000 ≤ n.insuredPerYear)) || (!n.naturalPerson && decide (euros 50000 ≤ n.capital))

/-- Before the contract with a national advice firm. [RD:2023:813 art. 5] «El cliente deberá dar su consentimiento expreso con carácter previo a la contratación con una empresa de asesoramiento financiero nacional, demostrado claramente por escrito y formalizado mediante su firma o un mecanismo equivalente, de que entiende que la empresa de asesoramiento financiero nacional no puede ejercer su
    actividad profesional en todo el territorio de la Unión Europea.» -/
def nationalAdviceContractLawful (signedConsentBefore clientAbroad : Bool) : Bool := signedConsentBefore && !clientAbroad

/-- [RD:2023:813 art. 54] «El órgano de administración deberá estar compuesto por un número de miembros adecuado que será, como mínimo, de tres. Las empresas de asesoramiento financiero así como las empresas de asesoramiento financiero nacional que sean personas jurídicas podrán dotarse de un órgano de administración compuesto por un número inferior de miembros.» The article is not among those that bind banks or fund managers (`none`), and a national advice firm that is a natural person has no board. -/
def minimumDirectors : FirmClass → Option Nat
  | .adviceFirm | .nationalAdviceFirm => some 1
  | .creditInstitution | .fundManager => none
  | _ => some 3

/-! ## Days -/

inductive Silence where
  | granted
  | refused
  deriving DecidableEq, Repr

/-- Procedures before the securities commission: months to decide and what silence means. -/
inductive Procedure where
  /-- [L:2023:6 art. 131] «deberá notificarse dentro de los seis meses siguientes a la recepción de la solicitud o al momento en que se complete la documentación exigible. Cuando la solicitud no sea resuelta en el plazo anteriormente previsto, podrá entenderse desestimada.» -/
  | newFirm
  /-- [L:2023:6 art. 151] «el vencimiento del plazo máximo sin haberse notificado resolución expresa supondrá que esta tiene carácter desestimatorio» -/
  | thirdCountryFirm
  /-- [RD:2023:813 art. 63] «en el plazo de cuatro meses desde la recepción de la comunicación» «A falta de notificación en dicho plazo, se entenderá que no existe oposición.» -/
  | newDirector
  /-- Change of the list of services. [RD:2023:813 art. 13] «el plazo para resolver y notificar la resolución será de tres meses desde el momento de presentación de la modificación» -/
  | changeOfServices
  /-- Entry of an agent. [RD:2023:813 art. 15] «El plazo máximo para que la CNMV realice la inscripción será de tres meses desde que recibe la notificación correspondiente.» -/
  | agentEntry
  /-- A Spanish firm that goes outside the Union. [RD:2023:813 art. 40] «será de tres meses, a contar desde el día siguiente a la recepción de la solicitud» «legitima a la empresa para entenderla estimada por silencio administrativo» -/
  | intoThirdCountry
  deriving DecidableEq, Repr

/-- What silence means, where the text says it. For a new list of services the decree sends to the procedure of a new firm. -/
def Procedure.silence : Procedure → Option Silence
  | .newFirm | .thirdCountryFirm | .changeOfServices => some .refused
  | .newDirector | .intoThirdCountry => some .granted
  | .agentEntry => none

/-- Months to decide, where the articles covered here say it. For a new director the commission may stop the clock to ask for papers, [RD:2023:813 art. 63] «debiendo resolverse y notificarse el resultado del procedimiento en un plazo máximo de seis meses». -/
def Procedure.months (askedForPapers : Bool) : Procedure → Option Nat
  | .newFirm => some 6
  | .newDirector => some (if askedForPapers then 6 else 4)
  | .changeOfServices | .agentEntry | .intoThirdCountry => some 3
  | .thirdCountryFirm => none

/-- Steps before the first operation. [L:2023:6 art. 132] «los promotores deberán constituir la sociedad, inscribiéndola en el Registro Mercantil y posteriormente en el Registro de la CNMV que corresponda.» «Cuando se trate de empresas de asesoramiento financiero nacionales que sean personas físicas bastará con la inscripción en el registro de la CNMV» -/
def mayBegin (naturalPerson authorised inMercantileRegister inCommissionRegister : Bool) : Bool :=
  authorised && inCommissionRegister && (naturalPerson || inMercantileRegister)

/-- Last day to ask for the entry in the register. [L:2023:6 art. 135] «si transcurrido el plazo de un año, a contar desde el día siguiente a la fecha de notificación de la resolución administrativa por la que concede la autorización» -/
def lapseOfAuthorisation (p : Place) (notified : Date) : Date := adminExpiry p notified (.years 1)

/-- Notice of a new director: [RD:2023:813 art. 60] «a más tardar, dos semanas después de que hayan decidido proponer al candidato para su nombramiento» and before the appointment. -/
def directorNoticeInTime (decidedToPropose notice appointment : Date) : Bool := decide (notice ≤ decidedToPropose.addDays 14) && decide (notice < appointment)

/-- Notice of a new head of internal control or finance of a significant firm. [RD:2023:813 art. 60] «sin demora y, como máximo, en un plazo de quince días desde su nombramiento» In administrative terms days are working days. -/
def keyPostNoticeBy (p : Place) (appointed : Date) : Date := adminDaysExpiry p appointed 15

/-! ## Breach of the reservation -/

/-- The coercive fine. [L:2023:6 art. 129] «serán impuestas multas coercitivas por importe de hasta quinientos mil euros, que podrán ser reiteradas con ocasión de posteriores requerimientos» [RD:2023:813 art. 9] «será de treinta días» «Los requerimientos se formularán previa audiencia de la persona o entidad interesada» A term in days of an administrative body: count working days from the notice of the order. -/
def coerciveFineLawful (heardBeforeOrder : Bool) (workingDaysSinceOrder : Nat) (goesOn : Bool) (amount : NatCents) : Bool := heardBeforeOrder && goesOn && decide (30 < workingDaysSinceOrder) && decide (amount ≤ euros 500000)

/-- Entry of an unlawful name or object in a public register. [L:2023:6 art. 129] «Cuando, no obstante, tales inscripciones se hayan practicado, serán nulas de pleno derecho» «Dicha nulidad no perjudicará los derechos de terceros de buena fe» -/
def unlawfulEntryEffective (thirdPartyInGoodFaith : Bool) : Bool := thirdPartyInGoodFaith

/-! ## Agents -/

/-- A tied agent (*agente vinculado*). -/
structure Agent where
  principal : FirmClass
  /-- The principal, if a national advice firm, is a natural person. -/
  principalNaturalPerson : Bool
  /-- The agent is itself an advice firm or a national one. -/
  agentIsAdviceFirm : Bool
  employeeOfInvestmentFirm : Bool
  /-- Acts for another firm outside the group. -/
  actsForOtherGroup : Bool
  honourableAndCompetent : Bool
  /-- An agent that is a legal person: its object allows the activity, and it has the capital of its form and at least one director. -/
  legalPersonFits : Bool
  /-- The firm checked, before the contract, the agent's organisation, means and systems (and the finances of a legal person), with a good result. -/
  checkedBefore : Bool
  powerInMercantileRegister : Bool
  /-- Entered in the register of the securities commission, or, when the principal is a bank, in that of the Banco de España. -/
  inSupervisorsRegister : Bool
  writtenContract : Bool
  deriving DecidableEq, Repr

/-- When an agent may begin. [L:2023:6 art. 130] «deberán ser inscritos en el registro de la CNMV para poder iniciar su actividad» [RD:2023:813 art. 14] «Las personas físicas ligadas por una relación laboral a la propia entidad o a cualquier otra que preste servicios de inversión» «salvo que ambas entidades pertenezcan al mismo grupo» «Las empresas de asesoramiento financiero y las empresas de asesoramiento
    financiero nacional no podrán ser agentes de otra empresa de servicios de inversión» [RD:2023:813 art. 15] «deberán inscribir con carácter previo los poderes de los agentes en el Registro Mercantil» [RD:2023:813 art. 16] «Actuar en exclusiva para una sola empresa de servicios de inversión o empresa de asesoramiento financiero nacional que sea persona jurídica, o para varias del mismo grupo.» [RD:2023:813 art. 17]
    «Sin perjuicio del correspondiente apoderamiento notarial, que deberá estar inscrito en el Registro Mercantil en el que se detalle el alcance de la representación y su ámbito geográfico, el contrato privado de representación se celebrará por escrito»
    «Las entidades condicionarán la contratación de sus agentes a la comprobación satisfactoria de los aspectos mencionados» [RD:2023:813 art. 14] «La actuación como agente de las personas jurídicas quedará condicionada a la compatibilidad de dicha actividad con su objeto social.» For banks [RD:2023:813 art. 15] «los agentes se inscribirán en el registro que, a tal efecto, exista en el Banco de España».
    `none` for a fund manager: article 130 is not in its list. -/
def Agent.mayStart (a : Agent) : Option Bool :=
  if a.principal = .fundManager then none else some <|
  !(decide (a.principal = .nationalAdviceFirm) && a.principalNaturalPerson) && !a.agentIsAdviceFirm && !a.employeeOfInvestmentFirm && !a.actsForOtherGroup &&
    a.honourableAndCompetent && a.legalPersonFits && a.checkedBefore && a.powerInMercantileRegister && a.inSupervisorsRegister && a.writtenContract

/-- What the private contract with the agent must say. -/
structure AgencyContract where
  written : Bool
  scopeOfOperationsAndServices : Bool
  billingSettlementAndCollection : Bool
  personalDealsOfAgent : Bool
  /-- For a mandate for one operation only. -/
  singleOperation : Bool
  operationDescribed : Bool
  signedByAgent : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 17] «especificará, de forma exhaustiva, el ámbito de las operaciones y servicios en que podrá actuar el agente, el sistema de facturación, liquidación y cobro de los servicios de representación, y el régimen excepcional de las operaciones personales del agente» «Los mandatos con poderes para una sola operación deberán formularse igualmente por escrito y detallarán, de forma específica, la
    operación singular de que se trate» «Asimismo, deberá figurar la firma de aceptación del mandatario» -/
def AgencyContract.complete (c : AgencyContract) : Bool :=
  c.written && c.scopeOfOperationsAndServices && c.billingSettlementAndCollection && c.personalDealsOfAgent &&
    (!c.singleOperation || (c.operationDescribed && c.signedByAgent))

/-- Services that an agent may give in the name of the firm, beyond promotion. [L:2023:6 art. 130] «los servicios y actividades de inversión previstos en el artículo 125.1.a), e) y g)» [RD:2023:813 art. 14] «no pudiendo prestar estos agentes el servicio de asesoramiento en materia de inversión del artículo 125.1.g)» for agents of advice firms. `none` for a fund manager. -/
def agentMayProvide (principal : FirmClass) (a : Activity) : Option Bool :=
  match principal with
  | .fundManager => none
  | .adviceFirm | .nationalAdviceFirm => some false
  | _ => some <| (a == .receptionTransmission || a == .placingWithoutCommitment || a == .advice) && principal.mayDo a

/-- One act of an agent with a client. -/
structure AgentAct where
  /-- Money of the client, cash too, passed through the agent or his account, however shortly. -/
  touchedFunds : Bool
  touchedSecurities : Bool
  chargedClient : Bool
  subdelegated : Bool
  /-- Holds a power of the investor. -/
  representsInvestor : Bool
  /-- Said for whom he acts, and with what power. -/
  disclosedStatus : Bool
  clientAskedForPower : Bool
  showedNotarialPower : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 17] «sin que los fondos puedan estar ni siquiera de manera transitoria en poder o en cuenta del agente» «En ningún caso, los valores o instrumentos financieros de la clientela podrán, ni siquiera transitoriamente, estar en poder o en depósito de los agentes» [RD:2023:813 art. 16] «No percibir de la clientela honorarios, comisiones o cualquier otro tipo de remuneración. e) No podrán subdelegar sus
    actuaciones.» «No ostentar representación alguna de los inversores» [RD:2023:813 art. 18] «los agentes estarán obligados a exhibir el apoderamiento notarial a todos los clientes que lo soliciten» -/
def AgentAct.lawful (a : AgentAct) : Bool :=
  !a.touchedFunds && !a.touchedSecurities && !a.chargedClient && !a.subdelegated && !a.representsInvestor && a.disclosedStatus && (!a.clientAskedForPower || a.showedNotarialPower)

/-- Who answers to the client for the acts of an agent. [L:2023:6 art. 130] «Los agentes actuarán en todo momento por cuenta y bajo responsabilidad plena e incondicional de las empresas de servicios de inversión» -/
def firmLiableForAgent (_agentBrokeInstructions : Bool) : Bool := true

/-- Pay by levels: the volume of agents more than two steps below may not count. [RD:2023:813 art. 17] «al volumen de actividad desarrollada por otros agentes que se encuentren situados en niveles inferiores en más de dos escalones» -/
def levelPayLawful (stepsBelow : Nat) : Bool := decide (stepsBelow ≤ 2)

/-- What a principal does when the relation ends. [RD:2023:813 art. 15] «deberá otorgar escritura de revocación de poder e inscribirla en el Registro Mercantil, y comunicarlo inmediatamente a la CNMV» -/
def agencyEndedProperly (revocationDeed registered toldAtOnce : Bool) : Bool := revocationDeed && registered && toldAtOnce

/-! ## Firms from abroad -/

inductive Origin where
  /-- Another state of the Union; `noticeReceived`: the commission has the notice of the home authority. -/
  | union (coveredByHomeAuthorisation noticeReceived : Bool)
  /-- `branchDemanded`: the commission has asked for a branch also for professional clients. -/
  | thirdCountry (authorised hasBranch branchDemanded : Bool)
  deriving DecidableEq, Repr

/-- How the relation with the client began. -/
structure Contact where
  /-- Only the client took the step. -/
  clientInitiative : Bool
  /-- The firm, somebody for it or closely linked to it canvassed or advertised in Spain. -/
  promotedInSpain : Bool
  /-- A new kind of product or service that the client did not ask for. -/
  newCategory : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 39] «a iniciativa exclusiva de dicha persona, se entenderá que dicha actividad no tiene lugar en territorio español» «La iniciativa de tales personas no facultará a la empresa del tercer país a comercializar nuevas categorías de productos de inversión o servicios de inversión para dichas personas.» «Sin perjuicio de las relaciones intragrupo» promotion in Spain ends it:
    «no podrá considerarse que dichos servicios se prestan a iniciativa exclusiva de la clientela» -/
def Contact.outsideSpain (c : Contact) : Bool := c.clientInitiative && !c.promotedInSpain && !c.newCategory

/-- Whether a foreign firm may serve a client in Spain. `professionalOnRequest`: a client treated as professional at his own request (article 195). [L:2023:6 art. 145] «a condición de que los correspondientes servicios y actividades estén cubiertos por la autorización» «No obstante lo dispuesto en el apartado anterior, la apertura de la sucursal en España o, a falta de ésta, la utilización de agentes vinculados
    establecidos en España, estará condicionada a que la CNMV reciba una comunicación de la autoridad competente» [L:2023:6 art. 147] «podrá iniciarse una vez que la CNMV haya recibido una comunicación de la autoridad competente del Estado miembro de origen» [L:2023:6 art. 149] «a clientes minoristas o a los clientes profesionales a que se refiere el artículo 195, deberá establecer una sucursal en España» «la CNMV podrá exigir que la empresa de un tercer país que preste o se proponga prestar en España servicios y actividades de inversión» to other clients «establezcan una sucursal en España» [L:2023:6 art. 151]
    «requerirán de la autorización de la CNMV» -/
def foreignMayServe (o : Origin) (c : ClientClass) (professionalOnRequest : Bool) (k : Contact) : Bool :=
  match o with
  | .union covered notice => covered && notice
  | .thirdCountry authorised branch demanded =>
      k.outsideSpain || (authorised && (branch || !(decide (c = .retail) || professionalOnRequest || demanded)))

/-- A Spanish firm outside the Union. [L:2023:6 art. 150] «deberán obtener previamente una autorización de la CNMV» [RD:2023:813 art. 5] «Tampoco podrán prestar servicios en Estados no miembros de la Unión Europea» Article 150 speaks of investment firms; `none` for banks and fund managers. -/
def spanishMayServeThirdCountry (c : FirmClass) (authorisedForIt : Bool) : Option Bool :=
  match c with
  | .creditInstitution | .fundManager => none
  | .nationalAdviceFirm => some false
  | _ => some authorisedForIt

/-! ## Theorems -/

/-- The classes stand in a chain: what an advice firm may do a portfolio manager may, an agency may, and a securities company may. -/
theorem class_chain (a : Activity) :
    (FirmClass.adviceFirm.mayDo a = true → FirmClass.portfolioManager.mayDo a = true) ∧ (FirmClass.portfolioManager.mayDo a = true → FirmClass.securitiesAgency.mayDo a = true) ∧
      (FirmClass.securitiesAgency.mayDo a = true → FirmClass.securitiesCompany.mayDo a = true) := by cases a <;> decide

/-- The class is a ceiling: a service in the authorisation that the class cannot give does not help. -/
theorem class_is_ceiling (p : Provider) (a : Activity) (h : p.cls.mayDo a = false) : p.mayProvide a = false := by simp [Provider.mayProvide, h]

/-- What a firm that may not hold client assets may do never includes custody. -/
theorem no_custody_without_assets (c : FirmClass) (h : c.mayHoldClientAssets = false) : c.mayDo .custody = false := by cases c <;> simp_all [FirmClass.mayHoldClientAssets, FirmClass.mayDo]

/-- An authorisation for custody alone cannot be had, whatever the class. -/
theorem no_custodian_only (c : FirmClass) : authorisationPossible [.custody] c = false := by cases c <;> decide

/-- FINDING: article 129.1 reserves canvassing of clients to the authorised firms and to the agents of article 127, but article 127 is about ancillary activities; the agents stand in article 130. Read by the letter no agent could canvass, although article 130 says that they are appointed for that.
    [L:2023:6 art. 129] «a través de los agentes regulados en el artículo 127» [L:2023:6 art. 130] «Igualmente, podrán designarlos para captar negocio» The theorem keeps what article 130 lets the agent of an agency do. -/
theorem agents_do_canvass : agentMayProvide .securitiesAgency .receptionTransmission = some true ∧ agentMayProvide .securitiesAgency .execution = some false := by decide

/-- FINDING: article 123.2.a) takes out of the whole law whoever may not hold client assets and gives no other service than orders on securities or advice. By the letter that is every advice firm of article 128.1.d) and 128.5.a), and every adviser without authorisation, so that the exemption empties the reservation of article 129 for advice; article 4.4.c) of the decree repeats the words and adds only to whom the orders
    may be sent. [L:2023:6 art. 128] «Estas empresas no estarán autorizadas a tener fondos o valores de clientes» [L:2023:6 art. 129] «Ninguna persona o entidad podrá, sin haber obtenido la preceptiva autorización» The code therefore does not answer. -/
theorem finding_exemption_against_reservation (p : Practice) (h : p.habitual = true) :
    outsiderMayDo .advice p (some .noAssetsOnlyOrdersOrAdvice) = none ∧ FirmClass.adviceFirm.mayHoldClientAssets = false ∧
      FirmClass.adviceFirm.mayDo .advice = true ∧ Activity.advice.reserved = true := by
  simp [outsiderMayDo, h, Activity.reserved, Exemption.holds, FirmClass.mayHoldClientAssets, FirmClass.mayDo]

/-- An agent of a bank is entered at the Banco de España, but nobody starts without an entry. -/
theorem agent_needs_entry (a : Agent) (h : a.inSupervisorsRegister = false) : a.mayStart ≠ some true := by
  unfold Agent.mayStart; split <;> simp [h]

/-- The paid adviser of another trade is not exempt; the unpaid one is. -/
theorem side_advice (p : Practice) (h : p.habitual = true) :
    outsiderMayDo .advice p (some (.adviceWithinOtherProfession true)) = some false ∧ outsiderMayDo .advice p (some (.adviceWithinOtherProfession false)) = some true := by
  simp [outsiderMayDo, h, Activity.reserved, Exemption.holds]

/-- An agent never manages portfolios, whatever the principal. -/
theorem agent_never_manages (c : FirmClass) : agentMayProvide c .portfolioManagement ≠ some true := by cases c <;> decide

/-- Cash through the hands of an agent is unlawful, also for a minute and also when it reached the firm. -/
theorem cash_through_agent (a : AgentAct) (h : a.touchedFunds = true) : a.lawful = false := by simp [AgentAct.lawful, h]

/-- A firm from outside the Union without a branch: for retail clients only at their own initiative. -/
theorem third_country_retail (auth req : Bool) (k : Contact) : foreignMayServe (.thirdCountry auth false false) .retail req k = k.outsideSpain := by
  cases h : k.outsideSpain <;> simp [foreignMayServe, h]

/-- A clause by which the client declares his own initiative does not help a firm that advertised here. -/
theorem promotion_ends_initiative (k : Contact) (h : k.promotedInSpain = true) : k.outsideSpain = false := by simp [Contact.outsideSpain, h]

/-- Capital grows with the chain of classes. -/
theorem capital_chain : (minimumCapital .nationalAdviceFirm false).getD 0 ≤ (minimumCapital .adviceFirm false).getD 0 ∧ (minimumCapital .adviceFirm false).getD 0 ≤ (minimumCapital .securitiesAgency true).getD 0 ∧
    (minimumCapital .securitiesAgency true).getD 0 ≤ (minimumCapital .securitiesCompany true).getD 0 := by decide

/-! ## Worked cases -/

/-- An agency lends a client money to buy shares. -/
example : (Provider.mk .securitiesAgency true [.execution, .custody, .creditToInvestors]).mayProvide .creditToInvestors = false := by decide

/-- A paid adviser to the public in general, unregistered, who also writes a newsletter. -/
example : outsiderMayDo .advice ⟨true, false, true, true⟩ none = some false ∧ outsiderMayDo .research ⟨true, false, true, true⟩ none = some true := by decide

/-- Bank from outside the Union with authorisation but no branch: a professional by nature yes, one on request no. -/
example : foreignMayServe (.thirdCountry true false false) .professional false ⟨false, true, false⟩ = true ∧ foreignMayServe (.thirdCountry true false false) .professional true ⟨false, true, false⟩ = false := by decide

/-- A natural person with capital of 60 000 euros and no insurance. -/
example : (NationalAdviceCover.mk true (euros 60000) 0 0).sufficient = false ∧ (NationalAdviceCover.mk false (euros 60000) 0 0).sufficient = true := by decide

end SpanishLaw.Business.InvestmentServices
