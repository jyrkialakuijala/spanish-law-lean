import SpanishLaw.Business.ClientClassification
import SpanishLaw.Core.Days

/-!
# Suitability, appropriateness, execution only, warnings

What a firm must know of its client before it advises, manages, sells or executes; the exact warnings and handwritten words; and the special rules for
own-funds instruments and other bail-inable debt sold to retail clients.

COVERS L:2023:6 202-209
COVERS L:2023:6 211-212
COVERS RD:2023:813 128
COVERS L:2023:6 dt-7
COVERS RD:2023:813 116-117
COVERS BOE-A-2013-6658 norma-segunda, norma-tercera, norma-cuarta, norma-quinta, norma-sexta
COVERS BOE-A-2018-4247 norma-primera, norma-segunda, norma-tercera, norma-cuarta
LEFT OUT L:2023:6 203: general reference to the articles that follow and to the European regulation
LEFT OUT RD:2023:813 128: target market, see `Business/ProductGovernance`; only the ban on sales to retail clients is here
LEFT OUT L:2023:6 209: the technical conditions of Regulation (EU) 575/2013 in letter c)
LEFT OUT BOE-A-2013-6658 norma-adicional: exchanges of hybrid instruments run by the resolution fund in 2013
LEFT OUT BOE-A-2018-4247 norma-primera: list of domestic and foreign firms bound; norma segunda applies to all of them alike
LEFT OUT BOE-A-2013-6658 norma-segunda: the same list; agents of firms from other member states are included, services without agent or branch are not
LEFT OUT BOE-A-2018-4247 dt-unica: first statement after the circular began in 2018
Articles 54 to 57 of Delegated Regulation (EU) 2017/565 are only named by the Spanish text: what the questionnaire asks in detail, how old answers may
be, and who is asked for a client without capacity is not in it. Preferences on sustainability appear in the Spanish text only in product governance
(`Business/ProductGovernance`).
-/

namespace SpanishLaw.Business.SuitabilityAppropriateness

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification

/-! ## Which test -/

inductive Test where
  /-- *Idoneidad*: knowledge and experience, financial situation, objectives. -/
  | suitability
  /-- *Conveniencia*: knowledge and experience. -/
  | appropriateness
  | none
  deriving DecidableEq, Repr

/-- The order of a client, as far as the exemption for execution only looks at it. -/
structure ExecutionOnly where
  /-- Only execution or reception and transmission, with or without ancillary services. -/
  onlyExecutionOrTransmission : Bool
  /-- A new credit or loan is given for the operation. -/
  creditGranted : Bool
  /-- The credit stays within existing limits of loans, current accounts or overdrafts of the client. -/
  creditWithinExistingLimits : Bool
  nonComplex : Bool
  /-- The service is given at the initiative of the client. -/
  clientInitiative : Bool
  /-- The client was clearly told that no evaluation is made and that it has no such protection. -/
  warned : Bool
  /-- The duties on conflicts of interest are kept. -/
  conflictsRulesKept : Bool
  deriving DecidableEq, Repr

/-- Every condition is needed. [L:2023:6 art. 207] «Cuando la entidad preste exclusivamente el servicio de ejecución o recepción y transmisión de órdenes de
    clientes, con o sin prestación de servicios auxiliares, a excepción de la concesión de créditos o préstamos en virtud del artículo 126.b), que no se
    refieran a límites crediticios existentes de préstamos, cuentas corrientes y autorizaciones de descubiertos de clientes, no tendrá que seguir el
    procedimiento descrito en el artículo 205 siempre que se cumplan todas las siguientes condiciones: a) Que la orden se refiera a instrumentos financieros
    no complejos; b) que el servicio se preste a iniciativa del cliente o posible cliente; c) que la entidad haya informado al cliente o posible cliente con
    claridad de que no está obligada a evaluar la conveniencia del instrumento financiero ofrecido o del servicio prestado y que, por tanto, el cliente no
    goza de la protección de las normas de conducta establecidas en esta ley. Dicha advertencia podrá realizarse en un formato normalizado; y d) que la
    entidad cumpla lo dispuesto en el artículo 198.» -/
def ExecutionOnly.exempt (e : ExecutionOnly) : Bool :=
  e.onlyExecutionOrTransmission && (!e.creditGranted || e.creditWithinExistingLimits) && e.nonComplex && e.clientInitiative && e.warned &&
    e.conflictsRulesKept

/-- The test that a service needs. [L:2023:6 art. 204] «Cuando preste servicios de asesoramiento en materia de inversiones o de gestión de carteras»
    [L:2023:6 art. 205] «Cuando se presten servicios distintos del servicio de asesoramiento en materia de inversiones o de gestión de carteras, la empresa de
    servicios de inversión deberá solicitar al cliente o cliente potencial que facilite información sobre sus conocimientos y experiencia» An eligible
    counterparty has neither, but only in the services where that class exists: in advice and portfolio management the client is a professional at most. The law
    makes no exception from article 205 for professionals; what may be presumed of them there is in the European regulation. The same rules bind investment
    firms, banks and fund managers (`ProviderKind.lawBinds`); national advice firms in advice. -/
def testFor (c : ClientClass) (s : Service) (e : ExecutionOnly) : Test :=
  if s = .advice ∨ s = .portfolioManagement then .suitability
  else if c = .eligibleCounterparty && s.admitsCounterparty then .none
  else if e.exempt then .none else .appropriateness

/-- The test for a sale to a client of an instrument that may be one of article 209. [L:2023:6 art. 209] «El comercializador o colocador entre clientes o inversores
    minoristas de los instrumentos financieros deberá evaluar la idoneidad de dichos instrumentos para el cliente conforme a lo establecido en el artículo 204 de esta
    ley.» So suitability is tested without advice, and execution only does not help. `underArticle209`: the instrument is of paragraph 1, below a unit of
    100 000 euros and outside the exceptions. -/
def testForSale (c : ClientClass) (s : Service) (e : ExecutionOnly) (underArticle209 : Bool) : Test :=
  if c = .retail && underArticle209 then .suitability else testFor c s e

/-! ## Suitability -/

/-- What the firm knows of the client. -/
structure Known where
  knowledgeAndExperience : Bool
  /-- With the capacity to bear losses. -/
  financialSituation : Bool
  /-- With the tolerance of risk. -/
  objectives : Bool
  deriving DecidableEq, Repr

/-- Whether the information is enough to recommend or to manage. [L:2023:6 art. 204] «obtendrá la información necesaria sobre los conocimientos y experiencia del
    cliente o posible cliente en el ámbito de inversión correspondiente al tipo concreto de producto o servicio, su situación financiera, incluida su
    capacidad para soportar pérdidas, y sus objetivos de inversión incluida su tolerancia al riesgo» «En el caso de clientes profesionales, la empresa no
    tendrá que obtener información sobre los conocimientos y experiencia del cliente en relación con los productos, operaciones y servicios para los cuales
    ha obtenido la clasificación de cliente profesional.» The class is the one for this product; the financial situation and the objectives must be known
    of a professional too. -/
def Known.enough (k : Known) (c : ClientClass) : Bool :=
  (k.knowledgeAndExperience || c == .professional) && k.financialSituation && k.objectives

/-- Whether an instrument may be recommended. [L:2023:6 art. 204] «Cuando la empresa no obtenga la información prevista en el primer apartado, no le recomendará
    servicios y actividades de inversión o instrumentos financieros al cliente o cliente potencial.» No warning and no signature replaces the missing
    information. A package must be suitable «considerado de forma global».
    [RD:2023:813 art. 116] «Las entidades tendrán en cuenta lo dispuesto en los artículos 54 y 55 del Reglamento Delegado (UE) 2017/565» -/
def mayRecommend (k : Known) (c : ClientClass) (suitableAsAWhole : Finding) : Bool := k.enough c && suitableAsAWhole.isEstablished

/-- A recommended switch. [L:2023:6 art. 204] «Se considerará cambio de instrumentos financieros la venta de un instrumento financiero y la compra de otro, o el
    ejercicio del derecho a efectuar un cambio con respecto a un instrumento financiero ya existente.» -/
structure Switch where
  informationOnInvestments : Bool
  costsAndBenefitsAnalysed : Bool
  /-- The client was told whether the benefits are greater than the costs, or not. -/
  clientToldResult : Bool
  deriving DecidableEq, Repr

/-- The services of whoever moves the client from one instrument to another. [L:2023:6 art. 204] «las empresas obtendrán la información necesaria sobre las
    inversiones del cliente y analizarán los costes y beneficios del cambio de instrumentos financieros. Cuando presten servicios de asesoramiento en
    materia de inversión, las empresas de servicios de inversión comunicarán al cliente si los beneficios del cambio de instrumentos financieros son
    superiores a los costes que ese cambio lleva aparejados o no.» The manager of a portfolio analyses; the adviser also tells. The text does not forbid a
    switch whose costs are greater, but then the client must be told so. `owed` is `reportsOwed`: a professional has this only if it asked. -/
def Switch.lawful (w : Switch) (s : Service) (owed : Bool) : Bool :=
  !owed || (w.informationOnInvestments && w.costsAndBenefitsAnalysed && (w.clientToldResult || s != .advice))

/-- Which of the reports of articles 202 and 204 a client gets. [L:2023:6 art. 202] «Los requisitos establecidos en el apartado anterior y en el artículo 204,
    apartados 3, 6, 7 y 8, no se aplicarán a servicios prestados a clientes profesionales salvo que estos informen en formato electrónico o en papel a la
    empresa de que desean beneficiarse de los derechos previstos en esas disposiciones.» -/
def reportsOwed (c : ClientClass) (professionalAskedForThem : Bool) : Bool :=
  match c with
  | .retail => true
  | .professional => professionalAskedForThem
  | .eligibleCounterparty => false

/-- When the statement of suitability reached the client. -/
structure Statement where
  inDurableMedium : Bool
  /-- Says which advice was given and how it fits preferences, objectives and other characteristics. -/
  explainsFit : Bool
  beforeOperation : Bool
  /-- The contract was made by a means of distance communication that prevents delivery beforehand. -/
  distancePreventsDelivery : Bool
  /-- Delivered immediately after the client was bound. -/
  immediatelyAfter : Bool
  clientConsentedToLaterDelivery : Bool
  clientOfferedDelay : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 204] «la empresa de servicios de inversión proporcionará al cliente, antes de que se efectúe la operación, una declaración de idoneidad en soporte
    duradero en la que se especifique el asesoramiento proporcionado y de qué manera este asesoramiento se ajusta a las preferencias, objetivos y otras
    características del cliente minorista» «siempre y cuando concurran las condiciones siguientes: a) el cliente haya consentido en recibir la declaración de
    idoneidad sin demora indebida tras la conclusión de la operación, y b) la empresa de servicios de inversión haya dado al cliente la opción de demorar la
    operación con el fin de recibir de antemano la declaración de idoneidad.» `owed` is `reportsOwed` for this client. -/
def Statement.lawful (t : Statement) (owed : Bool) : Bool :=
  !owed || (t.inDurableMedium && t.explainsFit &&
    (t.beforeOperation || (t.distancePreventsDelivery && t.immediatelyAfter && t.clientConsentedToLaterDelivery && t.clientOfferedDelay)))

/-- The description of the recommendation that the circular adds. [BOE-A-2013-6658 art. norma-tercera] «cada vez que efectúen una recomendación» «la descripción deberá
    referirse al menos a los términos en que se haya clasificado el producto o servicio de inversión tanto desde el punto de vista del riesgo de mercado, de
    crédito y de liquidez, como de su complejidad, así como a la evaluación de la idoneidad realizada al cliente en sus tres componentes» «La descripción podrá
    ser abreviada cuando se realicen recomendaciones sobre un mismo tipo o familia de productos de forma reiterada.» For professionals «la entidad podrá omitir esta
    explicación en lo relativo a los conocimientos y experiencia así como a su situación financiera, en este último caso, salvo que se trate de un cliente de los
    enumerados en la letra e)», that is a professional on request, whose financial situation is always explained. -/
structure Description where
  marketRisk : Bool
  creditRisk : Bool
  liquidityRisk : Bool
  complexity : Bool
  threeComponentsOfClient : Bool
  deriving DecidableEq, Repr

def Description.complete (d : Description) : Bool :=
  d.marketRisk && d.creditRisk && d.liquidityRisk && d.complexity && d.threeComponentsOfClient

/-- Which components of the client may be left out of the description. -/
def omittableInDescription (byLaw onRequest : Bool) : Known :=
  ⟨byLaw || onRequest, byLaw && !onRequest, false⟩

/-- Whether a periodic report says anew how the investment fits. [L:2023:6 art. 204] «Cuando una empresa de servicios de inversión preste servicios de gestión de
    carteras o haya informado al cliente de que efectuará una evaluación periódica de idoneidad, el informe periódico deberá contener un estado actualizado de
    cómo la inversión se ajusta a las preferencias, objetivos y otras características del cliente minorista.» `owed` is `reportsOwed` for this client. -/
def periodicFitReport (s : Service) (periodicAssessmentPromised owed : Bool) : Bool := owed && (s == .portfolioManagement || periodicAssessmentPromised)

/-! ## Appropriateness -/

/-- Outcome of the appropriateness test. -/
inductive Outcome where
  | appropriate
  | notAppropriate
  /-- The client gave no information or not enough. -/
  | insufficientInformation
  deriving DecidableEq, Repr

/-- The handwritten words of the client (in the telephone spoken and recorded, on screen typed). -/
inductive Handwriting where
  /-- [BOE-A-2013-6658 art. norma-cuarta] «Este es un producto complejo y por falta de información no ha podido ser evaluado como conveniente para mí.» -/
  | notEvaluated
  /-- [BOE-A-2013-6658 art. norma-cuarta] «Este producto es complejo y se considera no conveniente para mí.» -/
  | notAppropriate
  /-- [BOE-A-2018-4247 art. norma-segunda] «Producto difícil de entender. La CNMV considera que, en general, no es conveniente para inversores minoristas.» -/
  | hardToUnderstand
  deriving DecidableEq, Repr

/-- What the seller must do outside advice and portfolio management. -/
structure Duties where
  warnInappropriate : Bool
  warnNotEvaluated : Bool
  /-- Warning that the securities commission holds the product not adequate for retail clients. -/
  warnHardToUnderstand : Bool
  handwriting : List Handwriting
  deriving DecidableEq, Repr

/-- The duties for an instrument, by outcome. `hard` is an instrument of the list of the second rule of Circular 1/2018 sold to a retail client without
    exemption (`hardWarningDue`); such an instrument is entered as complex too.
    [L:2023:6 art. 205] «Cuando, con base en la información prevista en el apartado 1, la entidad considere que el producto o el servicio de inversión no es adecuado
    para el cliente, se lo advertirá.» «Cuando el cliente no proporcione la información indicada en el apartado 1 o esta sea insuficiente, la entidad le
    advertirá de que dicha decisión le impide determinar si el servicio de inversión o producto previsto es adecuado para él.» «En caso de que el servicio de
    inversión se preste en relación con un instrumento complejo, se exigirá que el documento contractual incluya, junto a la firma del cliente, una expresión
    manuscrita, en los términos que determine la CNMV» The client may still buy after the warning: the text forbids the sale nowhere in this article.
    [RD:2023:813 art. 117] «las entidades podrán facilitar las advertencias previstas en los apartados 4 y 5 de dicho artículo en un formato normalizado»
    [BOE-A-2018-4247 art. norma-segunda] «ambas advertencias se realizarán conjuntamente» «no resultará necesario recabar la expresión manuscrita referida en el
    apartado 4, bastando con recabar la expresión manuscrita contemplada en el apartado 4 de la norma cuarta de la Circular 3/2013» «bastará con recabar la
    expresión manuscrita referida en el apartado 4» -/
def duties (o : Outcome) (complex hard : Bool) : Duties where
  warnInappropriate := o == .notAppropriate
  warnNotEvaluated := o == .insufficientInformation
  warnHardToUnderstand := hard
  handwriting :=
    match o with
    | .appropriate => if hard then [.hardToUnderstand] else []
    | .notAppropriate => if complex || hard then [.notAppropriate] else []
    | .insufficientInformation => if hard then [.hardToUnderstand] else if complex then [.notEvaluated] else []

/-- Whether the client gets a copy of the evaluation. [L:2023:6 art. 205] «La entidad entregará una copia al cliente del documento que recoja la evaluación
    realizada conforme a este artículo.» [BOE-A-2013-6658 art. norma-cuarta] «Esta documentación deberá entregarse cada vez que se realice la evaluación de un tipo o
    familia de productos determinados.» So a copy is due also when the result is positive. -/
def copyDue (evaluationMade : Bool) : Bool := evaluationMade

/-- Whether a clause that no advice was given is valid in the form of the circular. [BOE-A-2013-6658 art. norma-cuarta] «deberá recabar junto a la firma del cliente una
    expresión manuscrita que dirá: “No he sido asesorado en esta operación”» It is asked of retail clients and of professionals on request, for complex
    instruments. A client who was advised cannot be made to write it: then the service was advice and article 204 governs. -/
def noAdviceClauseLawful (reallyNoAdvice : Bool) (retailOrOnRequest complex handwritten : Bool) : Bool :=
  reallyNoAdvice && (!(retailOrOnRequest && complex) || handwritten)

/-- What the register of evaluated clients shows for each client and product. [L:2023:6 art. 206] «deberán mantener, en todo momento, un registro de las evaluaciones
    de conveniencia efectuadas» [BOE-A-2013-6658 art. norma-quinta] «Ello sin perjuicio de que las entidades puedan realizar tantas evaluaciones a los
    clientes como estimen oportunas.» «permitirá identificar la fecha a partir de la cual la entidad consideró no adecuado cada tipo de producto
    para cada cliente concreto, registrando igualmente, cuando resulte necesario, la fecha a partir de la que dejó de considerarse no adecuado» «las entidades
    deberán facilitar de forma gratuita la información sobre su situación particular contenida en este registro a los clientes que la soliciten» -/
structure RegisterEntry where
  notAdequateFrom : Date
  adequateAgainFrom : Option Date
  deriving DecidableEq, Repr

/-- Whether a product counts as not adequate on a day, by the register. -/
def RegisterEntry.notAdequateOn (e : RegisterEntry) (d : Date) : Bool :=
  decide (e.notAdequateFrom ≤ d) && (match e.adequateAgainFrom with | none => true | some a => decide (d < a))

/-! ## Complex instruments -/

/-- Kinds of instrument that article 208 names. -/
inductive Instrument where
  /-- Shares of companies on a regulated market, equivalent third-country market or multilateral facility. -/
  | listedShares (embedsDerivative : Bool)
  /-- Shares of companies not traded there. -/
  | unlistedShares
  | moneyMarket (embedsDerivative obscureStructure : Bool)
  /-- Bonds and other securitised debt. -/
  | debt (traded embedsDerivative obscureStructure bailInable : Bool)
  /-- Units of a UCITS. -/
  | ucits (structured : Bool)
  /-- Shares or units of other collective investment. -/
  | otherFund
  | structuredDeposit (obscureStructure : Bool)
  /-- Convertible, warrant, subscription right: a security that gives a right to other securities or to cash by reference. -/
  | rightToSecurities
  /-- Option, future, swap, forward, contract for differences, credit derivative, emission right. -/
  | derivative
  deriving DecidableEq, Repr

/-- `some true` when the law names the instrument as non-complex, `some false` when it names it as not non-complex, `none` when article 57 of the
    European regulation decides. [L:2023:6 art. 208] «Las acciones admitidas a negociación en un mercado regulado o en un mercado equivalente de un tercer país o en un
    SMN, cuando se trate de acciones en sociedades, y excluidas las acciones en instituciones de inversión colectiva distintas de los organismos de inversión
    colectiva en valores mobiliarios (OICVM) y las acciones que incorporen derivados.» «Las participaciones y acciones en OICVM, excluidos los OICVM estructurados»
    «Además de los instrumentos previstos en el apartado anterior, tendrán también la consideración de instrumentos financieros no complejos, aquellos en los que
    concurran las condiciones establecidas en el artículo 57» «no se considerarán instrumentos financieros no complejos: a) Los valores que den derecho a adquirir o
    a vender otros valores negociables» «Los bonos y obligaciones u otras formas de deuda titulizada, incluidos los recibos de depositario representativos de tales
    valores, que a su vez sean pasivos admisibles para la recapitalización interna» -/
def Instrument.nonComplex : Instrument → Option Bool
  | .listedShares false => some true
  | .listedShares true | .unlistedShares | .otherFund => none
  | .moneyMarket d o => if d || o then none else some true
  | .debt _ _ _ true => some false
  | .debt true false false false => some true
  | .debt _ _ _ false => none
  | .ucits s => if s then none else some true
  | .structuredDeposit o => if o then none else some true
  | .rightToSecurities | .derivative => some false

/-! ## The special warnings to retail clients -/

/-- The list of particularly complex instruments. Percentages in basis points. -/
inductive SpecialKind where
  /-- Letter a): own funds of a bank of tier 1, additional tier 1 or tier 2. -/
  | ownFunds (nonComplexShare : Bool)
  /-- Letter b): debt or contract whose repayment depends on credit events. -/
  | creditLinked (guaranteedBps : BasisPoints)
  /-- Letters c), d) and e): structured bond, structured deposit-like contract, fund with a concrete target of return. -/
  | structured (guaranteedBps : BasisPoints) (obscureStructure : Bool)
  /-- Letter f). -/
  | contractForDifferences
  | binaryOption
  /-- Letter g): other derivatives. -/
  | otherDerivative (tradedOnVenue obscureStructure verifiedHedge : Bool)
  /-- Letter h): determined by the commission after an analysis and made known. -/
  | namedByCommission
  | other
  deriving DecidableEq, Repr

/-- [BOE-A-2018-4247 art. norma-segunda] «Quedan excluidas las acciones que […] tengan la consideración de instrumentos financieros no complejos.» «cuando el emisor no asuma el
    compromiso de reembolsar, a su vencimiento, un porcentaje igual o superior al 90 % del importe recibido» «Los contratos financieros por diferencias y las opciones
    binarias.» «excepto cuando se trate de instrumentos derivados negociados en mercados regulados, sistemas multilaterales de negociación o en sistemas organizados de
    contratación, y siempre que incorporen estructuras complejas que dificulten a un cliente minorista la comprensión de los riesgos asociados al instrumento» «Quedan excluidos
    aquellos instrumentos financieros derivados ofrecidos por la entidad al cliente con la finalidad de que dé cobertura» «siempre que la entidad financiera que los comercialice
    haya verificado previamente que cumplen, de manera sustancial, con dicha finalidad» -/
def SpecialKind.hard : SpecialKind → Bool
  | .ownFunds share => !share
  | .creditLinked g => decide (g < 9000)
  | .structured g o => decide (g < 9000) && o
  | .contractForDifferences | .binaryOption | .namedByCommission => true
  | .otherDerivative t o v => !t && o && !v
  | .other => false

/-- When a structure counts as obscure. [BOE-A-2018-4247 art. norma-segunda] «cuando el subyacente o alguno de los subyacentes en caso de existir más de uno, no se negocie diariamente en un
    mercado en el que se difunda un precio diario obtenido a partir de operaciones de compraventa cruzadas entre partes independientes, o tratándose de subyacentes que sean
    instituciones de inversión colectiva, cuando no se publique diariamente su valor liquidativo» For the derivatives of letter g) also when the client can close its position
    continuously: «tengan una elevada finalidad especulativa». -/
def obscure (allUnderlyingsPricedDaily : Bool) (isOtherDerivative closableAtAnyTime : Bool) : Bool :=
  !allUnderlyingsPricedDaily || (isOtherDerivative && closableAtAnyTime)

/-- The text of the warning. When the test was passed, the warning ends with the firm's judgement; when it was failed or could not be made, that sentence is taken out.
    [BOE-A-2018-4247 art. norma-segunda] «No obstante ZZZ (nombre de la entidad) ha evaluado sus conocimientos y experiencia y considera que el mismo resulta conveniente para usted.» «En este caso
    se modificará el primer párrafo de la advertencia prevista en el apartado 3 eliminando su última frase» In advice the last sentence is «No obstante, ZZZ (nombre de la
    entidad) ha evaluado positivamente la idoneidad de los mismos para usted.» -/
def closingSentence (o : Outcome) : Bool := o == .appropriate

/-- Warning on bail-in. It is due in advice too, and signed. [BOE-A-2018-4247 art. norma-tercera] «Las entidades que presten servicios de inversión dentro del ámbito de aplicación de esta
    circular, referidos a alguno de los instrumentos financieros previstos en el apartado 1, deberán realizar a los clientes minoristas una advertencia» «La entidad deberá recabar
    la firma por el cliente minorista del texto al que se refiere el apartado anterior.» The exemption by earlier warnings is written for the second rule only. -/
def bailInWarningDue (c : ClientClass) (s : Service) (bailInable : Bool) : Bool :=
  c == .retail && s != .portfolioManagement && bailInable

/-- Whether the warning on costs is within scope for a derivative. [BOE-A-2018-4247 art. norma-cuarta] «excepto que se trate de instrumentos derivados negociados en mercados regulados, sistemas
    multilaterales de negociación o en sistemas organizados de contratación, o excepto cuando sus emisores o comercializadores faciliten a los clientes minoristas posibilidades
    diarias de compra y venta y además pongan a disposición general de sus clientes minoristas información respecto a los precios a los que se realizan las operaciones» -/
def derivativeInCostRule (tradedOnVenue dailyBuyAndSell pricesPublished : Bool) : Bool :=
  !tradedOnVenue && !(dailyBuyAndSell && pricesPublished)

/-- How the words are taken when nobody meets. [BOE-A-2013-6658 art. norma-sexta] «En el caso de prestación de servicios por vía telefónica, la entidad deberá conservar la grabación con la
    expresión verbal del cliente» «La grabación se pondrá a disposición del cliente si así lo solicita.» «deberán establecerse los medios necesarios para asegurar que el cliente pueda
    teclear la expresión correspondiente de las señaladas en la norma cuarta de esta Circular, con carácter previo a cursar la orden y la entidad deberá ser capaz de acreditar que
    así se ha realizado» A box to tick or a text filled in beforehand is not typing. -/
inductive Capture where
  | writtenByHand
  | spokenAndRecorded
  | typedByClientBeforeOrder
  | tickedBox
  | filledInByFirm
  deriving DecidableEq, Repr

inductive Channel where
  | paper
  | telephone
  | electronic
  deriving DecidableEq, Repr

def captureLawful : Channel → Capture → Bool
  | .paper, .writtenByHand | .telephone, .spokenAndRecorded | .electronic, .typedByClientBeforeOrder => true
  | _, _ => false

/-- Earlier contacts of a retail client with instruments of substantially similar nature and risks. -/
structure History where
  /-- Live positions about which the client already had the warnings. -/
  livePositionsWarned : Nat
  /-- Earlier warnings. -/
  earlierWarnings : Nat
  lastWarning : Option Date

/-- Whether the warning on a particularly complex instrument is still due. Portfolio management is outside; advice has the warning in its description.
    [BOE-A-2018-4247 art. norma-segunda] «No resultará necesario realizar las advertencias, ni recabar las expresiones manuscritas a las que se refiere la presente norma cuando el
    cliente minorista mantenga al menos dos posiciones vivas en instrumentos cuya naturaleza y riesgos sean sustancialmente similares, sobre los que ya haya
    recibido dichas advertencias. Tampoco resultará necesario realizarlas cuando con anterioridad se hayan realizado al menos en dos ocasiones referidas a
    instrumentos de naturaleza y riesgos sustancialmente similares, salvo en el caso de que la última advertencia realizada tenga una antigüedad superior a los
    tres años o salvo que la entidad deba advertir de que considera que el servicio o producto no es adecuado para el cliente o que la ausencia de información le
    impide determinar si el servicio de inversión o el producto es adecuado.» The two exceptions are read with the second way only, where they stand. -/
def hardWarningDue (h : History) (o : Outcome) (today : Date) : Bool :=
  !(decide (2 ≤ h.livePositionsWarned) ||
    (decide (2 ≤ h.earlierWarnings) && o == .appropriate &&
      (match h.lastWarning with | none => false | some d => decide (today ≤ d.addYears 3))))

/-- The second paragraph on leverage. [BOE-A-2018-4247 art. norma-segunda] «Este es un producto con apalancamiento. Debe ser consciente de que las pérdidas pueden ser
    superiores al importe desembolsado inicialmente para su adquisición.» -/
def leverageWarningDue (hard mayLoseMoreThanCost : Bool) : Bool := hard && mayLoseMoreThanCost

/-- Warning on the distance between price and value, for the instruments of the fourth rule. Amounts in cents; the remaining life in hundredths of a year, as the
    rule counts with two decimals, `none` for a perpetual. [BOE-A-2018-4247 art. norma-cuarta] «supere el 5 % de este último, o sin superarlo, supere el 0,6% multiplicado por el
    número de años de vida restantes del instrumento en el caso de que el mismo tenga vencimiento, deberán realizarle una advertencia» For derivatives the difference
    is measured against the notional amount: enter it as `base`; for the others the present value. The amount paid or received contains the explicit commissions:
    [BOE-A-2018-4247 art. norma-cuarta] «incluyendo en su caso las comisiones explícitas que resulten de aplicación». The client signs the warning. -/
def costWarningDue (amountWithCommissions presentValue base : NatCents) (life : Option Nat) : Bool :=
  let gap := (amountWithCommissions - presentValue) + (presentValue - amountWithCommissions)
  decide (base * 5 < gap * 100) || (match life with | none => false | some y => decide (base * 6 * y < gap * 100000))

/-- Whether an instrument may be sold at all to a retail client outside portfolio management. [RD:2023:813 art. 128] «Cuando se estén prestando servicios de inversión
    distintos de la gestión discrecional e individualizada de carteras, se prohíbe la venta a minoristas de instrumentos financieros complejos cuyas condiciones de
    emisión señalen que se dirigen solo a clientes profesionales o contrapartes elegibles, incluso aunque dichos instrumentos financieros se negocien en un centro de
    negociación.» Neither a warning nor the client's own initiative is an exception. `none` for banks and fund managers, whom articles 22.3 and 23 of the decree do not
    bind to article 128. -/
def saleToRetailBarred (k : ProviderKind) (s : Service) (complex termsForProfessionalsOnly : Bool) : Option Bool :=
  if k.decreeBinds 128 then some (s != .portfolioManagement && complex && termsForProfessionalsOnly) else none

/-! ## Own-funds instruments and bail-inable debt for retail clients -/

/-- [L:2023:6 art. 209] letters a) to d) of paragraph 1. -/
inductive LossAbsorbing where
  /-- [L:2023:6 art. 209] «Instrumentos de capital adicional de nivel 1» -/
  | additionalTier1
  /-- [L:2023:6 art. 209] «instrumentos de capital de nivel 2» -/
  | tier2
  /-- Eligible liabilities that would qualify but for subordination and the exceptions named. -/
  | subordinatedEligible
  /-- Other bonds and money-market paper subject to internal recapitalisation. -/
  | otherBailInable
  deriving DecidableEq, Repr

structure Issue where
  kind : LossAbsorbing
  /-- Smallest nominal value of one unit. -/
  unitNominal : NatCents
  total : NatCents
  professionalTranche : NatCents
  professionalInvestors : Nat
  issued : Date
  deriving DecidableEq, Repr

structure RetailPurchase where
  /-- Cash deposits and instruments at the moment of the purchase, without those pledged for the client's obligations. -/
  portfolio : NatCents
  /-- All instruments of paragraph 1 that the client will hold, with this purchase. -/
  totalInSuchInstruments : NatCents
  /-- Initial amount invested in one or more of them. -/
  initialAmount : NatCents
  /-- The suitability test of article 204 was passed. -/
  suitable : Finding
  deriving DecidableEq, Repr

def lawStart : Date := ⟨2023, 4, 7⟩

/-- Paragraph 2. [L:2023:6 art. 209] «deberá evaluar la idoneidad de dichos instrumentos para el cliente conforme a lo establecido en el artículo 204 de esta ley. En caso de que
    la cartera de instrumentos financieros del cliente, en el momento en que vaya a realizar la compra, no exceda de 500 000 euros» «no supere el 10 por ciento de su
    cartera de instrumentos financieros» «el importe inicial invertido en uno o varios de los instrumentos recogidos en el apartado 1 de este artículo ascienda al menos
    a 10 000 euros» The suitability test is due although no advice is given. -/
def RetailPurchase.meetsRequirement (p : RetailPurchase) : Bool :=
  p.suitable.isEstablished &&
    (decide (euros 500000 < p.portfolio) ||
      (decide (p.totalInSuchInstruments * 10 ≤ p.portfolio) && decide (euros 10000 ≤ p.initialAmount)))

/-- Paragraph 4. [L:2023:6 art. 209] «Cuando se trate de instrumentos mencionados en las letras a), b) y c) del apartado 1, además de cumplirse con el requisito previsto en el
    apartado 2, la emisión habrá de contar con un tramo dirigido exclusivamente a clientes o inversores profesionales de al menos el cincuenta por ciento del total de la
    misma, sin que el número total de tales inversores pueda ser inferior a cincuenta» -/
def Issue.trancheOk (i : Issue) : Bool :=
  i.kind == .otherBailInable || (decide (i.total ≤ i.professionalTranche * 2) && decide (50 ≤ i.professionalInvestors))

/-- What kind of offer it is. -/
inductive Offer where
  | sale
  /-- Exchange for other instruments, or economic compensation of investors; the expert report shows the value asked for. -/
  | exchangeOrCompensation (expertReportShowsValue : Bool)
  deriving DecidableEq, Repr

/-- Whether the instrument may be marketed to this retail client. [L:2023:6 art. 209] «podrán también comercializarse entre inversores minoristas sin sujeción al requisito previsto
    en el apartado 2, siempre que el valor nominal unitario mínimo de la emisión de dichos instrumentos sea de 100 000 euros» «Lo dispuesto en los apartados anteriores no resultará de aplicación a la amortización y conversión de instrumentos de
    capital y la recapitalización interna» «Tampoco se aplicará a las ofertas de canje de los instrumentos financieros relacionados en el apartado 1 anterior por otros instrumentos
    financieros, ni a las ofertas cuyo objeto sea compensar económicamente a inversores siempre que se justifique ante la CNMV, con aportación de un informe de experto
    independiente, que el valor de los instrumentos ofrecidos es igual o superior al de los que son objeto de canje o que su valor es superior al perjuicio objeto de compensación.»
    The report is asked for exchanges too, since the sentence compares with the value of what is exchanged.
    [L:2023:6 art. dt-7] «no se aplicará a los instrumentos financieros de deuda que se recogen en el apartado primero de dicho artículo, que hayan sido emitidos con anterioridad a la
    fecha de entrada en vigor de la presente ley» With a unit of 100 000 euros paragraph 2 falls away; paragraph 4 asks for the tranche on top of the
    requirement of paragraph 2, so that whether it survives alone is doubtful: here it is not asked. The transitional rule speaks of debt: an instrument of additional
    tier 1 or tier 2 that is not debt is not helped by it. -/
def mayMarketToRetail (i : Issue) (isDebt : Bool) (o : Offer) (p : RetailPurchase) : Bool :=
  (isDebt && decide (i.issued < lawStart)) || o == .exchangeOrCompensation true || decide (euros 100000 ≤ i.unitNominal) || (i.trancheOk && p.meetsRequirement)

/-! ## Reliance on another firm, packages -/

inductive Liable where
  | firmThatSentInstructions
  | firmThatReceivedInstructions
  deriving DecidableEq, Repr

inductive Aspect where
  /-- Information about the client is complete and exact. -/
  | clientInformation
  /-- The recommendation fits the client. -/
  | recommendation
  /-- The service or operation is carried out. -/
  | performance
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 212] «la empresa que remita las instrucciones será responsable de que la información sobre el cliente sea completa y exacta» «la que remita las instrucciones será
    responsable de la adecuación para el cliente de las recomendaciones o asesoramiento proporcionado» «En cualquier caso, la empresa que reciba las instrucciones u órdenes será
    la responsable de la realización del servicio o la operación» -/
def liableFor : Aspect → Liable
  | .clientInformation | .recommendation => .firmThatSentInstructions
  | .performance => .firmThatReceivedInstructions

/-- What is told when an investment service is part of a package. -/
structure Package where
  toldWhetherSeparable : Bool
  costsOfEachComponent : Bool
  /-- The risks together probably differ from those of the parts. -/
  risksDiffer : Bool
  interactionExplained : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 211] «la empresa de servicios de inversión comunicará al cliente si se pueden comprar por separado los distintos componentes y facilitará aparte los justificantes de los
    costes y cargas de cada componente. Si es probable que los riesgos asociados a dicho acuerdo o paquete ofrecido a un cliente minorista sean diferentes de los riesgos asociados a
    los componentes considerados por separado, la empresa de servicios de inversión facilitará una descripción adecuada de los diferentes componentes del acuerdo o paquete y del modo
    en que la interacción entre ellos modifica los riesgos.» -/
def Package.lawful (p : Package) (c : ClientClass) : Bool :=
  c == .eligibleCounterparty ||
    (p.toldWhetherSeparable && p.costsOfEachComponent && (!(p.risksDiffer && c == .retail) || p.interactionExplained))

/-- Articles from which an investment service is free when a consumer's credit on a home needs it as a condition and it concerns mortgage bonds issued to fund that credit
    on the same terms; with the paragraph, when only one is named. [L:2023:6 art. 211] «dicho servicio no estará sujeto a las obligaciones establecidas en los artículos 203, 204,
    205.5, 207, 208, 209, 210, 211.3 y 217» -/
def mortgageLinkedDisapplied : List (Nat × Option Nat) :=
  [(203, none), (204, none), (205, some 5), (207, none), (208, none), (209, none), (210, none), (211, some 3), (217, none)]

/-! ## Theorems -/

/-- FINDING: paragraph 3 of article 211 frees the service from 211.3, that is from the exemption itself, while the duties on packages stand in paragraph 2, which is not named;
    and it frees it from paragraph 5 of article 205 (the warning for lack of information) but not from asking for that information in paragraph 1. -/
theorem finding_exemption_from_itself : mortgageLinkedDisapplied.contains (211, some 3) = true ∧ mortgageLinkedDisapplied.contains (211, some 2) = false ∧
    mortgageLinkedDisapplied.contains (205, some 5) = true ∧ mortgageLinkedDisapplied.contains (205, some 1) = false := by decide

/-- FINDING: the ban on selling to retail clients what is issued for professionals only stands in article 128.2 of the decree, which is not in the list of article 22.3 for banks;
    by the text a securities company is bound and a bank is not. -/
theorem finding_retail_ban_without_banks : saleToRetailBarred .securitiesCompany .execution true true = some true ∧
    saleToRetailBarred .creditInstitution .execution true true = none := by decide

/-- An order at the client's own initiative for a bond of article 209 still needs the suitability test. -/
theorem article209_beats_execution_only (s : Service) (e : ExecutionOnly) : testForSale .retail s e true = .suitability := by
  simp [testForSale]

/-- Execution only is lost as soon as one condition fails: here the initiative of the firm, a new credit and a complex instrument. -/
theorem execution_only_fragile (e : ExecutionOnly)
    (h : e.clientInitiative = false ∨ (e.creditGranted = true ∧ e.creditWithinExistingLimits = false) ∨ e.nonComplex = false ∨ e.warned = false) :
    e.exempt = false := by
  unfold ExecutionOnly.exempt
  rcases h with h | ⟨h1, h2⟩ | h | h
  · simp [h]
  · simp [h1, h2]
  · simp [h]
  · simp [h]

/-- The exemption never reaches advice or portfolio management. -/
theorem advice_always_tested (c : ClientClass) (e : ExecutionOnly) :
    testFor c .advice e = .suitability ∧ testFor c .portfolioManagement e = .suitability := by
  simp [testFor]

/-- Without the objectives nothing may be recommended, not even to a professional. -/
theorem no_objectives_no_advice (k : Known) (c : ClientClass) (s : Finding) (h : k.objectives = false) : mayRecommend k c s = false := by
  simp [mayRecommend, Known.enough, h]

/-- A statement after the operation needs both conditions: consent and the offer to wait. -/
theorem late_statement_needs_both (t : Statement) (hb : t.beforeOperation = false) (h : t.lawful true = true) :
    t.clientConsentedToLaterDelivery = true ∧ t.clientOfferedDelay = true ∧ t.distancePreventsDelivery = true := by
  simp [Statement.lawful, hb] at h
  exact ⟨h.2.1.2, h.2.2, h.2.1.1.1⟩

/-- There is never more than one handwritten sentence, whatever warnings meet. -/
theorem one_handwriting (o : Outcome) (complex hard : Bool) : (duties o complex hard).handwriting.length ≤ 1 := by
  cases o <;> cases complex <;> cases hard <;> decide

/-- A complex instrument without a positive test always needs handwritten words. -/
theorem complex_needs_handwriting (o : Outcome) (hard : Bool) (h : o ≠ .appropriate) : (duties o true hard).handwriting ≠ [] := by
  cases o <;> cases hard <;> simp_all [duties]

/-- Below 100 000 euros of portfolio no instrument of article 209 can pass the requirement: 10 000 euros at least and a tenth at most exclude each other (the total
    contains the initial amount). -/
theorem small_portfolio_barred (p : RetailPurchase) (hp : p.portfolio < euros 100000) (ht : p.initialAmount ≤ p.totalInSuchInstruments) :
    p.meetsRequirement = false := by
  cases h : p.meetsRequirement
  · rfl
  · exfalso
    simp only [RetailPurchase.meetsRequirement, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    unfold euros NatCents at *
    omega

/-- Just above 500 000 euros the limit of one tenth disappears: one more cent lets the whole portfolio in, as far as the instrument is found suitable. -/
theorem cliff_at_500000 :
    (RetailPurchase.mk (euros 500000) (euros 50001) (euros 50001) .established).meetsRequirement = false ∧
    (RetailPurchase.mk (euros 500000 + 1) (euros 500000) (euros 500000) .established).meetsRequirement = true := by decide

/-- An exemption by two earlier warnings dies with a negative answer: then the warning is due again. -/
theorem warning_again_when_inappropriate (h : History) (d : Date) (hl : h.livePositionsWarned < 2) : hardWarningDue h .notAppropriate d = true := by
  have : ¬ (2 ≤ h.livePositionsWarned) := by omega
  simp [hardWarningDue, this]

/-! ## Worked cases -/

/-- A leveraged note bought on the firm's telephone call: not execution only, so a test is due. -/
example : testFor .retail .execution ⟨true, false, false, true, false, true, true⟩ = .appropriateness := by decide

/-- Price 103, value 100, five years left: 3 % is not more than 0.6 % × 5 = 3 %; with four years left it is. Six against a hundred always warns. -/
example : costWarningDue (euros 103) (euros 100) (euros 100) (some 500) = false ∧ costWarningDue (euros 103) (euros 100) (euros 100) (some 400) = true ∧
    costWarningDue (euros 106) (euros 100) (euros 100) none = true ∧ costWarningDue (euros 105) (euros 100) (euros 100) none = false := by decide

/-- A structured bond that repays 90 % is not on the list; at 89 % it is, if its underlying has no daily price. -/
example : (SpecialKind.structured 9000 true).hard = false ∧ (SpecialKind.structured 8900 (obscure false false false)).hard = true := by decide

/-- Two warnings, the last on 10 January 2024: no new one on 10 January 2027, a new one on the day after. -/
example : hardWarningDue ⟨0, 2, some ⟨2024, 1, 10⟩⟩ .appropriate ⟨2027, 1, 10⟩ = false ∧
    hardWarningDue ⟨0, 2, some ⟨2024, 1, 10⟩⟩ .appropriate ⟨2027, 1, 11⟩ = true := by decide

/-- A tier 2 issue of 2025 with a professional tranche of 49 investors may not go to retail clients, however suitable. -/
example : mayMarketToRetail ⟨.tier2, euros 1000, euros 100000000, euros 60000000, 49, ⟨2025, 3, 1⟩⟩ true .sale
    ⟨euros 600000, euros 20000, euros 20000, .established⟩ = false := by decide

end SpanishLaw.Business.SuitabilityAppropriateness
