import SpanishLaw.Business.ClientClassification
import SpanishLaw.Core.Days

/-!
# Inducements, independence, research, competence and pay of the staff

What an investment firm may pay to or take from third parties, what it must tell and hand over to the client, and how its staff may be paid.

COVERS L:2023:6 169-170
COVERS L:2023:6 213-217
COVERS RD:2023:813 88, 101, 105, 107-109, 120-122
LEFT OUT L:2023:6 169, 170: general duties, worked out in the decree; transparency of pay between women and men (RD 902/2020)
LEFT OUT RD:2023:813 101: groups and consolidated base
LEFT OUT RD:2023:813 122: agreement on joint payments for execution and analysis is here only by its limit of capitalisation and its two conditions
LEFT OUT RD:2023:813 105: principles without a threshold (documentation, strategy, long-term view)
Articles 213 to 217 of the law bind investment firms, national advice firms, banks and fund managers. Articles 101 to 122 of the decree are not in its lists for
banks and fund managers (articles 22.3 and 23): there the functions answer `none`, and what is left is the law and the European regulation.
-/

namespace SpanishLaw.Business.Inducements

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (Service ProviderKind)

/-! ## The general rule -/

/-- One payment or benefit between the firm and a third party in connection with a service. -/
structure Payment where
  /-- Paid or received by the client or by someone who acts in its name: then it is a fee and not an inducement. -/
  byOrToClient : Bool
  /-- Custody, settlement, exchange, regulatory or legal costs that make the service possible and by nature cannot conflict with the duty to the client. -/
  necessaryCost : Bool
  /-- Designed to raise the quality of the service. -/
  qualityEnhancing : Bool
  /-- It does not harm honesty, impartiality and the best interest of the client. -/
  noHarm : Bool
  /-- Existence, nature and amount, or the method when the amount cannot be known, told clearly before the service. -/
  disclosedBefore : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 216] «En ningún caso se considerará que las empresas de servicios de inversión o las empresas de asesoramiento financiero nacionales cumplen con las
    obligaciones establecidas en los artículos 197 y 198 si abonan o cobran honorarios o comisiones, o proporcionan o reciben cualquier beneficio no monetario en
    relación con la prestación de un servicio de inversión o un servicio auxiliar, a un tercero o de un tercero que no sea el cliente o la persona que actúe en nombre
    del cliente, a menos que el pago o el beneficio: a) Haya sido concebido para mejorar la calidad del servicio pertinente prestado al cliente; y b) no perjudique el
    cumplimiento de la obligación de la empresa de servicios de inversión de actuar con honestidad, imparcialidad y profesionalidad, en el mejor interés de su
    clientela.» «deberán revelarse claramente al cliente, de forma completa, exacta y comprensible, antes de la prestación del servicio de inversión o servicio auxiliar
    correspondiente» «no estará sujeto a los requisitos previstos en el apartado 1». By the letter the necessary cost is free of paragraph 1 only, and the disclosure of
    paragraph 2 is about «los pagos o beneficios a que se refiere el apartado anterior». Consent of the client is not among the conditions and does not replace them. -/
def Payment.lawful (p : Payment) : Bool :=
  p.byOrToClient || p.necessaryCost || (p.qualityEnhancing && p.noHarm && p.disclosedBefore)

/-! ## Raising the quality of the service -/

/-- What the shelf of the distributor holds. A product is of a third party when nobody of the group, nor an entity in which the distributor or its group has a
    significant holding, manages it or advises on it. -/
structure Shelf where
  /-- For each category of funds, the number of alternatives of third parties. -/
  thirdPartyPerCategory : List Nat
  thirdPartyProducts : Nat
  allProducts : Nat
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 120] «se considera que se está incluyendo un número apropiado de instrumentos de terceras partes proveedoras cuando al menos se ofrezcan dos
    alternativas de terceros en cada categoría de fondos que se comercialicen y que al menos el veinticinco por cien del total de productos ofrecidos sean de terceros» -/
def Shelf.appropriate (s : Shelf) : Bool :=
  s.thirdPartyPerCategory.all (fun n => decide (2 ≤ n)) && decide (s.allProducts ≤ s.thirdPartyProducts * 4)

/-- [RD:2023:813 art. 120] «Un producto tendrá la consideración de producto de tercero si no están gestionados ni se presta el servicio de asesoramiento respecto al mismo por
    parte de entidades del mismo grupo ni entidades en las que el comercializador o entidades de su grupo tengan una participación significativa.» -/
def thirdPartyProduct (managedOrAdvisedInGroup managedOrAdvisedBySignificantHolding : Bool) : Bool :=
  !managedOrAdvisedInGroup && !managedOrAdvisedBySignificantHolding

/-- The additional service that justifies the inducement. [RD:2023:813 art. 120] 1.º, 2.º and 3.º of letter a). -/
inductive AdditionalService where
  /-- Non-independent advice on a wide range, with access to it. -/
  | adviceOnWideRange (shelf : Shelf)
  /-- Non-independent advice with an offer to assess suitability anew at least yearly, or another continuing service of probable value. -/
  | adviceWithYearlyReview
  /-- Access to a wide range at a competitive price, with tools of added value or periodic reports on performance and costs. -/
  | accessWithTools (shelf : Shelf) (competitivePrice toolsOrReports : Bool)
  /-- Placing or underwriting that gives the client access to the primary market. -/
  | primaryMarketAccess
  | none
  deriving DecidableEq, Repr

def AdditionalService.justifies : AdditionalService → Bool
  | .adviceOnWideRange s => s.appropriate
  | .adviceWithYearlyReview | .primaryMarketAccess => true
  | .accessWithTools s price tools => s.appropriate && price && tools
  | .none => false

/-- An inducement measured by the decree. -/
structure Inducement where
  service : AdditionalService
  /-- The additional service is proportionate to the level of the inducement. -/
  proportionate : Bool
  /-- The firm, its shareholders or staff gain directly without a tangible benefit for the client. -/
  onlyFirmGains : Bool
  /-- The inducement is paid continuously. -/
  continuing : Bool
  continuingBenefitForClient : Bool
  /-- The service is biased or distorted by it. -/
  distorts : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 120] «Está justificado por la prestación de alguno de los siguientes servicios adicionales o de nivel superior al cliente en cuestión, proporcional al nivel de
    los incentivos recibidos» «No beneficia directamente a la empresa receptora, sus accionistas o personal empleado sin un beneficio tangible para el cliente en cuestión» «está
    justificado por la provisión de un beneficio continuo al cliente en cuestión en relación con un incentivo continuo» «no se considerarán aceptables si la prestación de
    servicios correspondientes al cliente está sesgada o distorsionada como resultado» Access to the primary market stands by itself: «está diseñado para elevar la calidad del
    servicio pertinente al cliente si permite que este tenga un acceso al mercado primario». For a provider outside the decree the question stays open (`none`): the law
    only asks that the payment be made to raise the quality. -/
def Inducement.raisesQuality (i : Inducement) (k : ProviderKind) : Option Bool :=
  if k.decreeBinds 120 then
    some (!i.distorts &&
      (i.service == .primaryMarketAccess ||
        (i.service.justifies && i.proportionate && !i.onlyFirmGains && (!i.continuing || i.continuingBenefitForClient))))
  else none

/-- Own products count as inducement. [RD:2023:813 art. 120] «se considerará que hay percepción de incentivos siempre que se comercialicen instrumentos financieros diseñados o
    gestionados por entidades del mismo grupo sin, expresamente, percibir remuneración o percibiendo una remuneración de valor inferior al valor razonable» -/
def deemedInducement (sameGroup : Bool) (fee fairFee : NatCents) : Bool := sameGroup && decide (fee < fairFee)

/-- When the client is told about an inducement. -/
inductive Notice where
  /-- Existence, nature, amount or method, before the service. -/
  | before
  /-- Exact amount afterwards, when only a method could be told. -/
  | exactAmountAfter
  /-- Each year, client by client, while a continuing inducement runs. -/
  | yearlyIndividually
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 120] «Previamente a la prestación del servicio de inversión o auxiliar en cuestión, la empresa de servicios de inversión revelará al cliente la información
    relativa al pago o el beneficio de que se trate» «la empresa también facilitará ex post a sus clientes la información relativa al importe exacto del pago o el beneficio
    percibido o abonado» «al menos una vez al año, y mientras la empresa de servicios de inversión reciba incentivos continuos en relación con los servicios de inversión
    prestados a los clientes pertinentes, informará a sus clientes individualmente del importe efectivo de los pagos o los beneficios percibidos o abonados» The notice before is in the law too and
    binds every provider; the other two only those under the decree. -/
def noticesOwed (k : ProviderKind) (amountKnownBefore continuing : Bool) : List Notice :=
  [.before] ++ (if k.decreeBinds 120 && !amountKnownBefore then [.exactAmountAfter] else []) ++
    (if k.decreeBinds 120 && continuing then [.yearlyIndividually] else [])

/-- What proves the quality. [RD:2023:813 art. 120] «Mediante la llevanza de una lista interna de todos los honorarios, comisiones y beneficios no monetarios percibidos por la empresa de
    servicios de inversión de terceros» «mediante el registro del modo en que los honorarios, comisiones y beneficios no monetarios pagados o percibidos por la empresa de servicios
    de inversión, o que se propone utilizar, elevan la calidad de los servicios» -/
def proofComplete (k : ProviderKind) (internalList registerOfQuality : Bool) : Option Bool :=
  if k.decreeBinds 120 then some (internalList && registerOfQuality) else none

/-! ## Independent advice and portfolio management -/

/-- Services in which third-party money may not be kept. -/
def moneyBarred (s : Service) (independent : Bool) : Bool :=
  s == .portfolioManagement || (s == .advice && independent)

/-- What an adviser needs to call its advice independent. -/
structure IndependentAdviser where
  /-- Sufficiently diversified in kinds and in issuers or providers. -/
  diversifiedRange : Bool
  /-- Limited to instruments of the firm, of entities closely linked, or of others tied so that independence suffers. -/
  limitedToLinkedProducts : Bool
  keepsThirdPartyMoney : Bool
  /-- `true` also when there are none. -/
  minorBenefitsTold : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 214] «solo podrán informar a la clientela de que prestan el servicio de asesoramiento en materia de inversión de forma independiente si cumplen los siguientes
    requisitos: a) Evaluar una gama de instrumentos financieros disponibles en el mercado que sea suficientemente diversificada» «no aceptar y retener honorarios, comisiones u
    otros beneficios monetarios o no monetarios abonados o proporcionados por un tercero» «comunicar a la clientela con claridad los beneficios no monetarios menores» -/
def IndependentAdviser.mayCallItselfIndependent (a : IndependentAdviser) : Bool :=
  a.diversifiedRange && !a.limitedToLinkedProducts && !a.keepsThirdPartyMoney && a.minorBenefitsTold

/-- Money that a third party paid the portfolio manager or the independent adviser. -/
structure Receipt where
  received : NatCents
  handedToClient : NatCents
  /-- Set off against the fee that the client owes. -/
  nettedAgainstFee : NatCents
  /-- As soon as reasonably possible after receipt. -/
  promptly : Bool
  clientTold : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 215] «la empresa de servicios de inversión no aceptará y retendrá honorarios, comisiones u otros beneficios monetarios o no monetarios abonados o proporcionados
    por un tercero» [RD:2023:813 art. 121] «tan pronto como sea razonablemente posible tras su recepción» «se transferirán en su totalidad a la clientela» «No podrán compensar
    cualesquiera pagos de terceros con los honorarios adeudados por el cliente a la empresa.» «informarán a los clientes de los honorarios, comisiones o beneficios monetarios que
    se le hayan transferido» So a lower fee in exchange for the commissions is no way out. For banks and fund managers only the ban of the law on keeping the money holds:
    what is neither handed over nor set off is kept, and whether a set-off is keeping is not said there (`none`). -/
def Receipt.lawful (r : Receipt) (k : ProviderKind) : Option Bool :=
  if k.decreeBinds 121 then some (decide (r.received ≤ r.handedToClient) && r.nettedAgainstFee == 0 && r.promptly && r.clientTold)
  else if r.received ≤ r.handedToClient then some true
  else if r.handedToClient + r.nettedAgainstFee < r.received then some false
  else none

/-- Non-monetary benefits that a third party offers to the manager or independent adviser. -/
inductive Benefit where
  /-- Information or documents on an instrument or a service. -/
  | information
  /-- Material paid by an issuer. -/
  | issuerPaidMaterial (relationDisclosed availableToAllOrPublic : Bool)
  /-- Conference, seminar or training on benefits and features of an instrument or service. -/
  | training
  /-- Hospitality of a reasonable de minimis value. -/
  | smallHospitality
  /-- Other small benefit that raises quality and whose scale makes harm unlikely. -/
  | otherMinor (raisesQuality unlikelyToHarm : Bool)
  /-- Travel, equipment, tickets, office, staff and the like. -/
  | large
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 121] «no aceptarán beneficios no monetarios que no puedan considerarse como beneficios no monetarios menores aceptables» «únicamente si consisten en: a)
    Información o documentación relativa a un instrumento financiero o un servicio de inversión» «siempre que la relación se revele claramente en dichos materiales, y que estos se
    pongan a disposición al mismo tiempo de todas las empresas de servicios de inversión que deseen recibirlos, o del público en general» «la participación en conferencias,
    seminarios u otras actividades de formación» «gastos de representación de un valor de minimis razonable» No amount in euros is fixed. -/
def Benefit.inList : Benefit → Bool
  | .information | .training | .smallHospitality => true
  | .issuerPaidMaterial d a => d && a
  | .otherMinor q u => q && u
  | .large => false

/-- Whether the manager or independent adviser may take the benefit. Being in the list is not enough: [RD:2023:813 art. 121] «serán razonables y proporcionados, y de tal escala que
    sea poco probable que influyan en la conducta de la empresa de servicios de inversión» «La revelación de los beneficios no monetarios menores se efectuará previamente a la
    prestación de los servicios de inversión o auxiliares», generically if the firm likes. For a provider outside the decree the list does not decide. -/
def Benefit.acceptable (b : Benefit) (k : ProviderKind) (reasonableAndProportionate toldBefore : Bool) : Option Bool :=
  if k.decreeBinds 121 then some (b.inList && reasonableAndProportionate && toldBefore) else none

/-! ## Research -/

/-- How a third party's research is paid. -/
inductive ResearchPayment where
  | ownResources
  | account
  /-- One payment for execution and research together. -/
  | joint
  /-- Free, or paid by orders without any arrangement. -/
  | otherwise
  deriving DecidableEq, Repr

/-- The account for payments of research. -/
structure ResearchAccount where
  fundedByClientCharge : Bool
  budgetSetAndReviewed : Bool
  /-- The charge depends on the volume or value of operations. -/
  linkedToVolume : Bool
  qualityAssessed : Bool
  writtenPolicyGivenToClients : Bool
  budget : NatCents
  charged : NatCents
  /-- What was used for the firm's own internal research. -/
  spentOnInternalResearch : NatCents
  toldBudgetAndChargeBefore : Bool
  toldTotalYearly : Bool
  chargeAgreedInContract : Bool
  surplusReturnedOrOffset : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 122] «La cuenta de pagos de análisis se dota de fondos generados por un cargo del servicio de análisis específico aplicado al cliente» «no se vinculará al volumen ni al
    valor de las operaciones ejecutadas en nombre de la clientela» «El importe total de los cargos de análisis recibidos no podrá exceder del presupuesto de análisis.» «se abstendrán de
    utilizar el presupuesto de análisis y la cuenta de pagos de análisis para financiar análisis internos» «Antes de la prestación de un servicio de inversión a la clientela, la información
    sobre el importe para análisis presupuestado, y el importe del cargo por análisis estimado para cada uno de ellos» «la información anual sobre los costes totales» «Si existiera un
    excedente en la cuenta de pagos de análisis al final de un período, la empresa deberá contar con un proceso para el reembolso de tales fondos al cliente, o para su compensación con el
    presupuesto y el cargo de análisis calculados para el período siguiente.» -/
def ResearchAccount.lawful (a : ResearchAccount) : Bool :=
  a.fundedByClientCharge && a.budgetSetAndReviewed && !a.linkedToVolume && a.qualityAssessed && a.writtenPolicyGivenToClients &&
    decide (a.charged ≤ a.budget) && a.spentOnInternalResearch == 0 && a.toldBudgetAndChargeBefore && a.toldTotalYearly && a.chargeAgreedInContract &&
    a.surplusReturnedOrOffset

/-- Joint payment. [RD:2023:813 art. 122] «se ha celebrado un acuerdo entre la empresa de servicios de inversión y el proveedor de servicios de análisis en el que se indique qué parte de los
    gastos combinados o de los pagos conjuntos por servicios de ejecución y análisis es atribuible al análisis» «durante el período de treinta y seis meses naturales anteriores a la
    realización del análisis no haya sido superiora 1 000 000 000 de euros» («superiora» is so printed) -/
structure JointPayment where
  agreementBeforeWithShare : Bool
  clientsTold : Bool
  /-- Highest relevant capitalisation of the issuers in the 36 months before. -/
  capitalisation : NatCents
  deriving DecidableEq, Repr

def JointPayment.lawful (j : JointPayment) : Bool :=
  j.agreementBeforeWithShare && j.clientsTold && decide (j.capitalisation ≤ euros 1000000000)

/-- Whether third-party research is outside the rules on inducements. [RD:2023:813 art. 122] «no se considerará un incentivo si se recibe a cambio de cualquiera de los siguientes
    elementos» `some false` does not forbid the research: it is then a non-monetary benefit, to be judged by `Payment.lawful` or, for a manager or independent adviser, by
    `Benefit.acceptable`. `none` for a provider outside the decree. -/
def researchIsNoInducement (k : ProviderKind) (p : ResearchPayment) (a : ResearchAccount) (j : JointPayment) : Option Bool :=
  if k.decreeBinds 122 then
    match p with
    | .ownResources => some true
    | .account => some a.lawful
    | .joint => some j.lawful
    | .otherwise => some false
  else none

/-! ## Staff: competence and incentives -/

/-- Sales incentive for the staff. -/
structure StaffScheme where
  /-- It can push the staff to recommend one instrument to a retail client. -/
  pushesOneInstrument : Bool
  /-- The firm can offer another that fits the client's needs better. -/
  betterInstrumentAvailable : Bool
  /-- It conflicts with the duty to act in the best interest of clients in another way. -/
  otherConflict : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 213] «no establecerán ningún sistema de remuneración, de objetivos de ventas o de otra índole que pueda constituir un incentivo para que el personal recomiende un
    instrumento financiero determinado a un cliente minorista si la empresa de servicios de inversión puede ofrecer un instrumento financiero diferente que se ajuste mejor a las
    necesidades del cliente» «se asegurarán de no remunerar o evaluar el rendimiento de su personal de un modo que entre en conflicto con su obligación de actuar en el mejor interés de su
    clientela» That the scheme is told to clients does not make it lawful. -/
def StaffScheme.lawful (s : StaffScheme) : Bool := !(s.pushesOneInstrument && s.betterInstrumentAvailable) && !s.otherConflict

/-- Who may advise or inform clients. [L:2023:6 art. 217] «asegurarán y demostrarán a la CNMV, previo requerimiento, que las personas físicas que prestan asesoramiento o proporcionan información sobre
    instrumentos financieros, servicios y actividades de inversión o servicios auxiliares a clientes en su nombre disponen de los conocimientos y las competencias necesarios» -/
def mayFaceClients (adviseOrInform hasKnowledgeAndCompetence : Bool) : Bool := !adviseOrInform || hasKnowledgeAndCompetence

/-! ## Variable pay of the identified staff -/

/-- Whether the chapter on pay (articles 101 to 110) binds. [RD:2023:813 art. 101] «No será de aplicación el presente capítulo cuando» the firm «determine que cumple todas las condiciones
    establecidas en dicho apartado para considerarse empresa de servicios de inversión pequeña y no interconectada» The conditions are in a European regulation and enter here as an
    answer. `none` for a national advice firm, which is not an investment firm but has the rules of an advice firm. Within the chapter only the staff of
    [RD:2023:813 art. 105] «cuyas actividades profesionales incidan de manera importante en el perfil de riesgo» is reached. -/
def payChapterApplies (k : ProviderKind) (smallAndNotInterconnected : Bool) : Option Bool :=
  match k with
  | .creditInstitution | .fundManager => some false
  | .nationalAdviceFirm => none
  | _ => some !smallAndNotInterconnected

/-- First day without the chapter for a firm that has become small. [RD:2023:813 art. 101] «dejará de aplicarse tras un período de seis meses a partir del momento en el que cumpla dichas
    condiciones» «de manera ininterrumpida durante dicho período y lo hubiera notificado en consecuencia a la CNMV» -/
def payChapterEnds (conditionsMet : Date) (withoutInterruption notified : Bool) : Option Date :=
  if withoutInterruption && notified then some (conditionsMet.addMonths 6) else none

/-- Last day for a firm that has ceased to be small. [RD:2023:813 art. 101] «cumplir lo dispuesto en el presente capítulo en un plazo de doce meses a partir de la fecha en que haya tenido lugar la
    evaluación» -/
def payChapterCompliedBy (assessed : Date) : Date := assessed.addMonths 12

structure VariablePay where
  variablePay : NatCents
  total : NatCents
  inInstruments : NatCents
  deferred : NatCents
  deferralYears : Nat
  /-- The firm holds the amount for especially high. -/
  especiallyHigh : Bool
  deriving DecidableEq, Repr

/-- The firm, for the exemptions. -/
structure PayingFirm where
  /-- Mean of assets on and off the balance sheet over the four years before. -/
  meanAssets : NatCents
  /-- The conditions of paragraph 5 are met, with the approval of the securities commission. -/
  raisedThresholdApproved : Bool
  /-- The firm issues none of the instruments and the commission approved another solution. -/
  alternativeToInstrumentsApproved : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 108] «Las letras j) y l) del apartado 1 y el párrafo cuarto del apartado 3 no serán de aplicación a:» «tengan un valor medio igual o inferior a 100 millones de euros durante el período de cuatro años inmediatamente anterior al ejercicio dado» «las personas cuya
    remuneración variable anual no exceda de 50 000 de euros y no represente más de la cuarta parte de su remuneración anual total» «Como excepción a lo dispuesto en el apartado 4, letra a),
    el umbral será de 300 millones de euros» -/
def exemptFromInstrumentsAndDeferral (f : PayingFirm) (p : VariablePay) : Bool :=
  decide (f.meanAssets ≤ euros 100000000) || (f.raisedThresholdApproved && decide (f.meanAssets ≤ euros 300000000)) ||
    (decide (p.variablePay ≤ euros 50000) && decide (p.variablePay * 4 ≤ p.total))

/-- [RD:2023:813 art. 108] «que al menos el 50 % de la remuneración variable consista en cualquiera de los instrumentos siguientes» «que al menos el 40 % de la remuneración variable se difiera
    durante un período de tres a cinco años» «excepto en el caso de remuneración variable de una cuantía especialmente elevada, en el que el porcentaje diferido de la remuneración variable
    será como mínimo del 60 %». «cuando una empresa de servicios de inversión no emita ninguno de los instrumentos mencionados en dicha letra, la CNMV podrá aprobar el uso de soluciones
    alternativas». Only where `payChapterApplies`. -/
def VariablePay.structureLawful (p : VariablePay) (f : PayingFirm) : Bool :=
  exemptFromInstrumentsAndDeferral f p ||
    ((decide (p.variablePay ≤ p.inInstruments * 2) || f.alternativeToInstrumentsApproved) && decide (p.variablePay * (if p.especiallyHigh then 60 else 40) ≤ p.deferred * 100) &&
      decide (3 ≤ p.deferralYears) && decide (p.deferralYears ≤ 5))

/-- Guaranteed variable pay. [RD:2023:813 art. 108] «que no exista remuneración variable garantizada salvo para el personal de nueva contratación únicamente en su primer año de empleo y cuando la
    empresa tenga una base sólida de capital» -/
def guaranteedBonusLawful (newlyHired firstYear soundCapital : Bool) : Bool := newlyHired && firstYear && soundCapital

/-- Other bars. [RD:2023:813 art. 108] «no podrán utilizar estrategias personales de cobertura o seguros relacionados con la remuneración y la responsabilidad con el fin de socavar los
    principios contemplados en el apartado 1» «la remuneración variable se
    contraiga hasta en un 100%» [RD:2023:813 art. 107] «no abonará remuneración variable alguna a los miembros del órgano de dirección» while the firm enjoys extraordinary public
    support. [RD:2023:813 art. 105] «será remunerado en función de la consecución de los objetivos relacionados con sus funciones, con independencia de los resultados de las áreas de
    negocio que controle». -/
inductive PayPractice where
  /-- With the aim of undermining the principles on variable pay. -/
  | personalHedgeToUndermine
  | bonusToDirectorsUnderPublicSupport
  | controlStaffPaidByResultsOfControlledUnit
  | malusAndClawback
  | severanceRewardingFailure
  deriving DecidableEq, Repr

def PayPractice.lawful : PayPractice → Bool
  | .malusAndClawback => true
  | _ => false

/-- Discretionary pension benefits are kept five years. [RD:2023:813 art. 88] «los pagos discrecionales concedidos por una empresa de servicios de inversión en base individual a su personal»
    [RD:2023:813 art. 108] «la empresa conservará en su poder los beneficios discrecionales de pensión por un período de cinco años en forma de instrumentos» «con sujeción a un período de
    retención de cinco años» The exemption of paragraph 4 names «el párrafo cuarto del apartado 3», which is the one on those who leave before the age of retirement; the fifth, on those who
    retire, is not named. `exempt` is `exemptFromInstrumentsAndDeferral`. -/
def pensionBenefitFrom (exempt leftBeforeRetirementAge : Bool) (leftOrRetired : Date) : Date :=
  if exempt && leftBeforeRetirementAge then leftOrRetired else leftOrRetired.addYears 5

/-- [RD:2023:813 art. 109] «Las empresas de servicios de inversión cuyos activos dentro y fuera del balance tengan un valor medio superior a 100 millones de euros durante el periodo de cuatro años
    inmediatamente anterior al ejercicio dado establecerán un comité de remuneraciones.» Its members are directors «que no desempeñen ninguna función ejecutiva». Only where `payChapterApplies`. -/
def remunerationCommitteeRequired (f : PayingFirm) : Bool := decide (euros 100000000 < f.meanAssets)

/-! ## Theorems -/

/-- FINDING: the exemption of small firms and small bonuses frees the pension benefit of who leaves before the age of retirement, but not that of who retires, although the two sentences impose the
    same five years. [RD:2023:813 art. 108] «Las letras j) y l) del apartado 1 y el párrafo cuarto del apartado 3 no serán de aplicación a:» «Cuando un empleado alcance la edad de jubilación
    y se jubile, se le abonarán los beneficios discrecionales de pensión en forma de instrumentos de los contemplados en la letra j)» -/
theorem finding_exempt_leaver_not_retiree : pensionBenefitFrom true true ⟨2026, 6, 30⟩ = ⟨2026, 6, 30⟩ ∧ pensionBenefitFrom true false ⟨2026, 6, 30⟩ = ⟨2031, 6, 30⟩ := by decide

/-- A benefit that nobody told the client about beforehand is never acceptable. -/
theorem untold_benefit (b : Benefit) (k : ProviderKind) (r : Bool) : b.acceptable k r false ≠ some true := by
  unfold Benefit.acceptable; split <;> simp

/-- Disclosure does not heal a payment that does not raise quality, nor one that harms. -/
theorem disclosure_does_not_heal (p : Payment) (h1 : p.byOrToClient = false) (h2 : p.necessaryCost = false)
    (h : p.qualityEnhancing = false ∨ p.noHarm = false) : p.lawful = false := by
  rcases h with h | h <;> simp [Payment.lawful, h1, h2, h]

/-- A lawful receipt of a manager leaves it no cent and no set-off. -/
theorem manager_keeps_nothing (r : Receipt) (k : ProviderKind) (hk : k.decreeBinds 121 = true) (h : r.lawful k = some true) :
    r.received - r.handedToClient = 0 ∧ r.nettedAgainstFee = 0 := by
  simp only [Receipt.lawful, hk, ite_true, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨Nat.sub_eq_zero_of_le h.1.1.1, h.1.1.2⟩

/-- A shelf of house products only never justifies commissions by a wide range. -/
theorem house_shelf_fails (s : Shelf) (h0 : s.thirdPartyProducts = 0) (h : 0 < s.allProducts) :
    (AdditionalService.adviceOnWideRange s).justifies = false := by
  have : ¬ (s.allProducts ≤ 0) := by omega
  simp [AdditionalService.justifies, Shelf.appropriate, h0, this]

/-- One category with a single outside alternative spoils the whole shelf, whatever the overall share. -/
theorem one_thin_category_fails (s : Shelf) (n : Nat) (hn : n ∈ s.thirdPartyPerCategory) (h : n < 2) : s.appropriate = false := by
  simp only [Shelf.appropriate, Bool.and_eq_false_iff]
  left
  rw [List.all_eq_false]
  exact ⟨n, hn, by simp; omega⟩

/-- A continuing commission needs a continuing benefit: advice given once at the sale does not carry trailing commissions. -/
theorem trailing_needs_continuing (i : Inducement) (k : ProviderKind) (hs : i.service ≠ .primaryMarketAccess) (hc : i.continuing = true)
    (hb : i.continuingBenefitForClient = false) : i.raisesQuality k ≠ some true := by
  unfold Inducement.raisesQuality; split <;> simp [hs, hc, hb]

/-- The notice before the service is always owed. -/
theorem notice_before_always (p : ProviderKind) (k c : Bool) : Notice.before ∈ noticesOwed p k c := by simp [noticesOwed]

/-- A research account charged by turnover is unlawful, whatever else is in order. -/
theorem volume_link_fails (a : ResearchAccount) (h : a.linkedToVolume = true) : a.lawful = false := by simp [ResearchAccount.lawful, h]

/-- A firm that has no remuneration committee by size is also free from payment in instruments and deferral. -/
theorem no_committee_no_deferral (f : PayingFirm) (p : VariablePay) (h : remunerationCommitteeRequired f = false) :
    exemptFromInstrumentsAndDeferral f p = true := by
  simp only [remunerationCommitteeRequired, decide_eq_false_iff_not, Nat.not_lt] at h
  simp [exemptFromInstrumentsAndDeferral, h]

/-! ## Worked cases -/

/-- Eight outside products of 30 with two in each category: 26.7 %, enough; seven of 30: 23.3 %, not. -/
example : (Shelf.mk [2, 3, 3] 8 30).appropriate = true ∧ (Shelf.mk [2, 2, 3] 7 30).appropriate = false := by decide

/-- 60 000 euros of bonus on 300 000 in all: above 50 000, so the exemption fails although it is only a fifth. -/
example : exemptFromInstrumentsAndDeferral ⟨euros 200000000, false, false⟩ ⟨euros 60000, euros 300000, 0, 0, 0, false⟩ = false ∧
    exemptFromInstrumentsAndDeferral ⟨euros 200000000, false, false⟩ ⟨euros 50000, euros 200000, 0, 0, 0, false⟩ = true := by decide

/-- A manager who gets 10 000 euros from a fund house and lowers its own fee by the same amount breaks the rule. For a bank the law
    alone does not say so; keeping the money without any set-off is barred there too. -/
example : (Receipt.mk (euros 10000) 0 (euros 10000) true true).lawful .portfolioManager = some false ∧
    (Receipt.mk (euros 10000) 0 (euros 10000) true true).lawful .creditInstitution = none ∧
    (Receipt.mk (euros 10000) 0 0 true true).lawful .creditInstitution = some false := by decide

end SpanishLaw.Business.Inducements
