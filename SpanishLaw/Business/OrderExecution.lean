import SpanishLaw.Business.ClientClassification
import SpanishLaw.Core.Days

/-!
# Orders of clients: best execution, queue, limit orders, venues, algorithms, own dealing of small firms

What the best possible result is, how orders of several clients and of the firm itself are ordered, what the execution policy must say and when the
client must agree, algorithms, market making, direct access, engagement as a shareholder, and the limits of dealing on own account by the smaller firms.
Scope: articles 218 to 224 of the law bind investment firms, national advice firms and banks, but not fund managers, whose list in article 23 of the decree ends before them; article 141 of the decree is not in the list for
banks, articles 97 to 99 and 142 are. Towards an eligible counterparty articles 218 and 219 fall away, articles 220 to 223 do not.

COVERS L:2023:6 178-180, 218-224
COVERS RD:2023:813 73-75, 97-99, 141-142
LEFT OUT L:2023:6 196: only its list of articles that fall away is used, see `ClientClassification`
LEFT OUT L:2023:6 224: its paragraph 2 sends to article 121, on conflicts of proxy advisers, and not to article 198
LEFT OUT RD:2023:813 21: used for one limit of scope, see `ClientClassification`
LEFT OUT L:2023:6 180: general clearing members
LEFT OUT L:2023:6 219: yearly data that the venues themselves publish on the quality of execution
LEFT OUT RD:2023:813 73: further cases of counterpart to clients that the minister may fix
LEFT OUT RD:2023:813 98: contents of the agreement and exceptional circumstances, by a European regulation
LEFT OUT RD:2023:813 142: contents of the policy on dialogue with companies
LEFT OUT RD:2023:813 141: relief for very large limit orders by the securities commission
Articles 64 to 70 (execution, aggregation, allocation) and 28 and 29 (personal transactions of the staff) of Delegated Regulation (EU) 2017/565 are only
named by the Spanish text. What stands in the law on common orders is that no client may be harmed and that equal orders go by time of receipt.
-/

namespace SpanishLaw.Business.OrderExecution

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ClientClass ProviderKind)

/-! ## Who is bound towards whom -/

/-- Whether an article on orders (218 to 223) governs the dealing of a provider with a client. [L:2023:6 art. 196] «sin necesidad de cumplir las obligaciones establecidas en los artículos» «217, 218 y 219.» `none` for a provider or an article outside the text. -/
def orderRuleApplies (k : ProviderKind) (c : ClientClass) (article : Nat) : Option Bool :=
  if !(decide (218 ≤ article) && decide (article ≤ 223)) || k.lawBinds article != some true then none
  else some (!(c == .eligibleCounterparty && (article == 218 || article == 219)))

/-! ## The best result -/

inductive Side where
  | buy
  | sell
  deriving DecidableEq, Repr

/-- What an execution at one venue gives: price of the whole order and every cost that the client bears for it. -/
structure Offer where
  venue : Nat
  price : NatCents
  venueFees : NatCents
  clearingAndSettlement : NatCents
  otherThirdParties : NatCents
  /-- Commission and cost of the firm itself for execution there. -/
  ownCommission : NatCents
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 222] «el mejor resultado posible se determinará en términos de contraprestación total, compuesta por el precio del instrumento financiero y los costes relacionados con la
    ejecución, que incluirán todos los gastos contraídos por el cliente que estén directamente relacionados con la ejecución de la orden, incluidas las comisiones del centro de ejecución, las de
    compensación y liquidación y aquellas otras pagadas a terceros implicados en la ejecución de la orden» [RD:2023:813 art. 141] «las comisiones y los costes de la propia empresa de servicios de
    inversión que se deriven de la ejecución de la orden en cada uno de los centros de ejecución aptos para ello se tendrán en cuenta en dicha evaluación» -/
def Offer.costs (o : Offer) : NatCents := o.venueFees + o.clearingAndSettlement + o.otherThirdParties + o.ownCommission

/-- Whether an offer is at least as good for a retail client as another: a buyer pays price and costs, a seller gets the price less the costs. -/
def Offer.asGood (s : Side) (o p : Offer) : Bool :=
  match s with
  | .buy => decide (o.price + o.costs ≤ p.price + p.costs)
  | .sell => decide (p.price + o.costs ≤ o.price + p.costs)

/-- An order of a client. -/
structure Order where
  client : ClientClass
  side : Side
  /-- Venue ordered by the client. -/
  instructedVenue : Option Nat
  deriving DecidableEq, Repr

/-- Whether the venue chosen satisfies the duty towards a retail client, by total consideration among the venues of the policy that suit the order. `none` for a professional, for whom the factors
    are weighed: [L:2023:6 art. 218] «teniendo en cuenta el precio, los costes, la rapidez y probabilidad en la ejecución y liquidación, el volumen, la naturaleza de la operación y cualquier otro
    elemento relevante para la ejecución de la orden». A specific instruction comes first: [L:2023:6 art. 222] «Cuando el cliente dé instrucciones específicas sobre la ejecución de su orden, la empresa
    ejecutará la orden siguiendo la instrucción específica.» That holds for an eligible counterparty too, because article 222 is not among those that fall away; without an instruction nothing is owed to it here. `none` also for a fund manager. -/
def bestResult (k : ProviderKind) (o : Order) (chosen : Offer) (others : List Offer) : Option Bool :=
  if k.lawBinds 222 != some true then none
  else match o.client, o.instructedVenue with
    | _, some v => some (chosen.venue == v)
    | .eligibleCounterparty, none => some true
    | .retail, none => some (others.all (chosen.asGood o.side))
    | .professional, none => none

/-! ## The policy and the consent -/

/-- What was done before the first order of a client. -/
structure PolicyNotice where
  /-- Clear explanation, in detail, of how orders will be executed. -/
  explained : Bool
  /-- Venues by class of instrument and factors for the choice. -/
  venuesAndFactors : Bool
  /-- The client agreed before the policy was applied to it. -/
  consentBefore : Bool
  /-- The policy allows execution outside a trading venue, and the client was told. -/
  toldOffVenue : Bool
  /-- Express consent beforehand to execution outside a trading venue, general or for each operation. -/
  expressOffVenueConsent : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 220] «La entidad deberá informar a su clientela sobre su política de ejecución de órdenes, siendo necesario que obtenga su consentimiento antes de aplicársela.» «Cuando dicha política permita que
    la entidad ejecute las órdenes al margen de un centro de negociación, la clientela deberá conocer este extremo debiendo prestar su consentimiento previo y expreso antes de proceder a la ejecución de las
    órdenes al margen de un centro de negociación. El consentimiento se podrá obtener de manera general o para cada operación en particular.» [RD:2023:813 art. 141] «Dicha política de ejecución de órdenes deberá
    incluir, para cada clase de instrumento, información sobre los distintos centros en los que la empresa ejecute las órdenes de su clientela, y los factores que influyan en la elección del centro de
    ejecución.» For the policy any consent will do; outside a venue it must be express. This rule stands also for eligible counterparties: article 196 does not free the firm from article 220. What the policy says of venues and factors stands in the decree, which does not bind banks here. -/
def mayExecute (k : ProviderKind) (n : PolicyNotice) (onVenue : Bool) : Option Bool :=
  if k.lawBinds 220 != some true then none
  else some <| n.explained && (n.venuesAndFactors || !k.decreeBinds 141) && n.consentBefore && (onVenue || (n.toldOffVenue && n.expressOffVenueConsent))

/-- Changes of the policy. [L:2023:6 art. 223] «Las entidades notificarán a aquellos de sus clientes con los que tengan una relación profesional estable cualquier cambio importante en sus sistemas o en su política de
    ejecución de órdenes.» -/
def noticeOfChangeDue (materialChange stableRelation : Bool) : Bool := materialChange && stableRelation

/-- The firm watches over its policy and corrects it. [L:2023:6 art. 223] «supervisarán la efectividad de sus sistemas y de su política de ejecución de órdenes con objeto de detectar y, en su caso, corregir cualquier deficiencia. En particular, comprobarán periódicamente si los centros de ejecución
    incluidos en la política de ejecución de órdenes proporcionan los mejores resultados posibles para el cliente» No interval is fixed: what is yearly is the publication of article 221. -/
def policyWatched (checkedPeriodically deficienciesFound corrected : Bool) : Bool := checkedPeriodically && (!deficienciesFound || corrected)

/-- What the client may ask or must be told afterwards. [L:2023:6 art. 219] «deberán comunicar a la clientela, tras la ejecución de la operación, el centro en el que se ha ejecutado la orden» [L:2023:6 art. 220] «La entidad
    deberá estar en condiciones de demostrar a su clientela, a petición de esta, que ha ejecutado sus órdenes de conformidad con la política de ejecución de la empresa» -/
structure Afterwards where
  venueTold : Bool
  clientAskedForProof : Bool
  proofGiven : Bool
  deriving DecidableEq, Repr

/-- To an eligible counterparty the venue need not be told (article 219), but proof is still owed (article 220). -/
def Afterwards.lawful (a : Afterwards) (c : ClientClass) : Bool := (a.venueTold || c == .eligibleCounterparty) && (!a.clientAskedForProof || a.proofGiven)

/-- The yearly report. [L:2023:6 art. 221] «resumirán y publicarán con periodicidad anual, respecto a cada clase de instrumento financiero, los cinco principales centros de ejecución de órdenes en términos de volúmenes de
    negociación» A firm that used fewer than five names those it used. -/
def venuesToPublish (used : Nat) : Nat := min 5 used

/-- Payment for order flow. [L:2023:6 art. 219] «no percibirán ningún tipo de remuneración, descuento o beneficio no monetario por dirigir órdenes de clientes a un concreto centro de negociación o de ejecución que infrinja los
    requisitos en materia de conflictos de intereses o de incentivos» So a payment is measured by the rules on inducements (`Business/Inducements`); it is not barred as such by this text. -/
def orderFlowPaymentAllowed (paid conformsToInducementAndConflictRules : Bool) : Bool := !paid || conformsToInducementAndConflictRules

/-! ## Queue and common orders

Article 218: not owed to eligible counterparties, see `orderRuleApplies`. -/

/-- An order as it stands in the book of the firm. -/
structure Queued where
  /-- Number by time of receipt. -/
  received : Nat
  /-- Number by time of execution. -/
  executed : Nat
  /-- Same instrument, side and kind. -/
  kind : Nat
  ofFirmItself : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 218] «permitirán la ejecución de órdenes de clientes, que sean equivalentes, con arreglo al momento en que fueron recibidas por la empresa de servicios de inversión» -/
def inTurn (a b : Queued) : Bool :=
  a.kind != b.kind || a.ofFirmItself || b.ofFirmItself || (decide (a.received < b.received) == decide (a.executed < b.executed)) || a.received == b.received

/-- The firm in front of its client. [L:2023:6 art. 218] «de forma que no se perjudique a ningún cliente cuando se realizan operaciones para varios de ellos o se actúa por cuenta propia» An own order executed before an equivalent client
    order that was already in the book harms the client when the price moved against it; the harm is a finding. -/
def ownDealingLawful (own client : Queued) (clientHarmed : Finding) : Option Bool :=
  if own.kind == client.kind && decide (client.received < own.executed) && decide (own.executed < client.executed) then
    clientHarmed.decide false true
  else some true

/-- Allocation of a common order. The law asks only that it be punctual and fair and that no client be harmed; the rules on partial execution are European. -/
def allocationLawful (punctual fair anyClientHarmed : Bool) : Bool := punctual && fair && !anyClientHarmed

/-- A limit order on shares that cannot be executed at once. [RD:2023:813 art. 141] «a menos que el cliente indique otra cosa, hacer pública inmediatamente dicha orden del cliente a precio limitado» «Se entenderá que la empresa cumple
    esta obligación transmitiendo las órdenes de clientes a precio limitado a un centro de negociación.» [L:2023:6 art. 218] «órdenes de clientes a precio limitado respecto de acciones admitidas a negociación en un mercado regulado o
    negociadas en un centro de negociación que no sean ejecutadas inmediatamente» The firm may not wait on its own judgement, for instance to fill the order later from its own book. -/
structure LimitOrder where
  tradedShares : Bool
  executedAtOnce : Bool
  clientSaidOtherwise : Bool
  sentToVenueAtOnce : Bool
  deriving DecidableEq, Repr

/-- `none` for a bank that did not send the order on: the law asks it for measures for the quickest execution, and the way to do it stands only in the decree. -/
def LimitOrder.lawful (l : LimitOrder) (k : ProviderKind) : Option Bool :=
  if k.lawBinds 218 != some true then none
  else if !l.tradedShares || l.executedAtOnce || l.clientSaidOtherwise || l.sentToVenueAtOnce then some true
  else if k.decreeBinds 141 then some false else none

/-! ## Portfolio managers as shareholders -/

/-- Policy of engagement. [RD:2023:813 art. 142] «Las empresas de servicios de inversión y entidades de crédito que presten el servicio de gestión discrecional e individualizada de carteras desarrollarán y pondrán en conocimiento del público una
    política de implicación» «harán pública con carácter anual la aplicación de su política de implicación» «publicarán el sentido de su voto en las juntas generales de las sociedades de las que poseen acciones» «de forma gratuita, en el
    sitio web» Votes may be left out when insignificant by subject or by size of the holding. -/
structure Engagement where
  policyPublished : Bool
  yearlyReport : Bool
  votesPublishedExceptInsignificant : Bool
  freeOnWebsite : Bool
  /-- [L:2023:6 art. 224] «deberán publicar una explicación clara y motivada sobre las razones para ello» -/
  departuresExplainedInPublic : Bool
  deriving DecidableEq, Repr

/-- Comply or explain: [L:2023:6 art. 224] «En caso de que las entidades comprendidas en el apartado 1 decidan no cumplir con uno o más de los requisitos» they explain. Only for firms and banks that manage portfolios; nothing here for the others. -/
def Engagement.lawful (e : Engagement) : Bool := (e.policyPublished && e.yearlyReport && e.votesPublishedExceptInsignificant && e.freeOnWebsite) || e.departuresExplainedInPublic

/-! ## Algorithms and direct electronic access -/

/-- [L:2023:6 art. 178] «Sistemas y controles de riesgo adecuados a sus actividades» «unos mecanismos efectivos que garanticen la continuidad de las actividades en caso de disfunción» «se asegurarán de que sus sistemas se hayan probado
    íntegramente y se supervisen» [RD:2023:813 art. 97] «lo notificarán a la CNMV y a las autoridades supervisoras de los centros de negociación de los que sean miembros o participantes» -/
structure Algorithm where
  riskControls : Bool
  /-- [L:2023:6 art. 178] «para garantizar que los sistemas de negociación no puedan usarse con ningún fin contrario al Reglamento (UE) n.º 596/2014» «o a las normas del centro de negociación» -/
  abuseControls : Bool
  continuityPlan : Bool
  fullyTestedAndSupervised : Bool
  notified : Bool
  /-- [RD:2023:813 art. 97] «se asegurará de que dichos registros sean suficientes para que la CNMV pueda supervisar el cumplimiento» -/
  sufficientRecords : Bool
  deriving DecidableEq, Repr

/-- Whether the rules on algorithms and direct access bind the provider: investment firms and banks. A national advice firm has no such business, and [RD:2023:813 art. 21] takes these articles out for it; a fund manager is not named. -/
def algorithmRulesBind (k : ProviderKind) : Bool := k.isInvestmentFirm || k == .creditInstitution

def Algorithm.lawful (a : Algorithm) : Bool := a.riskControls && a.abuseControls && a.continuityPlan && a.fullyTestedAndSupervised && a.notified && a.sufficientRecords

/-- Whether an algorithm is a strategy of market making. [RD:2023:813 art. 98] «cuando negocia por cuenta propia, su estrategia, como miembro o como participante en uno o varios centros de negociación, incluye el anuncio simultáneo de cotizaciones firmes de compra y venta de magnitud comparable y a precios competitivos» «proporcionando así liquidez al mercado con regularidad y frecuencia» -/
def isMarketMaking (onOwnAccount memberOfVenue firmTwoSidedQuotes regularLiquidity : Bool) : Bool := onOwnAccount && memberOfVenue && firmTwoSidedQuotes && regularLiquidity

/-- [RD:2023:813 art. 98] «de manera continuada durante una proporción determinada del horario de negociación del centro de negociación, salvo en circunstancias excepcionales» «suscribir un acuerdo vinculante por escrito con el centro de negociación» «contar con sistemas y controles efectivos que garanticen el cumplimiento» -/
structure MarketMaker where
  quotesForAgreedShareOfHours : Bool
  exceptionalCircumstances : Bool
  writtenAgreementWithVenue : Bool
  controlsForAgreement : Bool
  deriving DecidableEq, Repr

def MarketMaker.lawful (m : MarketMaker) : Bool := (m.quotesForAgreedShareOfHours || m.exceptionalCircumstances) && m.writtenAgreementWithVenue && m.controlsForAgreement

/-- Last day on which the orders of high-frequency trading must be kept. [RD:2023:813 art. 97] «conservará durante un periodo de cinco años a partir de la fecha de presentación de la orden a un centro de negociación o a otra empresa de servicios
    de inversión para su ejecución, los registros precisos y secuenciados en el tiempo de todas sus órdenes, incluidos los cancelados» -/
def highFrequencyRecordUntil (sent : Date) : Date := sent.addYears 5

/-- A client that uses the trading code of the firm. [L:2023:6 art. 179] «Quedará prohibido el acceso electrónico directo a un centro de negociación si no se cumplen los controles previstos en el apartado anterior.» «un acuerdo vinculante por escrito
    entre la empresa y el cliente» [RD:2023:813 art. 99] «lo notificarán a la CNMV» -/
structure DirectAccess where
  clientAssessedAndReviewed : Bool
  tradingAndCreditThresholds : Bool
  tradingSupervised : Bool
  riskControls : Bool
  writtenAgreement : Bool
  notified : Bool
  /-- [RD:2023:813 art. 99] «adoptará las medidas necesarias para conservar registros» -/
  sufficientRecords : Bool
  deriving DecidableEq, Repr

def DirectAccess.lawful (d : DirectAccess) : Bool :=
  d.clientAssessedAndReviewed && d.tradingAndCreditThresholds && d.tradingSupervised && d.riskControls && d.writtenAgreement && d.notified && d.sufficientRecords

/-- The firm answers for what its client does with the code: [L:2023:6 art. 179] «será responsable de garantizar que la clientela que utilice ese servicio cumpla los requisitos establecidos en esta ley y las normas del centro de
    negociación». A clause that puts this on the client does not free the firm. -/
def firmAnswersForAccess (_clauseShiftsItToClient : Bool) : Bool := true

/-! ## Own dealing of the smaller firms -/

/-- What the firm does with its own money. -/
inductive OwnDeal where
  /-- Securities admitted to trading, only to make its own funds yield. -/
  | listedForYield (position ownFundsLessIlliquid : NatCents)
  /-- Unlisted: what the firm needs to be a member of a market or of its clearing and settlement system. -/
  | marketMembership
  /-- Unlisted: shares in the manager of the investors' fund, in a company that extends the business, or in a regulated financial entity. -/
  | permittedHolding
  /-- Unlisted, of any other kind. -/
  | otherUnlisted
  /-- Derivatives. -/
  | derivative (coversRisksOfThatPortfolio : Bool)
  /-- Counterpart for a client. -/
  | counterpartToClient (instrumentalAndTransitory indispensableToAvoidBreach : Bool)
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 73] «con el fin exclusivo de rentabilizar sus recursos propios hasta el importe de estos, deducidos las inversiones permanentes o de baja liquidez» «estará limitada exclusivamente a asegurar una adecuada cobertura de los
    riesgos asumidos en el resto de la cartera» «sólo podrán ofrecer, con carácter instrumental y transitorio, contrapartida a su clientela cuando resulte indispensable para evitar el incumplimiento de obligaciones derivadas del desarrollo de
    sus actividades de negociación por cuenta ajena» [RD:2023:813 art. 74] «podrán adquirir valores por cuenta propia en las circunstancias previstas en el artículo 73.1, 2, a excepción de su párrafo a), y 3» for portfolio managers, and [RD:2023:813 art. 75]
    «sólo podrán adquirir valores por cuenta propia en las circunstancias previstas en el artículo 73.1 y 2, a excepción de su párrafo a), y 3» for advice firms and for national ones that are legal persons. Those two may never be counterpart of a client. A securities company deals on own account as a service and has no such limits;
    for banks and fund managers `none`. -/
def OwnDeal.lawful (k : ProviderKind) (d : OwnDeal) : Option Bool :=
  match k with
  | .securitiesCompany => some true
  | .creditInstitution | .fundManager => none
  | .securitiesAgency | .portfolioManager | .adviceFirm | .nationalAdviceFirm =>
    some <| match d with
      | .listedForYield p f => decide (p ≤ f)
      | .marketMembership => k == .securitiesAgency
      | .permittedHolding => true
      | .otherUnlisted => false
      | .derivative covers => covers
      | .counterpartToClient t i => k == .securitiesAgency && t && i

/-! ## Theorems -/

/-- A lower price does not win when the costs eat it: the comparison is on the sum. -/
theorem total_consideration (o p : Offer) (h : o.price + o.costs ≤ p.price + p.costs) : o.asGood .buy p = true := by
  simp [Offer.asGood, h]

/-- The firm's own dearer commission at a venue counts against that venue. -/
theorem own_commission_counts (o : Offer) (extra : NatCents) (h : 0 < extra) :
    ({ o with ownCommission := o.ownCommission + extra } : Offer).asGood .buy o = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have hc' : o.price + (o.venueFees + o.clearingAndSettlement + o.otherThirdParties + (o.ownCommission + extra)) ≤
      o.price + (o.venueFees + o.clearingAndSettlement + o.otherThirdParties + o.ownCommission) := of_decide_eq_true hc
  unfold NatCents at *
  omega

/-- To be as good is reflexive and transitive, so among any venues of the policy there is one that satisfies the duty. -/
theorem asGood_trans (s : Side) (a b c : Offer) (h1 : a.asGood s b = true) (h2 : b.asGood s c = true) : a.asGood s c = true := by
  cases s <;> simp only [Offer.asGood, decide_eq_true_eq] at * <;> unfold NatCents at * <;> omega

/-- When the client chose the venue, another venue is a breach even if it was cheaper, whatever the class of the client. -/
theorem instruction_prevails (o : Order) (v : Nat) (c : Offer) (os : List Offer)
    (hi : o.instructedVenue = some v) (hv : c.venue ≠ v) : bestResult .securitiesCompany o c os = some false := by
  have h : ProviderKind.lawBinds .securitiesCompany 222 = some true := by decide
  cases hc : o.client <;> simp_all [bestResult]

/-- FINDING: article 196.3 frees the firm, towards an eligible counterparty, from the duty of best execution (218) but not from the duties built on it: the consent to the execution policy (220), the proof on request that the policy was kept (220.3) and the total consideration and instructions (222).
    So a firm must explain, and have agreed, a policy for a result that it does not owe. -/
theorem finding_policy_without_duty : orderRuleApplies .securitiesCompany .eligibleCounterparty 218 = some false ∧ orderRuleApplies .securitiesCompany .eligibleCounterparty 220 = some true ∧
    orderRuleApplies .securitiesCompany .eligibleCounterparty 222 = some true := by decide

/-- Tacit consent to the policy does not open the way outside a venue. -/
theorem off_venue_needs_express (n : PolicyNotice) (k : ProviderKind) (h : n.expressOffVenueConsent = false) : mayExecute k n false ≠ some true := by
  unfold mayExecute; split <;> simp [h]

/-- An order of a client in front, its own order executed first, harm established: unlawful. -/
theorem front_running (own client : Queued) (hk : own.kind = client.kind) (h1 : client.received < own.executed) (h2 : own.executed < client.executed) :
    ownDealingLawful own client .established = some false := by
  simp [ownDealingLawful, hk, h1, h2, Finding.decide]

/-! ## Worked cases -/

/-- 100 shares at 10.00 with 12 euros of costs against 10.05 with 4 euros: the dearer price wins by 3 euros. -/
example : (Offer.mk 2 (euros 1005) (euros 4) 0 0 0).asGood .buy (Offer.mk 1 (euros 1000) (euros 12) 0 0 0) = true ∧
    (Offer.mk 1 (euros 1000) (euros 12) 0 0 0).asGood .buy (Offer.mk 2 (euros 1005) (euros 4) 0 0 0) = false := by decide

/-- For a seller the same venues: 1 000 less 12 against 1 005 less 4. -/
example : bestResult .securitiesAgency ⟨.retail, .sell, none⟩ ⟨1, euros 1000, euros 12, 0, 0, 0⟩ [⟨2, euros 1005, euros 4, 0, 0, 0⟩] = some false := by decide

/-- A limit order kept back for the own book. -/
example : (LimitOrder.mk true false false false).lawful .securitiesAgency = some false ∧ (LimitOrder.mk true false false false).lawful .creditInstitution = none := by decide

/-- An advice firm that takes the other side of its client's trade, against an agency that must do so to keep its word. -/
example : (OwnDeal.counterpartToClient true true).lawful .adviceFirm = some false ∧ (OwnDeal.counterpartToClient true true).lawful .securitiesAgency = some true := by decide

end SpanishLaw.Business.OrderExecution
