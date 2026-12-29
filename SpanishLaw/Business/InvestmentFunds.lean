import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Investment funds

Holders and capital, fee caps, how an order is priced and paid, transfer to another fund, separation right, diversification limits, hedge funds and who may buy them,
related transactions, the depositary and its liability, fines. Governs institutions authorised in Spain; foreign ones sold here follow only articles 15 to 15 quinquies.

COVERS L:2003:35 5, 8, 12, 18, 28, 58, 60, 62, 67-68, 83, 85-87, 90
COVERS RD:2012:1082 3, 5-6, 14, 16, 49-51, 53, 73-74, 76, 78-80, 130, 136, 146
LEFT OUT L:2003:35 2, 15, 15-bis, 15-ter, 15-quater, 15-quinquies: foreign funds, admission by the commission before they are sold here
LEFT OUT L:2003:35 5, 12, 18, 28: tax papers of the transfer, changes that need no authorisation, language and form of papers
LEFT OUT L:2003:35 58, 60, 62: conditions of non-EU depositaries, contract that moves the liability to a delegate (art. 62 bis)
LEFT OUT L:2003:35 67: indirect persons; companies that run themselves and the simplified approval, in `Business/FundMergersAndAgents`
LEFT OUT L:2003:35 80-82: the list of breaches
LEFT OUT L:2003:35 85, 86, 86-bis: penalties beside the fine, fines of directors, notice to other authorities
LEFT OUT L:2003:35 46: other duties of the manager
LEFT OUT RD:2012:1082 3, 6: funds held only by other funds
LEFT OUT RD:2012:1082 5: research costs, custody charge of the distributor, leave of the minister to vary the caps by a quarter
LEFT OUT RD:2012:1082 14: procedure of registration, single-fund investors
LEFT OUT RD:2012:1082 16: voluntary renunciation by companies
LEFT OUT RD:2012:1082 49, 50, 51: derivatives, audit and seat of unlisted issuers, limits of one issue in circulation but for those modelled
LEFT OUT RD:2012:1082 72: non-harmonised funds, which may leave some limits
LEFT OUT RD:2012:1082 73, 74: loans by hedge funds, their notices, periods of stay, pro-rating of redemptions
LEFT OUT RD:2012:1082 78: suspended securities of one issuer, payment in kind
LEFT OUT RD:2012:1082 79: making of listed funds
LEFT OUT RD:2012:1082 146: reports on the separation of manager and depositary
LEFT OUT RD:2012:1082 80: authorised capital
LEFT OUT RD:2012:1082 136: diligence that the depositary must prove in detail
LEFT OUT RD:2012:1082 48, 52: list of assets, derivatives
-/

namespace SpanishLaw.Business.InvestmentFunds

open SpanishLaw.Core

/-! ## Holders and capital -/

inductive Vehicle where
  /-- Ordinary financial fund (*fondo de inversión*). -/
  | fund
  /-- Compartment of such a fund. -/
  | compartment
  /-- Investment company with variable capital (*SICAV*). -/
  | company
  /-- Compartment of such a company. -/
  | companyCompartment
  /-- Hedge fund (*IIC de inversión libre*). -/
  | hedgeFund
  deriving DecidableEq, Repr

/-- Least number of holders. A fund or company with compartments needs 100 in all besides. [RD:2012:1082 art. 3] «no será inferior a 100» «no podrá ser inferior a 20, sin que, en ningún caso, el número de partícipes totales que integren el fondo sea inferior a 100» [RD:2012:1082 art. 6] «el número mínimo de accionistas en cada uno de los compartimentos no podrá ser inferior a 20» [RD:2012:1082 art. 73] «tendrán como mínimo 25 accionistas o partícipes» -/
def minimumHolders : Vehicle → Nat
  | .fund | .company => 100
  | .compartment | .companyCompartment => 20
  | .hedgeFund => 25

/-- Least capital; `none` where the articles read here give none. [RD:2012:1082 art. 76] «patrimonio mínimo de tres millones de euros, que deberá ser mantenido mientras estén inscritos en los registros de la CNMV, sin perjuicio de lo dispuesto en el artículo 16.1» [RD:2012:1082 art. 76] «patrimonio mínimo de 600.000 euros» [RD:2012:1082 art. 80] «será de 2.400.000 euros» «un capital mínimo desembolsado de 480.000 euros» -/
def minimumCapital : Vehicle → Option NatCents
  | .fund => some (euros 3000000)
  | .compartment => some (euros 600000)
  | .company => some (euros 2400000)
  | .companyCompartment => some (euros 480000)
  | .hedgeFund => none

/-- The number of holders must be reached by this day. [L:2003:35 art. 5] «dispondrán de un plazo de un año, contado a partir de su inscripción» -/
def holdersBy (registered : Date) : Date := civilExpiry registered (.years 1)

/-- What a fund or its compartment may start with; a company must have all of its capital paid from the start. [RD:2012:1082 art. 76] «No obstante, podrán constituirse fondos de inversión y compartimentos con un patrimonio inferior que, en el caso de los fondos, no será inferior a 300.000 euros y, en el de los compartimentos, a 60.000 euros» [RD:2012:1082 art. 80] «íntegramente suscrito y desembolsado desde el momento de la constitución de la sociedad» -/
def startingCapital : Vehicle → Option NatCents
  | .fund => some (euros 300000)
  | .compartment => some (euros 60000)
  | v => minimumCapital v

/-- Whether the capital of a new institution suffices. [RD:2012:1082 art. 76] «a condición de que en el plazo máximo de seis meses, contados a partir de su inscripción en el registro de la CNMV, alcancen el patrimonio mínimo» After that a fall below the least gives a year: `restoreBy`. -/
def capitalLawful (v : Vehicle) (today registered : Date) (capital : NatCents) : Option Bool :=
  match minimumCapital v, startingCapital v with
  | some least, some start => some (decide (least ≤ capital) || (decide (start ≤ capital) && decide (today ≤ civilExpiry registered (.months 6))))
  | _, _ => none

/-- A fall below the least capital or number of holders through the market or the law. [RD:2012:1082 art. 16] «dichas instituciones gozarán del plazo de un año, durante el cual podrán continuar operando como tales» Then the entry is struck and a fund is dissolved. -/
def restoreBy (fell : Date) : Date := civilExpiry fell (.years 1)

/-! ## Fees -/

/-- Yearly management fee of a financial fund, in basis points of the capital and of the results. -/
structure ManagementFee where
  onCapital : BasisPoints
  onResults : BasisPoints
  deriving DecidableEq, Repr

/-- What a cap depends on. -/
inductive FeeRegime where
  /-- Financial fund. -/
  | financialFund
  /-- Fund that invests in property (*fondo de inversión inmobiliaria*). -/
  | propertyFund
  /-- Investment company. -/
  | company
  /-- Hedge fund, or fund of hedge funds. -/
  | hedgeFund
  deriving DecidableEq, Repr

/-- Highest yearly management fee: on capital alone, on results alone, and the pair when both are used; `none` where no cap is set.
    [RD:2012:1082 art. 5] «Cuando la comisión se calcule únicamente en función del patrimonio del fondo, el 2,25 % de este.» «Cuando se calcule únicamente en función de los resultados, el 18 % de estos.» «Cuando se utilicen ambas variables, el 1,35 % del patrimonio y el 9 % de los resultados.» «que no podrá ser superior al 4% del patrimonio del fondo o al 10% de sus resultados si se calcula en función de éstos; o al 1,50% del patrimonio y el 5% de sus resultados si se calcula en función de ambos»
    [RD:2012:1082 art. 6] «Será igualmente de aplicación a las SICAV el apartado 3 (excepto en los límites máximos de comisión)» [RD:2012:1082 art. 73] «No les resultarán de aplicación las previsiones de este reglamento sobre los límites máximos y las formas de cálculo de las comisiones de gestión, depósito, suscripción y reembolso.» -/
def FeeRegime.managementCap : FeeRegime → Option (BasisPoints × BasisPoints × ManagementFee)
  | .financialFund => some (225, 1800, ⟨135, 900⟩)
  | .propertyFund => some (400, 1000, ⟨150, 500⟩)
  | .company | .hedgeFund => none

/-- The rate on results is measured on the net results after the fee itself. [RD:2012:1082 art. 5] «el límite establecido se aplicará una vez descontada la propia comisión» No cap set: always within it. -/
def ManagementFee.withinCapOf (f : ManagementFee) (g : FeeRegime) : Bool :=
  match g.managementCap with
  | none => true
  | some (capital, results, both) =>
    if f.onResults = 0 then decide (f.onCapital ≤ capital)
    else if f.onCapital = 0 then decide (f.onResults ≤ results)
    else decide (f.onCapital ≤ both.onCapital) && decide (f.onResults ≤ both.onResults)

/-- The caps of an ordinary financial fund. -/
def ManagementFee.withinCap (f : ManagementFee) : Bool := f.withinCapOf .financialFund

/-- The fee on results may be paid only on a gain over the whole reference period; so too in companies, and in hedge funds sold to retail investors. [RD:2012:1082 art. 5] «cuando se haya acumulado una rentabilidad positiva durante dicho periodo» [RD:2012:1082 art. 5] «como mínimo los últimos 5 años» -/
def resultsFeePayable (gainOverPeriod : Bool) (periodYears : Nat) : Bool := gainOverPeriod && decide (5 ≤ periodYears)

/-- Subscription or redemption in a financial fund: the fee, the discount kept for the fund, and their sum. [RD:2012:1082 art. 5] «ni las comisiones de suscripción y reembolso, ni los descuentos a favor del fondo que se practiquen en las suscripciones y reembolsos, ni la suma de ambos, podrán ser superiores al 5% del valor liquidativo de las participaciones» -/
def entryExitWithinCap (fee discountForFund : BasisPoints) : Bool := decide (fee + discountForFund ≤ 500)

/-- Yearly fee of the depositary, in basis points of the capital; `none`: no cap in the decree. [RD:2012:1082 art. 5] «no podrá exceder del dos por 1.000 anual del patrimonio» «no podrá exceder del cuatro por 1.000 anual del patrimonio del fondo» Higher only for work mostly abroad and with leave of the commission; the settlement of trades is paid apart, a delegate never. -/
def FeeRegime.depositaryCap : FeeRegime → Option BasisPoints
  | .financialFund => some 20
  | .propertyFund => some 40
  | .company | .hedgeFund => none

def depositaryWithinCap (g : FeeRegime) (fee : BasisPoints) (abroadAndAuthorised : Bool) : Bool :=
  match g.depositaryCap with
  | none => true
  | some cap => decide (fee ≤ cap) || abroadAndAuthorised

/-- Whether a fee may be charged at all: how it is reckoned, its cap, what is really charged and who gets it stand in the prospectus. [L:2003:35 art. 8] «En el folleto, y en el documento con los datos fundamentales para el inversor, se deberán recoger la forma de cálculo y el límite máximo de las comisiones, las comisiones efectivamente cobradas y la entidad beneficiaria de su cobro.» -/
def feeInPapers (methodAndCap chargedRate beneficiary : Bool) : Bool := methodAndCap && chargedRate && beneficiary

/-- A fund that buys funds of its own group bears no entry and exit fees of them. [RD:2012:1082 art. 5] «no podrá soportar comisiones de suscripción y reembolso ni aquella parte de la comisión de gestión que corresponda a costes de comercialización de las IIC en las que invierta cuando estén gestionadas por su misma SGIIC o por una sociedad perteneciente a su mismo grupo» -/
def entryFeeOfTargetLawful (sameGroup : Bool) (fee : BasisPoints) : Bool := !sameGroup || fee == 0

/-- Within one class the management fee is one for all. [RD:2012:1082 art. 5] «se aplicarán las mismas comisiones de gestión y de depósito a todas las participaciones de una misma clase» -/
def sameClassSameFee (feeOfOne feeOfOther : ManagementFee) : Bool := feeOfOne == feeOfOther

/-- Other expenses. [RD:2012:1082 art. 5] «expresamente previstos en su folleto informativo» [RD:2012:1082 art. 5] «servicios efectivamente prestados al fondo que resulten imprescindibles» -/
def otherExpenseLawful (inProspectus reallyRendered indispensable alreadyPaidByFees : Bool) : Bool := inProspectus && reallyRendered && indispensable && !alreadyPaidByFees

/-! ## Orders -/

/-- An order is taken only while its price is unknown. [RD:2012:1082 art. 78] «en un momento en el que el valor liquidativo aplicable resulte desconocido para el inversor y resulte imposible de estimar de forma cierta» [RD:2012:1082 art. 78] «una hora de corte a partir de la cual las órdenes recibidas se considerarán realizadas al día hábil siguiente»
    Minutes of the day; the order counts for the day itself (0) or the next working day (1); the prospectus says which value a day's orders get. -/
def pricedAfterDays (orderMinute cutOffMinute : Nat) : Nat := if orderMinute < cutOffMinute then 0 else 1

/-- The cut-off of a distributor. [RD:2012:1082 art. 78] «serán anteriores a la establecida por la SGIIC con carácter general» -/
def distributorCutOffLawful (distributor manager : Nat) : Bool := decide (distributor < manager)

/-- Payment of a redemption by the depositary, in working days from the date of the applicable value (not from the order). [RD:2012:1082 art. 78] «en el plazo máximo de tres días hábiles» [RD:2012:1082 art. 78] «podrá ampliarse a cinco días hábiles cuando las especialidades de las inversiones que superen el 5% del patrimonio del fondo así lo exijan» Not for hedge funds: `hedgePayBefore`. -/
def payBy (p : Place) (valueDate : Date) (specialInvestments : Bool) : Date := adminDaysExpiry p valueDate (if specialInvestments then 5 else 3)

/-- Whether ten days' notice may be asked before a redemption. [RD:2012:1082 art. 78] «los reembolsos por cifras superiores a los 300.000 euros exijan para su plena efectividad el preaviso a la SGIIC con diez días de antelación» «cuando la suma total de lo reembolsado a un mismo partícipe dentro de un período de diez días sea igual o superior a 300.000 euros»
    `lastTenDays`: redeemed to the holder (or by one proxy) within ten days, the last not more than ten days ago. `otherTerms`: other sums or periods in the prospectus and the rules. «siempre que esté justificado por la política de inversiones y el periodo de preaviso sea como máximo el establecido para atender las solicitudes de suscripción y reembolso» -/
def noticeMayBeAsked (inRules : Bool) (amount lastTenDays : NatCents) (otherTerms : Bool) (justifiedAndNotLonger : Finding) : Bool :=
  (inRules && decide (euros 300000 < amount)) || decide (euros 300000 ≤ lastTenDays) || (otherTerms && justifiedAndNotLonger.isEstablished)

/-- Who may stop subscriptions and redemptions: the commission (no price can be found, or force majeure), not the manager alone, but for a halted market. [L:2003:35 art. 70-bis] «cuando no sea posible la determinación de su precio o concurra otra causa de fuerza mayor» [RD:2012:1082 art. 78] «siempre que tales valores representen más del 80 % del valor del patrimonio del fondo» [RD:2012:1082 art. 78] «previa comunicación a la CNMV» -/
def suspensionLawful (byCommission wholeMarketHalted toldCommissionBefore : Bool) (haltedShare : BasisPoints) : Bool :=
  byCommission || (wholeMarketHalted && toldCommissionBefore && decide (8000 < haltedShare))

/-! ## Transfer to another fund -/

/-- [L:2003:35 art. 28] «en el plazo máximo de un día hábil desde que obre en su poder» [L:2003:35 art. 28] «un máximo de dos días hábiles desde la recepción de la solicitud» -/
def destinationForwardsBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 1
def originChecksBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 2

/-- The money goes from fund to fund, never through the hands of the holder; the request goes to the destination, in writing. [L:2003:35 art. 28] «desde la cuenta de la IIC de origen a la cuenta de la IIC de destino» -/
def transferProper (askedInWriting toDestination moneyFundToFund informationSent : Bool) : Bool := askedInWriting && toDestination && moneyFundToFund && informationSent

/-- From when the money must move: the third working day after the request reached the fund of origin; then the periods of a redemption run. [L:2003:35 art. 28] «deberán realizarse, a partir del tercer día hábil desde la recepción de la solicitud, en los plazos reglamentariamente establecidos para el pago de los reembolsos» -/
def moneyMovesFrom (p : Place) (receivedByOrigin : Date) : Date := adminDaysExpiry p receivedByOrigin 3

/-- Listed funds have no transfer: their units are sold on the exchange. [RD:2012:1082 art. 79] «No resultará de aplicación a los fondos de inversión cotizados el procedimiento de traspaso de participaciones previsto en el artículo 28 de la Ley 35/2003» -/
def transferAvailable (listedFund : Bool) : Bool := !listedFund

/-! ## Papers -/

/-- [L:2003:35 art. 18] «Con antelación suficiente a la suscripción» The key information document in every case; the prospectus and last reports on request and free. [L:2003:35 art. 18] «previa solicitud, el folleto y los últimos informes anual y semestral publicados» -/
def papersGiven (keyDocumentInTime asked prospectusAndReports charged : Bool) : Bool := keyDocumentInTime && (!asked || prospectusAndReports) && !charged

/-- Paper instead of electronic messages. [L:2003:35 art. 18] «no faciliten los datos necesarios para ello o cuando manifiesten por escrito la preferencia por recibirla físicamente» -/
def onPaper (professional gaveNoData prefersInWriting : Bool) : Bool := !professional && (gaveNoData || prefersInWriting)

/-! ## Changes of the fund and the right to leave free of charge -/

/-- [RD:2012:1082 art. 14] «deberá ser comunicada a los partícipes con carácter previo a su entrada en vigor, con una antelación mínima de 30 días naturales» Reading adopted: thirty whole days between, so that the period to leave has run out. A change of the rules that was authorised is told within ten days of the authorisation besides. -/
def changeMayEnterFrom (sent : Date) : Date := (civilExpiry sent (.days 30)).addDays 1

inductive Change where
  | investmentPolicySubstantial
  /-- Policy of distributing the results. -/
  | distributionPolicy
  | feeSetOrRaised
  /-- Discount in favour of the fund set, raised or lifted. -/
  | discountForFund
  /-- Manager or depositary replaced. -/
  | managerOrDepositaryReplaced (sameGroup continuity : Bool)
  /-- Management of the portfolio given to another firm. -/
  | portfolioDelegated
  | mergerSplitOrConversion
  /-- Control of the manager or of the depositary. -/
  | controlOfManagerOrDepositary
  | frequencyOfValue
  | becomesCompartments
  /-- The manager by whom the fund is known, where the prospectus says so. -/
  | relevantManager
  /-- Fits the credit rating to that of the Kingdom, the duration to the classes of the commission, or a change of law; or lies outside the list. -/
  | notSubstantial
  deriving DecidableEq, Repr

/-- Changes on the list. [RD:2012:1082 art. 14] «un cambio sustancial de la política de inversión o de la política de distribución de resultados, la sustitución de la sociedad gestora o del depositario, la delegación de la gestión de la cartera de la institución en otra entidad, el cambio de control de la sociedad gestora o del depositario, la transformación, fusión o escisión del fondo o del compartimento, el establecimiento o elevación de las comisiones, el establecimiento, elevación o eliminación de descuentos a favor del fondo» «será considerado como un cambio sustancial de la política de inversión»
    [L:2003:35 art. 12] «no existirá derecho de separación en los casos de sustitución de la sociedad gestora o del depositario siempre que la entidad sustituta sea del mismo grupo, o en los casos de fusión o creación de una sociedad gestora o depositario del mismo grupo» -/
def Change.givesRights : Change → Bool
  | .notSubstantial => false
  | .managerOrDepositaryReplaced sameGroup continuity => !(sameGroup && continuity)
  | _ => true

/-- Units of the fund may be given back or moved, in whole or in part, free of charge. [L:2003:35 art. 12] «siempre que exista comisión de reembolso o gastos o descuentos asociados al mismo, los partícipes tendrán derecho de separación, sin deducción de comisión ni gasto alguno» Holders of a fund, not shareholders of a company; in listed funds the right is used on the exchange, at its ordinary costs. -/
def separationRight (c : Change) (exitCostExists : Bool) : Bool := exitCostExists && c.givesRights

/-- Whether the holders must be told thirty days ahead. A change of control is told within ten days after it, a relevant manager who goes at once within ten working days, and a depositary replaced by later corporate operations may be entered at once.
    [RD:2012:1082 art. 14] «El cambio de control de la SGIIC y del depositario, una vez efectuado y comunicado a la CNMV, deberá ser comunicado a los partícipes en el plazo de diez días.» «Si la sustitución del gestor relevante tuviera efectos inmediatos, también podrá ser comunicada a los partícipes del fondo de inversión con posterioridad a su entrada en vigor, en el plazo de diez días hábiles.» «Las modificaciones que se refieran a la sustitución del depositario como consecuencia de operaciones societarias sobrevenidas» `immediate`: one of the last two. -/
def noticeThirtyDaysAhead (c : Change) (immediate : Bool) : Bool :=
  c.givesRights && !immediate && c != .controlOfManagerOrDepositary

/-- Last day to leave without charge. [RD:2012:1082 art. 14] «durante el plazo de treinta días naturales (contado a partir de la remisión de las comunicaciones a los partícipes)» «por el valor liquidativo que corresponda a la fecha del último día de los treinta días naturales de información» In a merger of institutions article 44 has its own right, until five working days before the exchange ratio is reckoned. -/
def leaveFreeUntil (sent : Date) : Date := civilExpiry sent (.days 30)

/-! ## Diversification, in basis points of the fund; not for hedge funds (art. 73.1.i) -/

inductive IssuerKind where
  | ordinary
  /-- Member state of the Union, region, local body, international body with Spain, or another state rated not below Spain. -/
  | publicBody
  /-- Bonds of a bank of the Union covered by assets, such as *cédulas hipotecarias*. -/
  | coveredBond
  deriving DecidableEq, Repr

/-- Holdings of securities of one issuer (a group of companies counts as one: art. 51.1). -/
structure IssuerHolding where
  bps : BasisPoints
  kind : IssuerKind
  deriving DecidableEq, Repr

/-- Sum of the holdings of a kind that are above five per cent. -/
def sumAboveFive (portfolio : List IssuerHolding) (k : IssuerKind) : BasisPoints :=
  ((portfolio.filter (fun h => h.kind == k && decide (500 < h.bps))).map (·.bps)).sum

/-- [RD:2012:1082 art. 50] «no podrá superar el 5% del patrimonio de la IIC» «Quedará ampliado al 10%, siempre que la inversión en los emisores en los que supere el 5% no exceda del 40% del patrimonio» «Quedará ampliado al 35%» «Quedará ampliado al 25% cuando se trate de inversiones en obligaciones emitidas por entidades de crédito» «El total de las inversiones en este tipo de obligaciones en las que se supere el límite del 5% no podrá superar el 80% del patrimonio de la IIC»
    «se diversifique, al menos, en seis emisiones diferentes y que la inversión en valores de una misma emisión no supere el 30% del activo de la IIC» `sixIssuesAndProspectus`: those terms and the warning in the prospectus. For funds that do not follow an index: `indexIssuerCap`. -/
def diversified (portfolio : List IssuerHolding) (sixIssuesAndProspectus : Bool) : Bool :=
  portfolio.all (fun h => match h.kind with
    | .ordinary => decide (h.bps ≤ 1000)
    | .publicBody => decide (h.bps ≤ 3500) || sixIssuesAndProspectus
    | .coveredBond => decide (h.bps ≤ 2500)) &&
  decide (sumAboveFive portfolio .ordinary ≤ 4000) && decide (sumAboveFive portfolio .coveredBond ≤ 8000)

/-- One issuer in a fund that copies an index, or that only takes it as a reference (then half through listed derivatives). [RD:2012:1082 art. 50] «la inversión en acciones u obligaciones del mismo emisor podrá alcanzar el 20% del patrimonio de la IIC. Este límite se podrá ampliar al 35% para un único emisor, cuando concurran causas excepcionales en el mercado» «podrá alcanzar el 10% del patrimonio de la IIC. Asimismo, se podrá invertir otro 10% adicional» -/
def indexIssuerCap (copies derivativesUsed exceptionalAndSingle : Bool) : BasisPoints :=
  if exceptionalAndSingle then 3500 else if copies || derivativesUsed then 2000 else 1000

/-- Part of what is in circulation that one institution may hold: non-voting shares, debt or money market paper of one issuer; units of another fund. [RD:2012:1082 art. 51] «En acciones sin voto de un mismo emisor por encima del 10 por cien de las acciones sin voto en circulación de este.» «En acciones o participaciones de una misma IIC por encima del 25 % del volumen en circulación» Not for public issuers. -/
def shareOfIssueLawful (unitsOfFund publicIssuer : Bool) (held : BasisPoints) : Bool := publicIssuer || decide (held ≤ if unitsOfFund then 2500 else 1000)

/-- All together towards one ordinary issuer: securities, derivatives, deposits; with public securities and covered bonds the ceiling is 35 per cent (art. 51.4). [RD:2012:1082 art. 51] «no podrá superar el 20 por ciento del patrimonio de la IIC» -/
def exposureLawful (securities derivatives deposits : BasisPoints) : Bool := decide (securities + derivatives + deposits ≤ 2000)

/-- In one other fund; in funds outside the directive altogether. [RD:2012:1082 art. 51] «no podrá superar el 20% del patrimonio de la IIC» [RD:2012:1082 art. 51] «no podrá superar el 30% del patrimonio de la IIC» -/
def fundsOfFundsLawful (inOne notHarmonisedAll : BasisPoints) : Bool := decide (inOne ≤ 2000) && decide (notHarmonisedAll ≤ 3000)

/-- An unlisted issuer, its group, and all unlisted and like assets together. [RD:2012:1082 art. 49] «más del 2% de su patrimonio en valores emitidos o avalados por una misma entidad» «más del 4% de su patrimonio invertido en valores emitidos o avalados a entidades pertenecientes a un mismo grupo» «Queda prohibida la inversión de las IIC en valores no cotizados emitidos por entidades pertenecientes a su grupo o al grupo de su SGIIC.»
    [RD:2012:1082 art. 48] «hasta un máximo conjunto del 10 por ciento de su patrimonio» -/
def unlistedLawful (ofIssuer ofItsGroup allSuch : BasisPoints) (ownGroup : Bool) : Bool :=
  decide (ofIssuer ≤ 200) && decide (ofItsGroup ≤ 400) && decide (allSuch ≤ 1000) && !ownGroup

/-- When an excess that came without a new purchase must be gone. [RD:2012:1082 art. 51] «en el plazo de seis meses contado desde el momento en que se produjo» [RD:2012:1082 art. 51] «cuando el exceso supere los límites en más de un 35%» [RD:2012:1082 art. 51] «en el plazo de tres meses»
    First date: down below 35 per cent of the limit; second: all of it. `none`: no excess, or one made by a purchase, which has no period. The commission may add up to three months; for unlisted securities the period is one month (art. 49). -/
def correctExcessBy (arose : Date) (limit held : BasisPoints) (byPurchase : Bool) : Option (Date × Date) :=
  if byPurchase || decide (held ≤ limit) then none
  else some (civilExpiry arose (.months (if 35 * limit < 100 * (held - limit) then 3 else 6)), civilExpiry arose (.months 6))

/-- Enough liquid assets. [RD:2012:1082 art. 53] «puedan venderse con rapidez y a un precio próximo» [RD:2012:1082 art. 53] «pruebas de resistencia o tensión» -/
def liquidityKept (sellableFastAtFairPrice meetsRedemptionsAlsoUnderStress stressTested : Bool) : Bool := sellableFastAtFairPrice && meetsRedemptionsAlsoUnderStress && stressTested

/-! ## Hedge funds -/

/-- A person to whom units of a hedge fund are offered. -/
structure HedgeBuyer where
  professional : Bool
  commitment : NatCents
  /-- Own paper, apart from the contract, that he knows the risks. -/
  riskPaperApart : Bool
  /-- A discretionary mandate that allows these funds and has equal warnings. -/
  mandateWithWarnings : Bool
  /-- Follows a personal recommendation of a firm that gives him advice. -/
  personalRecommendation : Bool
  financialWealth : NatCents
  /-- Director or employee of the manager, or proven experience in such funds. -/
  insiderOrExperienced : Bool
  deriving DecidableEq, Repr

/-- [RD:2012:1082 art. 73] «se comprometan a invertir como mínimo 100.000 euros, y declaren por escrito, en un documento distinto del contrato» [RD:2012:1082 art. 73] «no supere los 500.000 euros, la inversión sea como mínimo de 10.000 euros, y no represente a su vez más del 10 % de dicho patrimonio» -/
def mayBuyHedgeFund (b : HedgeBuyer) : Bool :=
  b.professional || b.insiderOrExperienced || (decide (euros 100000 ≤ b.commitment) && (b.riskPaperApart || b.mandateWithWarnings)) ||
    (b.personalRecommendation && (decide (euros 500000 < b.financialWealth) || (decide (euros 10000 ≤ b.commitment) && decide (10 * b.commitment ≤ b.financialWealth))))

/-- [RD:2012:1082 art. 73] «no supere en cinco veces el valor de su patrimonio» [RD:2012:1082 art. 73] «no podrán endeudarse» (those that lend). -/
def hedgeDebtLawful (debt capital : NatCents) (lends : Bool) : Bool := if lends then debt == 0 else decide (debt ≤ 5 * capital)

/-- Payment by a hedge fund: before twice the period of the value has passed since the value date, and before nine months from the notice (funds of hedge funds: six). First day too late. [RD:2012:1082 art. 73] «antes de que transcurra el doble del período de cálculo del valor liquidativo a contar desde la fecha a la que corresponda el valor liquidativo aplicable» «antes de expirar los nueve meses posteriores a la fecha en que se produjo el preaviso» [RD:2012:1082 art. 74] «antes de expirar los seis meses posteriores a la fecha en que se produjo el preaviso» -/
def hedgePayBefore (valueDate notice : Date) (valuePeriodMonths : Nat) (ofHedgeFunds : Bool) : Date :=
  let a := civilExpiry valueDate (.months (2 * valuePeriodMonths))
  let b := civilExpiry notice (.months (if ofHedgeFunds then 6 else 9))
  if a ≤ b then a else b

/-- Months between two values of a hedge fund. [RD:2012:1082 art. 73] «deberá calcularse, al menos, trimestralmente. No obstante, cuando así lo exijan las inversiones previstas, el valor liquidativo podrá ser calculado con una periodicidad no superior a la semestral» -/
def hedgeValuePeriodLawful (months : Nat) (investmentsRequireIt : Bool) : Bool := decide (months ≤ if investmentsRequireIt then 6 else 3)

/-! ## The depositary -/

/-- [L:2003:35 art. 58] «Cada institución tendrá un solo depositario. Ninguna entidad podrá ser simultáneamente gestora y depositaria de una misma institución, salvo en los supuestos normativos en que, con carácter excepcional, se admita esta posibilidad.» «El depositario deberá tener su domicilio social o, en su caso, una sucursal en España.»
    [L:2003:35 art. 68] «Ninguna entidad podrá ser depositaria de IIC gestionadas por una sociedad perteneciente a su mismo grupo, ni de sociedades de inversión en las que se dé la misma circunstancia, salvo que la IIC o, en su caso, la sociedad gestora disponga de un procedimiento específico que permita evitar conflictos de interés.» `procedure`: with no common directors, a direction independent of the depositary, other seats and offices (RD:2012:1082 art. 146). -/
def depositaryLawful (bankOrSecuritiesFirm seatOrBranchInSpain isTheManager sameGroup procedure : Bool) : Bool :=
  bankOrSecuritiesFirm && seatOrBranchInSpain && !isTheManager && (!sameGroup || procedure)

/-- What the holders lost. -/
inductive Loss where
  /-- A financial instrument in custody is lost, by the depositary or its delegate. -/
  | custodiedInstrument (externalEventUnavoidable : Finding)
  /-- Any other harm by a breach of its duties. -/
  | otherHarm (breach intentOrNegligence : Finding)
  deriving DecidableEq, Repr

/-- Liability of the depositary to the holders. Delegation does not end it. [L:2003:35 art. 62] «serán responsables frente a los partícipes o accionistas de todos los perjuicios que les causen por incumplimiento intencionado o por negligencia de sus obligaciones legales» «aún en el supuesto de que hayan confiado a un tercero el depósito» «El depositario no será responsable si puede probar que la pérdida se ha producido como resultado de un acontecimiento externo que escape al control razonable, cuyas consecuencias hubieran sido inevitables a pesar de todos los esfuerzos por evitarlas.»
    The burden is on the depositary: an unproved external event does not free it. Not modelled: a written transfer of the liability to the delegate (art. 62 bis). -/
def depositaryLiable : Loss → Option Bool
  | .custodiedInstrument event => some (!event.isEstablished)
  | .otherHarm breach fault => match breach, fault with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- Never an external event. [RD:2012:1082 art. 136] «no se considerarán cumplidos en caso de error contable, fallo operativo, fraude o inobservancia de las obligaciones de segregación por el depositario o un tercero en el que se haya delegado la custodia» -/
def externalEventExcluded (accountingError operationalFailure fraud noSegregation : Bool) : Bool := accountingError || operationalFailure || fraud || noSegregation

/-- When the manager must claim for the holders; each holder may claim directly. [RD:2012:1082 art. 136] «esta no estará obligada a hacer tal reclamación sino cuando lo soliciten los partícipes que representen, al menos, el 10 por ciento del patrimonio» -/
def managerMustClaim (askingShare : BasisPoints) : Bool := decide (1000 ≤ askingShare)

/-- Assets in custody used by the depositary for its own account: never in harmonised funds, in others only with leave given before. [RD:2012:1082 art. 130] «no podrán ser utilizados por cuenta propia por el depositario ni por ningún tercero en el que se haya delegado la función de custodia, sin el previo consentimiento de la IIC o de la sociedad gestora» -/
def ownUseOfAssetsLawful (harmonised priorConsent : Bool) : Bool := !harmonised && priorConsent

/-- FINDING: article 46.4 of the act obliges the manager to claim against the depositary without any quorum, while the decree frees it as long as holders of less than a tenth of the capital ask. [L:2003:35 art. 46] «La sociedad gestora está obligada a exigir al depositario responsabilidad en el ejercicio de sus funciones en nombre de los partícipes.» -/
theorem decree_narrows_duty_to_claim : managerMustClaim 999 = false ∧ managerMustClaim 1000 = true := by decide

/-! ## Fines -/

inductive Gravity where
  | light
  | grave
  | veryGrave
  deriving DecidableEq, Repr

/-- Lump fine of the institution or firm: bounds in cents, the ends included only for very grave breaches. [L:2003:35 art. 85] «A tanto alzado, de entre 5.000.000 y 6.000.000 de euros.» [L:2003:35 art. 86] «multa por importe superior a 300.000 euros e inferior a 5.000.000 de euros» [L:2003:35 art. 87] «multa por importe superior a 5.000 euros e inferior a 300.000 euros»
    Other measures at choice for very grave ones: twice to five times the gain, or 10 to 20 per cent of the turnover; for grave ones the lump sum only where the gain cannot be reckoned (else up to once the gain). -/
def lumpFineLawful (g : Gravity) (fine : NatCents) : Bool :=
  match g with
  | .veryGrave => decide (euros 5000000 ≤ fine) && decide (fine ≤ euros 6000000)
  | .grave => decide (euros 300000 < fine) && decide (fine < euros 5000000)
  | .light => decide (euros 5000 < fine) && decide (fine < euros 300000)

/-- [L:2003:35 art. 83] «Las infracciones muy graves y graves prescribirán a los cinco años y las leves a los dos años.» [L:2003:35 art. 90] «Las sanciones impuestas por faltas muy graves prescribirán a los tres años, las impuestas por faltas graves a los dos años y las impuestas por faltas leves al año.» -/
def Gravity.breachYears : Gravity → Nat
  | .light => 2
  | _ => 5
def Gravity.penaltyYears : Gravity → Nat
  | .light => 1
  | .grave => 2
  | .veryGrave => 3

/-- FINDING: exactly 300 000 euros is the fine of no breach: too much for a light one, too little for a grave one. -/
theorem no_fine_of_300000 (g : Gravity) : lumpFineLawful g (euros 300000) = false := by cases g <;> decide

/-! ## Related transactions -/

/-- [L:2003:35 art. 67] «se realiza en interés exclusivo de la IIC y a precios o en condiciones iguales o mejores que los de mercado» [L:2003:35 art. 67] «por una unidad independiente de la sociedad gestora» [L:2003:35 art. 67] «al menos una vez al trimestre» -/
def relatedTransactionLawful (exclusiveInterest marketTermsOrBetter confirmedByIndependentUnit disclosed boardToldQuarterly : Bool) : Bool :=
  exclusiveInterest && marketTermsOrBetter && confirmedByIndependentUnit && disclosed && boardToldQuarterly

/-! ## Theorems -/

/-- A fee on both bases is stricter on each than a fee on one alone. -/
theorem mixed_fee_stricter (f : ManagementFee) (h : f.withinCap = true) (hr : f.onResults ≠ 0) (hc : f.onCapital ≠ 0) :
    (ManagementFee.mk f.onCapital 0).withinCap = true ∧ (ManagementFee.mk 0 f.onResults).withinCap = true := by
  simp only [ManagementFee.withinCap, ManagementFee.withinCapOf, FeeRegime.managementCap, hr, hc, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨Nat.le_trans h.1 (by decide), Nat.le_trans h.2 (by decide)⟩

/-- A higher fee is never lawful where a lower one of the same basis is not. -/
theorem cap_monotone (a b : BasisPoints) (h : a ≤ b) (hb : (ManagementFee.mk b 0).withinCap = true) : (ManagementFee.mk a 0).withinCap = true := by
  simp only [ManagementFee.withinCap, ManagementFee.withinCapOf, FeeRegime.managementCap, ite_true, decide_eq_true_eq] at *
  exact Nat.le_trans h hb

/-- No separation right without a cost of leaving: who may leave free anyhow has none to claim. -/
theorem no_right_without_cost (c : Change) : separationRight c false = false := rfl

/-- Who loses the right by a replacement within the group loses the notice as well. -/
theorem no_notice_no_right (c : Change) (h : noticeThirtyDaysAhead c false = false) (hc : c ≠ .controlOfManagerOrDepositary) : separationRight c true = false := by
  simp only [noticeThirtyDaysAhead, separationRight, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at *
  exact h.resolve_right hc

/-- The advice route is closed to a person of modest wealth who puts in more than a tenth, and open from 100 000 euros on with the paper apart. -/
theorem advice_needs_tenth (b : HedgeBuyer) (hp : b.professional = false) (hi : b.insiderOrExperienced = false) (hc : b.commitment < euros 100000)
    (hw : b.financialWealth ≤ euros 500000) (ht : b.financialWealth < 10 * b.commitment) : mayBuyHedgeFund b = false := by
  have h1 : ¬ euros 100000 ≤ b.commitment := Nat.not_le.mpr hc
  have h2 : ¬ euros 500000 < b.financialWealth := Nat.not_lt.mpr hw
  have h3 : ¬ 10 * b.commitment ≤ b.financialWealth := Nat.not_le.mpr ht
  simp [mayBuyHedgeFund, hp, hi, h1, h2, h3]

/-- A client with less than 100 000 euros of financial wealth can never buy a hedge fund on advice: the least investment of 10 000 euros is then more than a tenth of it. The two conditions together hide a wealth threshold that the text does not name. -/
theorem hidden_wealth_threshold (b : HedgeBuyer) (hp : b.professional = false) (hi : b.insiderOrExperienced = false) (hc : b.commitment < euros 100000)
    (hw : b.financialWealth < euros 100000) : mayBuyHedgeFund b = false := by
  have h1 : ¬ euros 100000 ≤ b.commitment := Nat.not_le.mpr hc
  have h2 : ¬ euros 500000 < b.financialWealth := by unfold euros NatCents at *; omega
  have h3 : ¬ (euros 10000 ≤ b.commitment ∧ 10 * b.commitment ≤ b.financialWealth) := by unfold euros NatCents at *; omega
  simp only [mayBuyHedgeFund, hp, hi, h1, h2, decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Decidable.not_and_iff_not_or_not.mp h3)

/-! ## Worked cases -/

/-- 1.5 per cent of the capital and 9 of the results: too much; 1.35 and 9: lawful; 2.25 alone: lawful. -/
example : (ManagementFee.mk 150 900).withinCap = false ∧ (ManagementFee.mk 135 900).withinCap = true ∧ (ManagementFee.mk 225 0).withinCap = true := by decide

/-- Four issuers at 10 per cent and the rest at 5: lawful; five at 9 per cent: 45, not. -/
example : diversified (List.replicate 4 ⟨1000, .ordinary⟩ ++ List.replicate 12 ⟨500, .ordinary⟩) false = true ∧ diversified (List.replicate 5 ⟨900, .ordinary⟩ ++ List.replicate 11 ⟨500, .ordinary⟩) false = false := by decide

/-- An excess of 14 over a limit of 10 (40 per cent of the limit) that came with the market on 10 January 2027. -/
example : correctExcessBy ⟨2027, 1, 10⟩ 1000 1400 false = some (⟨2027, 4, 10⟩, ⟨2027, 7, 10⟩) ∧ correctExcessBy ⟨2027, 1, 10⟩ 1000 1100 true = none := by decide

/-- The letter on a higher fee sent on 1 March 2027: free exit until 31 March, change in force from 1 April. -/
example : leaveFreeUntil ⟨2027, 3, 1⟩ = ⟨2027, 3, 31⟩ ∧ changeMayEnterFrom ⟨2027, 3, 1⟩ = ⟨2027, 4, 1⟩ := by decide

/-- The same 1.5 per cent and 5 of the results: lawful in a property fund, not in a financial one; a hedge fund has no cap. -/
example : (ManagementFee.mk 150 500).withinCapOf .propertyFund = true ∧ (ManagementFee.mk 150 500).withinCapOf .financialFund = false ∧ (ManagementFee.mk 200 2000).withinCapOf .hedgeFund = true := by decide

/-- A new fund with 400 000 euros: lawful for six months. -/
example : capitalLawful .fund ⟨2027, 6, 1⟩ ⟨2027, 1, 1⟩ (euros 400000) = some true ∧ capitalLawful .fund ⟨2027, 7, 2⟩ ⟨2027, 1, 1⟩ (euros 400000) = some false := by decide

/-- Bonds in custody vanish by an operational failure of the sub-custodian: the depositary answers. -/
example : depositaryLiable (.custodiedInstrument .denied) = some true ∧ externalEventExcluded false true false false = true := by decide

end SpanishLaw.Business.InvestmentFunds
