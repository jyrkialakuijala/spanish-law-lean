import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Retail trade and franchising

Ley 7/1996 on retail trade: duty to sell, sales at a loss, price reductions, sales, clearance, gifts, joint offers, auctions, multi-level selling, fines; and what a franchisor (*franquiciador*) must hand over before the contract. Payment to suppliers under art. 17 is in `Civil/LatePayment.lean`.
Opening hours are in another act and in the laws of the Autonomous Communities, which add to all of this.

COVERS L:1996:7 1, 6, 8-9, 11-14, 18-28, 29, 30-35, 49-52, 56-62, 64-66, 67, 68, 70
COVERS L:1996:7 da-6
COVERS RD:2010:201 2-4
LEFT OUT L:1996:7 1, df-unica: laws of the Autonomous Communities; the articles that the final provision does not reserve to the State hold only where these have no rule of their own
LEFT OUT L:1996:7 6: who decides on a permit for a shop
LEFT OUT L:1996:7 8: shops of banks
LEFT OUT L:1996:7 11: form where the codes or special laws ask for one; receipt
LEFT OUT L:1996:7 12: commercial guarantee, by reference to the consumer code
LEFT OUT L:1996:7 13: prices fixed by the Government
LEFT OUT L:1996:7 19, 21: information in advertisements, separation of reduced goods
LEFT OUT L:1996:7 23: pyramid schemes, by reference to the act on unfair competition
LEFT OUT L:1996:7 32: gifts by lottery
LEFT OUT L:1996:7 49, 50, 52: vending machines: technical rules, notices, liability of the owner of the premises
LEFT OUT L:1996:7 56, 57, 58, 60: relation of auctioneer and owner, form; judicial and administrative auctions
LEFT OUT L:1996:7 61: protection of the buyer against the former owner, by reference to the Commercial Code
LEFT OUT L:1996:7 18: several promotions at once in one shop
LEFT OUT L:1996:7 59: loss of the deposit by a winner who does not pay
LEFT OUT L:1996:7 67: that repetition is about infringements of the same kind within one year, held by final decisions
LEFT OUT L:1996:7 64, 65, 66: the lists of infringements; only selling at a loss, false reductions and the threshold
LEFT OUT L:1996:7 68: loss of the goods, closing
LEFT OUT RD:2010:201 2: powers of supervision, master franchise
LEFT OUT RD:2010:201 3: the list of information in detail
-/

namespace SpanishLaw.Business.Retail

open SpanishLaw.Core

/-! ## Shop and customer -/

/-- [L:1996:7 art. 1] «aquella actividad desarrollada profesionalmente con ánimo de lucro consistente en ofertar la venta de cualquier clase de artículos a los destinatarios finales de los mismos, utilizando o no un establecimiento» -/
def isRetail (professional forProfit toFinalUsers : Bool) : Bool := professional && forProfit && toFinalUsers

/-- Opening a shop is free as a rule. [L:1996:7 art. 6] «Con carácter general, la apertura, traslado o ampliación de establecimientos comerciales no estará sujeta a régimen de autorización.» «No obstante lo anterior, la apertura, traslado o ampliación de establecimientos comerciales podrá quedar sometida a una única autorización que se concederá por tiempo indefinido cuando las instalaciones o infraestructuras
    físicas necesarias para el ejercicio de la actividad sean susceptibles de generar daños sobre el medio ambiente, el entorno urbano y el patrimonio histórico-artístico, y estas razones no puedan salvaguardarse mediante la presentación de una declaración responsable o de una comunicación previa.» Economic need is never a condition: «En ningún caso, podrán establecerse requisitos de naturaleza económica» -/
def permitMayBeRequired (riskToEnvironmentTownOrHeritage declarationWouldDo : Bool) : Bool := riskToEnvironmentTownOrHeritage && !declarationWouldDo

/-- Silence on the application: three months. [L:1996:7 art. 6] «deberán resolverse y notificarse al interesado en un plazo máximo de tres meses, transcurrido el cual, se entenderá estimada la solicitud por silencio administrativo» -/
def permitBySilence (applied today : Date) (answered : Bool) : Bool := !answered && decide (civilExpiry applied (.months 3) < today)

/-- Whether the shop must sell a displayed article. [L:1996:7 art. 9] «constituye a su titular en la obligación de proceder a su venta a favor de los demandantes que cumplan las condiciones de adquisición» «Quedan exceptuados de esta obligación los objetos sobre los que se advierta, expresamente, que no se encuentran a la venta o que, claramente, formen parte de la instalación o decorado.» -/
def mustSell (displayedOrOffered markedNotForSale partOfDecoration meetsConditions : Bool) : Bool := displayedOrOffered && !markedNotForSale && !partOfDecoration && meetsConditions

/-- Whether the quantity for each buyer may be limited. [L:1996:7 art. 9] «Los comerciantes no podrán limitar la cantidad de artículos que pueden ser adquiridos por cada comprador ni establecer precios más elevados o suprimir reducciones o incentivos para las compras que superen un determinado volumen.» «Excepcionalmente, cuando existan circunstancias extraordinarias o de fuerza mayor que lo justifiquen, los establecimientos
    comerciales podrán suspender con carácter temporal la prohibición» -/
def mayLimitQuantity (extraordinary temporary proportionate : Bool) : Bool := extraordinary && temporary && proportionate

/-- A higher price for larger quantities stays forbidden even then: the exception names only the limit on the quantity. -/
def mayChargeMoreForVolume (_extraordinary : Bool) : Bool := false

/-- FINDING: two acts on the same duty. Spare parts for durable goods: [L:1996:7 art. 12] «durante un plazo mínimo de cinco años a contar desde la fecha en que el producto deje de fabricarse»; [RDLEG:2007:1 art. 127-bis] «durante el plazo mínimo de diez años a partir de la fecha en que el bien deje de fabricarse». Goods handed in for repair:
    [L:1996:7 art. 12] «prescribirá a los tres años a partir del momento de la entrega», [RDLEG:2007:1 art. 127-bis] «prescribirá un año después del momento de la entrega». The first pair favours the consumer in the newer act, the second in the older one, which was never adapted. Years: (spare parts, repair). -/
def retailActYears : Nat × Nat := (5, 3)
def consumerCodeYears : Nat × Nat := (10, 1)
theorem two_acts_disagree : retailActYears.1 < consumerCodeYears.1 ∧ consumerCodeYears.2 < retailActYears.2 := by decide

/-! ## Selling at a loss -/

/-- What an article cost the shop, for one unit and without indirect taxes. -/
structure Cost where
  /-- Purchase price on the invoice less the share of the discounts shown there. -/
  invoice : NatCents
  /-- What it would cost to buy it today. -/
  replacement : NatCents
  /-- Cost of production if the shop made it itself. -/
  ownProduction : Option NatCents
  /-- Indirect taxes, in basis points. -/
  taxBps : BasisPoints
  deriving DecidableEq, Repr

/-- The price below which there is a loss, with tax. [L:1996:7 art. 14] «cuando el precio aplicado a un producto sea inferior al de adquisición según factura, deducida la parte proporcional de los descuentos que figuren en la misma, o al de reposición si éste fuese inferior a aquél o al coste efectivo de producción si el artículo hubiese sido fabricado por el propio comerciante, incrementados en las cuotas de los
    impuestos indirectos que graven la operación» -/
def Cost.floor (c : Cost) : NatCents := let b := c.ownProduction.getD (min c.invoice c.replacement); b + b * c.taxBps / 10000

def Cost.atLoss (c : Cost) (price : NatCents) : Bool := decide (price < c.floor)

/-- What makes a sale at a loss unfair; each is a question for the authority or the court. -/
structure Unfairness where
  /-- Can mislead consumers on the prices of other products of the shop. -/
  misleadsOnOtherPrices : Finding
  /-- Discredits a product or the shop of another. -/
  discreditsProductOrShop : Finding
  /-- Part of a strategy to eliminate a competitor. -/
  eliminatesCompetitor : Finding
  /-- Part of a practice with false information on the price or an advantage, which led consumers to buy. -/
  falseInformation : Finding
  deriving DecidableEq, Repr

def Unfairness.any (u : Unfairness) : Option Bool :=
  let fs := [u.misleadsOnOtherPrices, u.discreditsProductOrShop, u.eliminatesCompetitor, u.falseInformation]
  if fs.any (·.isEstablished) then some true else if fs.all (· = .denied) then some false else none

/-- Whether the sale is forbidden. [L:1996:7 art. 14] «No obstante lo dispuesto en el artículo anterior, no se podrán realizar ventas al público con pérdida si éstas se reputan desleales. Las ventas con pérdida se reputarán desleales en los siguientes casos» Food is under a stricter rule, see `FoodChain.lean`. Wholesalers and buying centres are bound as well: [L:1996:7 art. da-6] «a las entidades de cualquier naturaleza jurídica, que se dediquen al
    comercio mayorista» -/
def forbiddenAtLoss (c : Cost) (price : NatCents) (u : Unfairness) : Option Bool := if c.atLoss price then u.any else some false

/-- Selling below cost alone is not forbidden. -/
theorem loss_alone_is_allowed (c : Cost) (p : NatCents) : forbiddenAtLoss c p ⟨.denied, .denied, .denied, .denied⟩ = some false := by
  unfold forbiddenAtLoss; split <;> rfl

/-- Bought at 100 euros, today to be had at 80, 21 % tax: the floor is 96.80 euros. -/
theorem floor_example : Cost.floor ⟨euros 100, euros 80, none, 2100⟩ = 9680 ∧ Cost.atLoss ⟨euros 100, euros 80, none, 2100⟩ 9680 = false := by decide

/-- Last day to object to an invoice. [L:1996:7 art. 14] «en el plazo de los 25 días siguientes a su remisión» -/
def invoiceObjectionUntil (sent : Date) : Date := civilExpiry sent (.days 25)

/-! ## Price reductions and promotions -/

/-- The earlier price that must be shown: the lowest price for the same article in the thirty days before. `none` for an article offered for the first time. The list leaves out prices lowered to avoid waste of food near its date.
    [L:1996:7 art. 20] «Se entenderá por precio anterior el menor que hubiese sido aplicado sobre productos idénticos en los treinta días precedentes.» «salvo en el supuesto de que se trate de artículos puestos a la venta por primera vez» «con la finalidad de reducir el desperdicio alimentario» -/
def earlierPrice : List NatCents → Option NatCents
  | [] => none
  | p :: ps => some (ps.foldl min p)

/-- Whether an announced earlier price is honest. -/
def referenceOk (shown : NatCents) (last30Days : List NatCents) : Bool := match earlierPrice last30Days with | some p => decide (shown ≤ p) | none => true

private theorem foldl_min_le (ps : List NatCents) : ∀ p, ps.foldl min p ≤ p ∧ ∀ q ∈ ps, ps.foldl min p ≤ q := by
  induction ps with
  | nil => intro p; exact ⟨Nat.le_refl _, fun q h => by cases h⟩
  | cons a t ih =>
    intro p
    have h := ih (min p a)
    refine ⟨Nat.le_trans h.1 (Nat.min_le_left _ _), fun q hq => ?_⟩
    cases hq with
    | head => exact Nat.le_trans h.1 (Nat.min_le_right _ _)
    | tail _ m => exact h.2 q m

/-- An honest earlier price is not above any price asked in the thirty days. -/
theorem reference_below_all (shown q : NatCents) (ps : List NatCents) (h : referenceOk shown ps = true) (hq : q ∈ ps) : shown ≤ q := by
  cases ps with
  | nil => cases hq
  | cons p t =>
    have k : shown ≤ t.foldl min p := by simpa [referenceOk, earlierPrice] using h
    have f := foldl_min_le t p
    cases hq with
    | head => exact Nat.le_trans k f.1
    | tail _ m => exact Nat.le_trans k (f.2 q m)

/-- Raising the price for a week before the sale does not help: 100, then 130, "now 90 instead of 130" is unlawful. -/
theorem raise_before_sale : referenceOk (euros 130) [euros 100, euros 130] = false ∧ referenceOk (euros 100) [euros 100, euros 130] = true := by decide

inductive Promotion where
  /-- *Rebajas*: goods sold before at the ordinary price in the same shop. -/
  | sales (soldBeforeAtOrdinaryPrice damaged boughtForTheSale : Bool)
  /-- *Saldos*: goods whose value has manifestly fallen by wear, damage, disuse or age. -/
  | remnants (valueManifestlyReduced onlySurplus priceReallyLower riskOrDeceit : Bool)
  /-- *Liquidación*: to clear stock for one of the causes of the act. -/
  | clearance (causeOfAct fromStock causeStated : Bool)
  deriving DecidableEq, Repr

/-- Whether the name may be used. The Constitutional Court (judgment 18/2016) annulled paragraph 1 of art. 26 and paragraph 2 of art. 27, both on the quality of reduced goods and goods in promotion; neither is used here. [L:1996:7 art. 18] «Las denominaciones antes señaladas únicamente podrán emplearse para anunciar las ventas que se ajusten a la regulación respectivamente establecida en la presente Ley» [L:1996:7 art. 24] «No cabe calificar como venta en rebajas la de aquellos productos no puestos a la venta en condiciones de precio ordinario con anterioridad, así como la de los productos deteriorados o adquiridos con
    objeto de ser vendidos a precio inferior al ordinario.» [L:1996:7 art. 26] «Especialmente, queda prohibido ofertar, como rebajados, artículos deteriorados.» [L:1996:7 art. 28] «sin que un producto tenga esta consideración por el solo hecho de ser un excedente de producción o de temporada» «aquellos productos cuya venta bajo tal régimen implique riesgo o engaño para el comprador» [L:1996:7 art. 30] «Cesación total o parcial de la actividad de comercio.» «Cambio de local o realización de obras de importancia en el mismo.»
    «Los anuncios de las ventas en liquidación deberán indicar la causa de ésta.» When and how long sales are held is free: [L:1996:7 art. 25] «La duración de cada periodo de rebajas será decidida libremente por cada comerciante.» -/
def Promotion.nameAllowed : Promotion → Bool
  | .sales before damaged bought => before && !damaged && !bought
  | .remnants reduced onlySurplus lower risk => reduced && !onlySurplus && lower && !risk
  | .clearance cause stock stated => cause && stock && stated

/-- How remnants are announced. [L:1996:7 art. 29] «Las ventas de saldos deberán anunciarse necesariamente con esta denominación o con la de «venta de restos».» «Cuando se trate de artículos deteriorados o defectuosos, deberá constar tal circunstancia de manera precisa y ostensible.» -/
def remnantsAnnouncedOk (namedAsSuch damagedOrDefective defectShownClearly : Bool) : Bool := namedAsSuch && (!damagedOrDefective || defectShownClearly)

/-- Last day of a clearance, and the first on which a similar one may begin in the same shop. [L:1996:7 art. 31] «La duración máxima de la venta en liquidación será de un año.» «en el curso de los tres años siguientes, excepto cuando esta última tenga lugar en ejecución de decisión judicial o administrativa, por cesación total de la actividad o por causa de fuerza mayor» It is about similar products. Reading adopted: the three years run from the end of the earlier clearance. -/
def clearanceUntil (start : Date) : Date := civilExpiry start (.years 1)
def newClearanceAllowed (lastEnded start : Date) (courtOrClosureOrForceMajeure : Bool) : Bool := courtOrClosureOrForceMajeure || decide (civilExpiry lastEnded (.years 3) < start)

theorem clearance_example : newClearanceAllowed ⟨2024, 1, 31⟩ ⟨2027, 1, 31⟩ false = false ∧ newClearanceAllowed ⟨2024, 1, 31⟩ ⟨2027, 2, 1⟩ false = true := by decide

/-- A promotion may be announced as a general one only if it covers half of the articles. [L:1996:7 art. 19] «Cuando las ofertas especiales no comprendan, al menos, la mitad de los artículos puestos a la venta, la práctica de promoción de que se trate no se podrá anunciar como una medida general» -/
def mayAnnounceGenerally (reduced all : Nat) : Bool := decide (all ≤ 2 * reduced)

/-- Last day to hand over a promised gift; the Autonomous Community may set less. [L:1996:7 art. 33] «sin que pueda exceder de tres meses, a contar desde el momento en que el comprador reúna los requisitos exigidos» Offers printed on packages can be claimed «como mínimo, durante los tres meses siguientes a la fecha de caducidad de la promoción» -/
def giftDue (qualified : Date) : Date := civilExpiry qualified (.months 3)

/-- Whether articles may be offered only together. [L:1996:7 art. 34] «Queda prohibido ofrecer conjuntamente y como una unidad de contratación dos o más clases o unidades de artículos excepto en los casos siguientes» «Cuando exista una relación funcional entre los artículos ofertados.» «Cuando se ofrezca, simultáneamente, la posibilidad de adquirir los artículos por separado y a su precio habitual.» The rule holds for promotions too (paragraph 2 of art. 27 was annulled, judgment 18/2016, and is not used): [L:1996:7 art. 27] «Será de aplicación a las
    ventas de promoción lo dispuesto en los artículos 33 y 34 de la presente Ley.» -/
def jointOfferAllowed (functionalRelation usualMinimumQuantity alsoSeparately giftOrAestheticSet : Bool) : Bool := functionalRelation || usualMinimumQuantity || alsoSeparately || giftOrAestheticSet

/-- Calling oneself manufacturer or wholesaler. [L:1996:7 art. 35] «Queda prohibido que, en la oferta al público de mercancías de cualquier clase, se invoque por el vendedor su condición de fabricante o mayorista, a menos que reúna las circunstancias siguientes» «fabrique realmente la totalidad de los productos puestos a la venta y, en el segundo, realice sus operaciones de venta fundamentalmente a comerciantes minoristas» «Que los precios ofertados sean los mismos que aplica a otros comerciantes» -/
def mayClaimDirectSale (reallySo samePricesAsToTraders : Bool) : Bool := reallySo && samePricesAsToTraders

/-! ## Multi-level selling, machines, auctions -/

/-- Whether an organization of distributors is lawful. [L:1996:7 art. 22] «Exista la obligación de realizar una compra mínima de los productos distribuidos por parte de los nuevos vendedores, sin pacto de recompra en las mismas condiciones.» «No se garantice adecuadamente que los distribuidores cuenten con la oportuna contratación laboral o cumplan con los requisitos que vienen exigidos legalmente para el desarrollo de una actividad comercial.» «En ningún caso el fabricante o mayorista
    titular de la red podrá condicionar el acceso a la misma al abono de una cuota o canon de entrada que no sea equivalente a los productos y material promocional, informativo o formativo entregados a un precio similar al de otros homólogos existentes en el mercado» -/
def multilevelLawful (unfairActToConsumers distributorsInOrder minimumPurchase buyBack entryFeeAboveValue : Bool) : Bool :=
  !unfairActToConsumers && distributorsInOrder && (!minimumPurchase || buyBack) && !entryFeeAboveValue

/-- A machine that gives nothing gives the money back. [L:1996:7 art. 51] «Todas las máquinas de venta deberán permitir la recuperación automática del importe introducido en el caso de no facilitarse el artículo solicitado.» -/
def machineReturns (inserted : NatCents) (delivered : Bool) : NatCents := if delivered then 0 else inserted

/-- Highest deposit of bidders and last day to give it back to those who did not win. [L:1996:7 art. 59] «Unicamente podrá exigirse la constitución de fianza a los licitadores, cuando expresamente se haya consignado esta condición en los anuncios de la subasta. En ningún caso, el importe de las fianzas podrá ser superior al 5 por 100 del precio de salida» «dentro del plazo máximo de tres días a contar desde la finalización del acto» -/
def auctionDeposit (startingPrice : NatCents) (announced : Bool) : NatCents := if announced then applyBpsFloor startingPrice 500 else 0
def depositBackBy (auction : Date) : Date := civilExpiry auction (.days 3)

/-- The auctioneer answers with the owner for defects if he broke his duties to inform. [L:1996:7 art. 61] «responderá solidariamente con el titular del bien subastado por la falta de conformidad de éste con el anuncio de la subasta, así como por los vicios o defectos ocultos de la cosa vendida, cuando hubiese incumplido las obligaciones de información» A work offered with the name of an artist counts as his:
    [L:1996:7 art. 58] «se considerará que se vende como original de dicho autor, a menos que consten con claridad las oportunas advertencias» -/
def auctioneerAnswers (brokeDutyToInform : Bool) : Bool := brokeDutyToInform
def soldAsOriginal (withNameOrSignature clearWarning : Bool) : Bool := withNameOrSignature && !clearWarning

/-! ## Fines -/

inductive Gravity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

/-- [L:1996:7 art. 66] «Que el volumen de la facturación realizada o el precio de los artículos ofertados a que se refiere la infracción sea superior a 100.000.000 de pesetas.» or repetition. A light infringement becomes serious only the fourth time: [L:1996:7 art. 67] «la reincidencia en infracciones leves sólo determinará que una infracción de este tipo sea calificada como grave cuando se incurra en el cuarto supuesto sancionable» `repeated`: a serious infringement repeated within a year as final decisions held. 100,000,000 pesetas are 601,012.10 euros (166.386 pesetas for a euro). -/
def Gravity.raised (g : Gravity) (volume : NatCents) (repeated fourthLight : Bool) : Gravity :=
  match g with
  | .serious => if 60101210 < volume ∨ repeated = true then .verySerious else .serious
  | .light => if fourthLight then .serious else .light
  | .verySerious => .verySerious

/-- [L:1996:7 art. 68] «multa de 30.000 euros hasta 900.000 euros» «multa de 6.000 euros a 30.000 euros» «multa de hasta 6.000 euros» Unfair selling at a loss is serious: [L:1996:7 art. 65] «Realizar ventas con pérdida que sean desleales en los supuestos del artículo 14.1.»; reduced goods without the earlier price light: [L:1996:7 art. 64] «No hacer figurar en los artículos rebajados los precios habituales de los mismos.» In letter h of art. 64 the Constitutional Court (judgment 97/2009) annulled the words that also punished breaches of the rules made under the act: only breaches of the act itself count. -/
def fineRange : Gravity → NatCents × NatCents
  | .verySerious => (euros 30000, euros 900000) | .serious => (euros 6000, euros 30000) | .light => (0, euros 6000)

/-- [L:1996:7 art. 70] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses.» -/
def limitationMonths : Gravity → Nat
  | .verySerious => 36 | .serious => 24 | .light => 6

theorem fines_rise (g : Gravity) (v : NatCents) (r f : Bool) : (fineRange g).2 ≤ (fineRange (g.raised v r f)).2 := by
  cases g <;> simp only [Gravity.raised] <;> (try split) <;> decide

/-! ## Franchising -/

/-- What makes a contract a franchise. [RD:2010:201 art. 2] «sobre un negocio o actividad mercantil que el primero venga desarrollando anteriormente con suficiente experiencia y éxito» «El uso de una denominación o rótulo común u otros derechos de propiedad intelectual o industrial y una presentación uniforme de los locales o medios de transporte objeto del contrato.» «La comunicación por el franquiciador al franquiciado de unos conocimientos técnicos o un saber hacer, que deberá ser propio, sustancial y singular» «una asistencia comercial, técnica o ambas durante la vigencia del acuerdo» Exclusive
    distribution alone, a trade mark licence or the use of a shop sign are not one: «No tendrá necesariamente la consideración de franquicia, el contrato de concesión mercantil o de distribución en exclusiva» -/
def isFranchise (provenBusiness commonNameAndPresentation knowHow continuingAssistance payment : Bool) : Bool := provenBusiness && commonNameAndPresentation && knowHow && continuingAssistance && payment

/-- Whether the information came in time: the first of signature (of a preliminary contract too) and payment counts. `handedOver`: day of the written information; `none` if never. Day of the delivery not counted.
    [L:1996:7 art. 62] «Con una antelación mínima de 20 días a la firma de cualquier contrato o precontrato de franquicia o entrega por parte del futuro franquiciado al franquiciador de cualquier pago» [RD:2010:201 art. 3] «Con una antelación mínima de veinte días hábiles a la firma del contrato o precontrato de franquicia» Working days are counted as in administrative law (reading adopted: the decree does not define them). -/
def disclosedInTime (p : Place) (handedOver : Option Date) (firstSignatureOrPayment : Date) : Bool :=
  match handedOver with
  | none => false
  | some d => decide (adminDaysExpiry p d 20 ≤ firstSignatureOrPayment)

/-- FINDING: the act says twenty days, the decree made under it twenty working days, for the same duty; who keeps the longer term keeps both. Information of 1 December 2026: by the act the contract may be signed from 21 December, by the decree not before the 31st (the 8th and the 25th are holidays). -/
theorem days_or_working_days : civilExpiry ⟨2026, 12, 1⟩ (.days 20) = ⟨2026, 12, 21⟩ ∧ disclosedInTime .plain (some ⟨2026, 12, 1⟩) ⟨2026, 12, 30⟩ = false ∧ disclosedInTime .plain (some ⟨2026, 12, 1⟩) ⟨2026, 12, 31⟩ = true := by decide

/-- Forecasts of turnover are not a duty, but if given they must rest on experience or studies. [RD:2010:201 art. 3] «éstas deberán estar basadas en experiencias o estudios, que estén suficientemente fundamentados» He can be bound to secrecy: [RD:2010:201 art. 4] «El franquiciador podrá exigir al potencial franquiciado un deber de confidencialidad de toda la información precontractual» What follows for the contract when the information is missing neither text says: `none`. -/
def forecastOk (forecastMade founded : Bool) : Bool := !forecastMade || founded
def contractAfterMissingDisclosure : Option Bool := none

end SpanishLaw.Business.Retail
