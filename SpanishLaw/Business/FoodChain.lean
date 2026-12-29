import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Contracts in the food chain

Ley 12/2013: contracts between the businesses that produce, process and sell food: written form, price not below the cost of production, no sale to consumers below the price of purchase, forbidden practices, fines. Terms of payment (30 days for fresh and perishable food, 60 for the rest) are in `Civil/LatePayment.lean`.

COVERS L:2013:12 2, 5, 8, 9, 9-bis, 11, 11-bis, 12, 12-ter, 14-bis, 23-25
LEFT OUT L:2013:12 2: operators abroad; first sale of fish at auctions; deliveries of members under the statutes of their cooperative
LEFT OUT L:2013:12 5: other definitions; integration contracts
LEFT OUT L:2013:12 9: contents of the contract other than the price
LEFT OUT L:2013:12 24-bis: publication of sanctions
LEFT OUT L:2012:7 7: the rest of the limits on cash payments
LEFT OUT L:2013:12 23: deliveries of milk and to cooperatives; infringements that are only procedural
LEFT OUT L:2013:12 25: how fines are graded
LEFT OUT L:2013:12 da-5: milk, whose own rules go first on form, contents and deliveries to cooperatives; the rules on the price below hold for it too
LEFT OUT L:2013:12 da-7: bananas of the Canary Islands
-/

namespace SpanishLaw.Business.FoodChain

open SpanishLaw.Core

/-! ## Scope -/

inductive Operator where
  | primaryProducer | processor | distributor
  /-- Restaurants and the like, and lodging, with their turnover. -/
  | hospitality (turnover : NatCents)
  | lodging (turnover : NatCents)
  | carrier
  | consumer
  deriving DecidableEq, Repr

/-- [L:2013:12 art. 5] «excluyendo las actividades de transporte, y las empresas de hostelería y restauración con un volumen de facturación inferior a diez millones de euros, excluyéndose también las empresas en las actividades de servicios de alojamiento con un volumen de facturación inferior a 50 millones de euros» «Los consumidores finales no tendrán la condición de operadores de la cadena alimentaria.» -/
def Operator.inChain : Operator → Bool
  | .primaryProducer | .processor | .distributor => true
  | .hospitality t => decide (euros 10000000 ≤ t)
  | .lodging t => decide (euros 50000000 ≤ t)
  | .carrier | .consumer => false

/-- Both in the chain, and established in Spain (operators abroad are left out here). Deliveries that the statutes of a cooperative oblige its members to make are no commercial relations. [L:2013:12 art. 2] «es de aplicación a las relaciones comerciales que se produzcan entre los operadores establecidos en España que intervienen en la cadena alimentaria» -/
def governed (a b : Operator) : Bool := a.inChain && b.inChain

theorem village_restaurant_outside : governed .primaryProducer (.hospitality (euros 400000)) = false := by decide

/-! ## Written contract -/

/-- Whether a signed written contract is needed before the deliveries.
    [L:2013:12 art. 8] «Los contratos alimentarios deberán formalizarse por escrito firmándose por cada una de las partes que intervienen en ellos» «Dicha formalización deberá realizarse antes del inicio de las prestaciones que tengan su origen en los mismos» «No obstante, en las relaciones entre operadores de la cadena alimentaria cuando el pago del precio se realice al contado contra la entrega de los productos alimenticios, no será necesario suscribir un contrato alimentario»
    [L:2013:12 art. 2] «cuyo precio sea superior al importe fijado en el primer párrafo del artículo 7.1 de la Ley 7/2012» That amount is today: [L:2012:7 art. 7] «con un importe igual o superior a 1.000 euros». Members of a cooperative: [L:2013:12 art. 8] «No obstante, en el caso de que un socio entregue la producción a una cooperativa, o a otra entidad asociativa, será necesaria la formalización por escrito de un contrato alimentario individualizado, con los mismos elementos mínimos recogidos en el artículo 9, salvo que los estatutos o acuerdos de la cooperativa o de la entidad asociativa establezcan, antes de que se realice la entrega, el procedimiento de determinación del valor del producto entregado por sus socios y el calendario de
    liquidación» -/
def writtenContractNeeded (governed : Bool) (price : NatCents) (cashOnDelivery memberUnderStatutes : Bool) : Bool :=
  governed && decide (euros 1000 < price) && !cashOnDelivery && !memberUnderStatutes

/-- The contract is valid without writing. [L:2013:12 art. 8] «En ningún caso, el requisito de forma exigido lo es de existencia y validez del contrato.» -/
def validWithoutWriting : Bool := true

/-- FINDING: the threshold hangs on another act, that on cash payments. Each change of that amount changes the duty to write without a word here; and an exact 1,000 euros is a payment forbidden in cash but too small for the written contract. -/
theorem edge_of_thousand : writtenContractNeeded true (euros 1000) false false = false ∧ writtenContractNeeded true (euros 1000 + 1) false false = true := by decide

/-- Contracts with primary producers are registered by the buyer before the delivery. [L:2013:12 art. 11-bis] «El operador que compre a los productores primarios y las agrupaciones de éstos estará obligado a inscribir cada contrato alimentario que realice, y sus modificaciones, por los medios electrónicos que se dispongan reglamentariamente, antes de la entrega del producto objeto del contrato.» -/
def registrationNeeded (seller : Operator) (writtenContract : Bool) : Bool := decide (seller = .primaryProducer) && writtenContract

/-- Documents are kept four years. [L:2013:12 art. 11] «durante un período de cuatro años» Reading adopted: the text does not say from when; here from the end of the contract. -/
def keepUntil (contractEnded : Date) : Date := civilExpiry contractEnded (.years 4)

/-- Yearly negotiations end within three months. [L:2013:12 art. 9-bis] «no superiores a los tres meses desde su inicio» Until a renewal is agreed, at most two months after the end, the old contract goes on: «Durante este tiempo, seguirá vigente el contrato anterior» -/
def negotiationsUntil (started : Date) : Date := civilExpiry started (.months 3)
def renewalUntil (contractEnd : Date) : Date := civilExpiry contractEnd (.months 2)

/-! ## Prices -/

/-- Whether the price that a buyer pays is lawful. `cost`: what the seller really spent on the product, for a primary producer with his own labour and that of his family.
    [L:2013:12 art. 9] «El precio del contrato alimentario que tenga que percibir un productor primario o una agrupación de estos deberá ser, en todo caso, superior al total de costes asumidos por el productor o coste efectivo de producción» [L:2013:12 art. 12-ter] «cada operador de la misma deberá pagar al operador inmediatamente anterior un precio igual o superior al coste de producción de tal producto en que efectivamente haya incurrido o asumido dicho operador»
    Reading adopted: art. 9 belongs to the chapter that art. 2.4 opens only for transactions above the threshold of the written contract, for it speaks of the contracts of "this chapter"; art. 12 ter holds for all. -/
def priceOk (seller : Operator) (price cost : NatCents) : Bool := if seller = .primaryProducer ∧ euros 1000 < price then decide (cost < price) else decide (cost ≤ price)

/-- At cost exactly a farmer may not sell (above 1,000 euros), a dairy may. The clause is void and the farmer can claim damages: [L:2013:12 art. 9] «Serán nulas las cláusulas y estipulaciones que incumplan lo señalado en el artículo 9.1.c), por lo que sin perjuicio de las sanciones administrativas que procedan, el productor primario podrá exigir resarcimiento por daños y perjuicios en sede judicial.» -/
theorem at_cost (c : NatCents) (h : euros 1000 < c) : priceOk .primaryProducer c c = false ∧ priceOk .processor c c = true := by
  constructor
  · simp [priceOk, h]
  · simp [priceOk]

/-- Whether the clause on the price is void: too low for a primary producer, or tied to something that can be manipulated. [L:2013:12 art. 9] «Serán nulas las cláusulas y estipulaciones que incumplan lo señalado en el artículo 9.1.c)» For the other steps of the chain art. 12 ter has only the fine, and says nothing on the clause: `none`. -/
def priceClauseVoid (seller : Operator) (price cost : NatCents) (factorsOk : Bool) : Option Bool :=
  if euros 1000 < price ∧ (!factorsOk || (decide (seller = .primaryProducer) && decide (price ≤ cost))) = true then some true
  else if priceOk seller price cost then some false else none

/-- Whether food may be sold to consumers at this price. `purchase`: what the shop really paid.
    [L:2013:12 art. 12-ter] «los operadores que realicen la venta final de alimentos o productos alimenticios a consumidores no podrán aplicar ni ofertar un precio de venta al público inferior al precio real de adquisición del mismo» «No se reputarán como desleales las ventas con pérdidas al público de los alimentos o productos alimenticios perecederos que se encuentren en una fecha próxima a su inutilización siempre que se proporcione información clara de esta circunstancia a los
    consumidores.» «tendrá la consideración de venta desleal sin perjuicio de lo establecido en el artículo 14.1 de la Ley 7/1996» Joint offers and gifts do not get around it. -/
def retailPriceOk (price purchase : NatCents) (perishableNearItsDate clearlyTold : Bool) : Bool := decide (purchase ≤ price) || (perishableNearItsDate && clearlyTold)

/-- For food the loss itself is enough; there is no need to show that anybody was misled, as for other goods. -/
theorem food_below_cost_forbidden (price purchase : NatCents) (h : price < purchase) (told : Bool) : retailPriceOk price purchase false told = false := by
  simp [retailPriceOk, h]

/-- What the price may depend on. [L:2013:12 art. 9] «en función únicamente de factores objetivos, verificables, no manipulables y expresamente establecidos en el contrato» -/
def variablePriceOk (objective verifiable manipulable inContract : Bool) : Bool := objective && verifiable && !manipulable && inContract

/-! ## Forbidden practices -/

/-- Practices forbidden always, and those forbidden unless agreed before, clearly, in the contract. -/
inductive Practice where
  | latePayment
  /-- Cancelling an order of perishable food so many days before the delivery. -/
  | cancelsPerishable (daysBefore : Nat)
  | unilateralChange
  | paymentUnrelatedToSale
  /-- Spoilage or loss at the buyer's that is not the supplier's fault. -/
  | chargesSpoilage (supplierAtFault : Bool)
  | refusesWrittenConfirmation
  | unlawfulUseOfSecrets
  | retaliation
  | chargesComplaintHandling (supplierAtFault : Bool)
  | listingOrShelfFee
  | shareOfDiscounts (durationAndQuantityGivenBefore : Bool)
  | paymentForAdvertising | paymentForMarketing | paymentForShopStaff
  | returnsUnsoldWithoutPaying
  deriving DecidableEq, Repr

/-- [L:2013:12 art. 14-bis] «Quedan prohibidas las siguientes prácticas comerciales desleales» «dentro de los 30 días previos al momento señalado para su entrega por el vendedor» «sin que dicho deterioro o pérdida se deban a negligencia o culpa del proveedor» «Todo ello sin perjuicio del régimen específico para las operaciones entre mayorista y minorista» «Quedan igualmente prohibidas las siguientes prácticas comerciales, a menos que las partes hayan acordado previamente de manera clara y sin
    ambigüedad en el contrato alimentario» «a menos que, antes de una promoción iniciada, se especifique la duración de la misma y la cantidad prevista de los productos agrícolas y alimentarios que vayan a encargarse a precio con descuento en los términos pactados» [L:2013:12 art. 12] «Se prohíben las modificaciones de las condiciones contractuales establecidas en el contrato alimentario, salvo que se realicen de mutuo acuerdo de las partes» -/
def Practice.lawful (p : Practice) (clearlyAgreedBefore : Bool) : Bool :=
  match p with
  | .cancelsPerishable d => decide (30 < d)
  | .chargesSpoilage fault | .chargesComplaintHandling fault => fault
  | .listingOrShelfFee | .paymentForAdvertising | .paymentForMarketing | .paymentForShopStaff | .returnsUnsoldWithoutPaying => clearlyAgreedBefore
  | .shareOfDiscounts given => clearlyAgreedBefore && given
  | _ => false

/-- An agreement does not help with the practices of the first list. -/
theorem no_agreement_on_cancelling (d : Nat) (h : d ≤ 30) (a : Bool) : (Practice.cancelsPerishable d).lawful a = false := by
  simp only [Practice.lawful]; exact decide_eq_false (by omega)

/-- FINDING: the two lists of payments do not fit. (For the fine there is room: [L:2013:12 art. 23] «salvo en los supuestos previstos en esta ley»; the ban of art. 12 has no such words.) Art. 12 forbids every payment beyond the price except two kinds; art. 14 bis allows, if agreed, fees for shelf space, advertising and staff that art. 12 does not name.
    [L:2013:12 art. 12] «Se prohíben los pagos adicionales, sobre el precio pactado, salvo que se refieran al riesgo razonable de referenciación de un nuevo producto o a la financiación parcial de una promoción comercial de un producto reflejada en el precio unitario de venta al público y hayan sido pactados e incluidos expresamente en el correspondiente contrato formalizado por escrito» -/
def extraPaymentByArticle12 (newProductRisk sharedPromotion inWrittenContract : Bool) : Bool := (newProductRisk || sharedPromotion) && inWrittenContract
theorem staff_payment_between_two_articles : Practice.paymentForShopStaff.lawful true = true ∧ extraPaymentByArticle12 false false true = false := by decide

/-! ## Fines -/

inductive Gravity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

/-- Cancelling perishables: light up to thirty days before, serious within ten. [L:2013:12 art. 23] «Cancelar, por cualquiera de las partes, un pedido de productos agrícolas y alimentarios perecederos dentro de los 10 días previos al momento señalado para su entrega por el vendedor.» «sin perjuicio de las conductas que se incardinen en el apartado 2.m) de este artículo» -/
def cancellationGravity (daysBefore : Nat) : Option Gravity := if daysBefore ≤ 10 then some .serious else if daysBefore ≤ 30 then some .light else none

/-- A second light infringement within two years is serious: [L:2013:12 art. 23] «La segunda o ulterior infracción leve que suponga reincidencia con otra infracción leve cometida en el plazo de dos años». A second serious infringement within two years of the final decision on the first is very serious. [L:2013:12 art. 23] «la segunda o ulterior infracción grave que suponga reincidencia con otra infracción grave cometida en el plazo de dos años, contados desde la sanción por resolución firme en vía administrativa de la primera de ellas» -/
def Gravity.repeated (g : Gravity) (firstFinal second : Date) : Gravity :=
  if second ≤ civilExpiry firstFinal (.years 2) then (match g with | .light => .serious | _ => .verySerious) else g

/-- [L:2013:12 art. 24] «entre 250 euros y 3.000 euros» «entre 3.001 euros y 100.000 euros» «entre 100.001 y 1.000.000 euros» And never less than the gain: «el montante final de las sanciones pecuniarias impuestas no podrá ser inferior al beneficio económico obtenido por el infractor» -/
def fineRange : Gravity → NatCents × NatCents
  | .light => (euros 250, euros 3000) | .serious => (euros 3001, euros 100000) | .verySerious => (euros 100001, euros 1000000)

def finalFine (set gain : NatCents) : NatCents := max set gain

/-- Ceiling by the gross income of the year before; `none` for light infringements. [L:2013:12 art. 25] «éstas no superarán un importe equivalente al 5 o al 10 por 100 de los ingresos brutos del operador sancionado en el año anterior, según se trate, respectivamente, de infracciones graves o muy graves, y siempre que se respete el mínimo legal establecido para
    cada caso» How it goes together with a gain above it the act does not say. -/
def incomeCeiling (g : Gravity) (grossIncome : NatCents) : Option NatCents :=
  match g with
  | .light => none
  | .serious => some (max (fineRange .serious).1 (grossIncome * 5 / 100))
  | .verySerious => some (max (fineRange .verySerious).1 (grossIncome * 10 / 100))

theorem ceiling_example : incomeCeiling .serious (euros 200000) = some (euros 10000) ∧ incomeCeiling .serious (euros 20000) = some (euros 3001) := by decide

/-- [L:2013:12 art. 23] «Las infracciones muy graves prescribirán a los cinco años, las graves a los tres años y las leves al año.» For the form of contracts the time runs from the end of the performances. -/
def limitationYears : Gravity → Nat
  | .verySerious => 5 | .serious => 3 | .light => 1

theorem cancellation_example : cancellationGravity 10 = some .serious ∧ cancellationGravity 11 = some .light ∧ cancellationGravity 31 = none := by decide

/-- The buyer is presumed to have broken the rules on the written contract. [L:2013:12 art. 23] «Se presume, salvo prueba en contrario, que el comprador es autor de las infracciones tipificadas» -/
def presumedAuthorIsBuyer : Bool := true

end SpanishLaw.Business.FoodChain
