import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Sale and exchange

Price, risk, earnest money, who may not buy, delivery, land sold by measure, eviction, hidden defects, animals, payment and
resolution for non-payment, exchange. The sale between traders is in `CommercialSale.lean`, the right to buy back in `Repurchase.lean`,
the sale of claims in `Claims.lean`, the double sale in `RealEstate.lean`. A consumer who buys goods from a business has the rights
of RDLEG:2007:1 besides: see `mayCumulate`.

COVERS CC 1445-1472
COVERS CC 1474-1505
COVERS CC 1538-1541
LEFT OUT CC 1124: rights of third persons who acquired the thing before the contract ended
LEFT OUT CC 1538: definition of the exchange
LEFT OUT RDLEG:2007:1 114: only the exclusion of live animals matters here
LEFT OUT CC 1445, 1450, 1461, 1474: definition of the sale, its conclusion by consent and the list of the seller's duties, which the later articles regulate
LEFT OUT CC 1451: the promise to sell binds like a contract; what happens when it cannot be kept is left to the general rules
LEFT OUT CC 1453: sale on trial, only a presumption of a condition precedent
LEFT OUT CC 1456: compulsory purchase, for which it refers to special laws
LEFT OUT CC 1457: capacity, for which it refers to the general rules
LEFT OUT CC 1463, 1464: which acts count as delivery of movables and rights
LEFT OUT CC 1482: how the claim is notified to the seller and how the time for the answer stops; procedure
LEFT OUT CC 1498: state in which the animal goes back
LEFT OUT CC 1502: suspension of payment is modelled; what counts as well-founded fear is assessed by the court
LEFT OUT CC 1541: exchange follows the rules on sale in the rest
-/

namespace SpanishLaw.Civil.Sale

open SpanishLaw.Core

/-! ## Price -/

/-- How the contract fixes the price. -/
inductive PriceTerm where
  /-- A sum, or a reference to another certain thing or to the price of a given day and market. -/
  | certain
  /-- Left to a named third person; the sum that he set, `none` while or if he does not set it. -/
  | byThird (set : Option NatCents)
  /-- Left to the seller or to the buyer. -/
  | byParty
  /-- Nothing that makes it certain. -/
  | absent
  deriving DecidableEq, Repr

/-- Whether there is a certain price. [CC art. 1445] «un precio cierto, en dinero o signo que lo represente»
    [CC art. 1447] «Para que el precio se tenga por cierto bastará que lo sea con referencia a otra cosa cierta, o que se deje su
    señalamiento al arbitrio de persona determinada. Si ésta no pudiere o no quisiere señalarlo, quedará ineficaz el contrato.»
    [CC art. 1448] «cuando se señale el que la cosa vendida tuviera en determinado día, bolsa o mercado, o se fije un tanto mayor o menor que
    el precio del día, bolsa o mercado, con tal que sea cierto»
    [CC art. 1449] «El señalamiento del precio no podrá nunca dejarse al arbitrio de uno de los contratantes.» -/
def PriceTerm.isCertain : PriceTerm → Bool
  | .certain => true
  | .byThird s => s.isSome
  | .byParty => false
  | .absent => false

/-- A third person can fix the price and a party cannot, whatever the sum would be. -/
theorem only_a_third_may_fix_it (p : NatCents) :
    (PriceTerm.byThird (some p)).isCertain = true ∧ PriceTerm.byParty.isCertain = false := ⟨rfl, rfl⟩

inductive Kind where
  | sale | exchange
  deriving DecidableEq, Repr

/-- [CC art. 1446] «Si el precio de la venta consistiera parte en dinero y parte en otra cosa, se calificará el contrato por la intención
    manifiesta de los contratantes. No constando ésta, se tendrá por permuta, si el valor de la cosa dada en parte del precio excede al
    del dinero o su equivalente; y por venta en el caso contrario.» -/
def classify (intention : Option Kind) (money thing : NatCents) : Kind :=
  intention.getD (if money < thing then .exchange else .sale)

/-- With equal parts and no declared intention it is a sale; one cent more in kind makes it an exchange. -/
theorem equal_parts_make_a_sale (m : NatCents) :
    classify none m m = .sale ∧ classify none m (m + 1) = .exchange := by
  simp [classify]

/-! ## Risk between contract and delivery -/

structure Risk where
  /-- A fungible thing sold at a price by weight, number or measure. -/
  byMeasure : Bool
  weighed : Bool
  buyerInDefault : Bool
  sellerInDefault : Bool
  /-- The seller has promised the same thing to two or more different persons. -/
  promisedTwice : Bool
  /-- The loss is due to the seller's fault. -/
  sellerAtFault : Bool
  deriving DecidableEq, Repr

/-- Whether a loss after the contract and before delivery falls on the buyer.
    [CC art. 1452] «El daño o provecho de la cosa vendida, después de perfeccionado el contrato, se regulará por lo dispuesto en los
    artículos 1.096 y 1.182.» «Si las cosas fungibles se vendieren por un precio fijado con relación al peso, número o medida, no se
    imputará el riesgo al comprador hasta que se hayan pesado, contado o medido, a no ser que éste se haya constituido en mora.»
    [CC art. 1182] «Quedará extinguida la obligación que consista en entregar una cosa determinada cuando ésta se perdiere o destruyere sin
    culpa del deudor y antes de haberse éste constituido en mora.»
    [CC art. 1096] «Si el obligado se constituye en mora, o se halla comprometido a entregar una misma cosa a dos o más personas diversas,
    serán de su cuenta los casos fortuitos hasta que se realice la entrega.»
    [CC art. 1183] «Siempre que la cosa se hubiese perdido en poder del deudor, se presumirá que la pérdida ocurrió por su culpa y no por caso
    fortuito, salvo prueba en contrario, y sin perjuicio de lo dispuesto en el artículo 1.096.», so `sellerAtFault` is false only if he proves it.
    Reading adopted: that the buyer still owes the price is taken from [CC art. 1452] «no se imputará el riesgo al comprador hasta», which supposes that
    otherwise it is his; no sentence says it outright. -/
def Risk.onBuyer (r : Risk) : Bool :=
  !r.sellerAtFault && !r.sellerInDefault && !r.promisedTwice && (!r.byMeasure || r.weighed || r.buyerInDefault)

/-- A seller who has promised the thing twice bears its loss even without fault and before any demand. -/
theorem two_buyers_two_risks (r : Risk) (h : r.promisedTwice = true) : r.onBuyer = false := by simp [Risk.onBuyer, h]

/-- Weighing moves the risk of goods sold by weight, and only of those. -/
theorem weighing_moves_the_risk (r : Risk) (h1 : r.sellerAtFault = false) (h2 : r.sellerInDefault = false)
    (h3 : r.promisedTwice = false) (h4 : r.buyerInDefault = false) :
    r.onBuyer = (!r.byMeasure || r.weighed) := by simp [Risk.onBuyer, h1, h2, h3, h4]

/-! ## Earnest money and costs -/

/-- Who withdraws from a sale in which earnest money (*arras*) was given. -/
inductive Party where
  | buyer | seller
  deriving DecidableEq, Repr

/-- As what a sum was handed over before the performance. -/
inductive PaidAs where
  /-- As *arras* or *señal*. -/
  | earnest
  /-- As a part of the price. -/
  | onAccount
  /-- The contract does not say, or says both. -/
  | unclear
  deriving DecidableEq, Repr

/-- Whether either party may leave a civil sale at the price of the sum. `exitExcluded`: they agreed that the sum only confirms the contract.
    [CC art. 1454] «Si hubiesen mediado arras o señal en el contrato de compra y venta, podrá rescindirse el contrato allanándose el
    comprador a perderlas, o el vendedor a devolverlas duplicadas.»
    The article gives the effect of *arras o señal* and does not say when a sum paid in advance is that and when a part of the price: for a sum of unclear
    purpose the answer is `none`, a matter of interpretation. Reading adopted: the parties can exclude the exit, by [CC art. 1255] «Los contratantes
    pueden establecer los pactos, cláusulas y condiciones que tengan por conveniente, siempre que no sean contrarios a las leyes, a la moral ni al
    orden público.» In a commercial sale the law presumes the opposite (`CommercialSale.earnestAllowsExit`). -/
def mayBuyOut (p : PaidAs) (exitExcluded : Bool) : Option Bool :=
  match p with
  | .earnest => some !exitExcluded
  | .onAccount => some false
  | .unclear => if exitExcluded then some false else none

/-- The word decides by the letter: called *señal* and nothing more, the sum opens the exit; called part of the price, it does not. -/
theorem the_word_decides : mayBuyOut .earnest false = some true ∧ mayBuyOut .onAccount false = some false ∧ mayBuyOut .unclear false = none :=
  ⟨rfl, rfl, rfl⟩

/-- What the seller has to hand over after a withdrawal under `mayBuyOut`: [CC art. 1454] «allanándose el comprador a perderlas, o el vendedor a
    devolverlas duplicadas»; the buyer who withdraws gets nothing back. -/
def sellerHandsOver (withdraws : Party) (arras : NatCents) : NatCents :=
  match withdraws with
  | .buyer => 0
  | .seller => 2 * arras

/-- What the withdrawal costs the one who withdraws: he may leave without any reason. -/
def withdrawalCost (_ : Party) (arras : NatCents) : NatCents := arras

/-- Leaving costs both sides the same: the double includes the sum that the buyer gave. -/
theorem withdrawal_costs_the_same (arras : NatCents) :
    sellerHandsOver .seller arras - arras = withdrawalCost .seller arras ∧
    arras - sellerHandsOver .buyer arras = withdrawalCost .buyer arras := by
  simp only [sellerHandsOver, withdrawalCost]
  unfold NatCents at *
  omega

inductive Cost where
  | deed | firstCopy | laterThanSale | delivery | transport
  deriving DecidableEq, Repr

/-- Who pays a cost if nothing else was agreed. [CC art. 1455] «Los gastos de otorgamiento de escrituras serán de cuenta del vendedor, y los
    de la primera copia y los demás posteriores a la venta serán de cuenta del comprador, salvo pacto en contrario.»
    [CC art. 1465] «Los gastos para la entrega de la cosa vendida serán de cuenta del vendedor, y los de su transporte o traslación de cargo
    del comprador, salvo el caso de estipulación especial.» A term that moves costs of the business to a consumer can be unfair:
    [RDLEG:2007:1 art. 89] «La imposición al consumidor de los gastos de documentación y tramitación que por ley corresponda al empresario.» -/
def costOn (agreed : Option Party) : Cost → Party
  | .deed | .delivery => agreed.getD .seller
  | .firstCopy | .laterThanSale | .transport => agreed.getD .buyer

/-! ## Who may not buy -/

/-- Relation between the buyer and the thing on sale. -/
inductive Tie where
  | guardianOrSupport          -- tutor, or one who gives support to a person with a disability and represents him
  | agentInCharge              -- mandatario charged with the administration or the sale
  | executor                   -- albacea
  | officialInCharge           -- public employee in charge of the public property; judge or expert who takes part in the sale
  | courtStaffLitigated        -- judge, prosecutor, clerk or officer, for things in litigation before his court
  | lawyerInTheCase            -- abogado o procurador, for things in the litigation in which he acts
  | none
  deriving DecidableEq, Repr

/-- The exceptions of number 5: hereditary actions between co-heirs, transfer in payment of a claim, security for goods that he possesses. -/
inductive Occasion where
  | coheirsAction | inPaymentOfClaim | securityForOwnGoods | ordinary
  deriving DecidableEq, Repr

/-- Whether the person may acquire by purchase.
    [CC art. 1459] «No podrán adquirir por compra, aunque sea en subasta pública o judicial, por sí ni por persona alguna intermedia: 1.º Los
    que desempeñen el cargo de tutor o funciones de apoyo, los bienes de la persona o personas a quienes representen. 2.º Los
    mandatarios, los bienes de cuya administración o enajenación estuviesen encargados. 3.º Los albaceas, los bienes confiados a su
    cargo. 4.º Los empleados públicos, los bienes del Estado, de los Municipios, de los pueblos y de los establecimientos también
    públicos, de cuya administración estuviesen encargados. Esta disposición regirá para los Jueces y peritos que de cualquier modo
    intervinieren en la venta. 5.º Los Magistrados, Jueces, individuos del Ministerio Fiscal, Secretarios de Tribunales y Juzgados y Oficiales de
    Justicia, los bienes y derechos que estuviesen en litigio ante el Tribunal, en cuya jurisdicción o territorio ejercieran sus respectivas
    funciones, extendiéndose esta prohibición al acto de adquirir por cesión. Se exceptuará de esta regla el caso en que se trate de acciones hereditarias entre coherederos, o de cesión
    en pago de créditos, o de garantía de los bienes que posean. La prohibición contenida en este número 5.º comprenderá a los Abogados y
    Procuradores respecto a los bienes y derechos que fueren objeto de un litigio en que intervengan por su profesión y oficio.»
    Reading adopted: the exceptions hold for the lawyers too, since theirs is the prohibition «contenida en este número 5.º». -/
def mayBuy (t : Tie) (o : Occasion) : Bool :=
  match t with
  | .none => true
  | .courtStaffLitigated | .lawyerInTheCase => decide (o ≠ .ordinary)
  | _ => false

/-- What a purchase against the prohibition is worth. The article states no effect of its own, so the general one:
    [CC art. 6] «Los actos contrarios a las normas imperativas y a las prohibitivas son nulos de pleno derecho, salvo que en ellas se
    establezca un efecto distinto para el caso de contravención.» -/
def purchaseIsVoid (t : Tie) (o : Occasion) : Bool := !mayBuy t o

/-- For guardians, agents, executors and officials there is no exception at all; the occasions help only in litigation. -/
theorem no_exception_for_fiduciaries (o : Occasion) :
    mayBuy .guardianOrSupport o = false ∧ mayBuy .agentInCharge o = false ∧ mayBuy .executor o = false ∧
    mayBuy .officialInCharge o = false := ⟨rfl, rfl, rfl, rfl⟩

theorem lawyer_example : purchaseIsVoid .lawyerInTheCase .ordinary = true ∧ purchaseIsVoid .lawyerInTheCase .inPaymentOfClaim = false := by
  decide

/-! Between spouses there is no obstacle: [CC art. 1458] «Los cónyuges podrán venderse bienes recíprocamente.» -/

/-! ## Loss before the contract, delivery -/

/-- What the contract is worth if the thing was already lost. [CC art. 1460] «Si al tiempo de celebrarse la venta se hubiese perdido en su
    totalidad la cosa objeto de la misma, quedará sin efecto el contrato. Pero si se hubiese perdido sólo en parte, el comprador podrá
    optar entre desistir del contrato o reclamar la parte existente, abonando su precio en proporción al total convenido.»
    The result is the price if he keeps the contract, `none` if there is no contract; `left` of `whole` still existed. -/
def priceAfterEarlierLoss (price whole left : Nat) : Option NatCents :=
  if left = 0 then none else some (price * left / whole)

theorem partial_loss_lowers_the_price (price whole left p : Nat) (hl : left ≤ whole) (hw : 0 < whole)
    (h : priceAfterEarlierLoss price whole left = some p) : p ≤ price := by
  unfold priceAfterEarlierLoss at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    calc price * left / whole ≤ price * whole / whole := Nat.div_le_div_right (Nat.mul_le_mul_left _ hl)
      _ = price := Nat.mul_div_cancel _ hw

/-- Whether the signing of the deed delivers the thing. [CC art. 1462] «Cuando se haga la venta mediante escritura pública, el otorgamiento de
    ésta equivaldrá a la entrega de la cosa objeto del contrato, si de la misma escritura no resultare o se dedujere claramente lo
    contrario.» -/
def deliveredByDeed (publicDeed deedSaysOtherwise : Bool) : Bool := publicDeed && !deedSaysOtherwise

/-- What the seller knows about the payment when delivery is asked. -/
structure Payment where
  paid : Bool
  /-- The contract sets a day or a delay for the payment, which has not run out yet; after it the general rules on mutual debts hold. -/
  termAgreed : Bool
  /-- After the sale the buyer turns out insolvent, so that the price is at imminent risk. -/
  insolvencyFound : Bool
  /-- He gives security that he will pay in time. -/
  security : Bool
  deriving DecidableEq, Repr

/-- The duty to deliver, with the "or" of the text read as "and": the price is unpaid and no term was set.
    [CC art. 1466] «El vendedor no estará obligado a entregar la cosa vendida si el comprador no le ha pagado el precio o no se ha señalado en
    el contrato un plazo para el pago.»
    [CC art. 1467] «Tampoco tendrá obligación el vendedor de entregar la cosa vendida cuando se haya convenido en un aplazamiento o
    término para el pago, si después de la venta se descubre que el comprador es insolvente, de tal suerte que el vendedor corre
    inminente riesgo de perder el precio. Se exceptúa de esta regla el caso en que el comprador afiance pagar en el plazo
    convenido.» -/
def Payment.mustDeliver (p : Payment) : Bool := p.paid || (p.termAgreed && (!p.insolvencyFound || p.security))

/-- The same duty by the letter of art. 1466: either missing element frees the seller. -/
def Payment.mustDeliverLiteral (p : Payment) : Bool := p.paid && p.termAgreed

/-- FINDING: art. 1466 frees the seller if the price is unpaid **or** no term was set. This rests on the letter, on the word "o": by it a buyer who has paid in cash, without a
    term, could not ask for the thing, and one with a term that has not run could not either, though art. 1467 supposes that he can. The
    two readings part exactly in these cases; the modules use `Payment.mustDeliver`. -/
theorem letter_of_1466_frees_a_paid_seller (p : Payment) :
    (p.paid = true → p.termAgreed = false → p.mustDeliver = true ∧ p.mustDeliverLiteral = false) ∧
    (p.paid = false → p.termAgreed = true → p.insolvencyFound = false → p.mustDeliver = true ∧ p.mustDeliverLiteral = false) := by
  constructor
  · intro a b; simp [Payment.mustDeliver, Payment.mustDeliverLiteral, a, b]
  · intro a b c; simp [Payment.mustDeliver, Payment.mustDeliverLiteral, a, b, c]

/-- Fruits are the buyer's from the contract, before delivery.
    [CC art. 1468] «Todos los frutos pertenecerán al comprador desde el día en que se perfeccionó el contrato.» -/
def fruitsToBuyer (contract fruit : Date) : Bool := decide (contract ≤ fruit)

/-! ## Land and buildings: the measure -/

/-- The area stated in the contract and the real one, in the same whole units. -/
structure Measure where
  stated : Nat
  actual : Nat
  deriving DecidableEq, Repr

/-- What the buyer of a property sold at so much a unit can choose. The first component: the price if he keeps it (the statutory adjustment);
    the second: whether he can leave the contract. -/
structure MeasureResult where
  price : NatCents
  mayLeave : Bool
  deriving DecidableEq, Repr

/-- Sale at a price per unit of measure. `unitPrice` in cents for a unit. `canSupply`: the seller can hand over the area that is missing.
    [CC art. 1469] «Si la venta de bienes inmuebles se hubiese hecho con expresión de su cabida, a razón de un precio por unidad de medida o
    número, tendrá obligación el vendedor de entregar al comprador, si éste lo exige, todo cuanto se haya expresado en el contrato; pero
    si esto no fuere posible, podrá el comprador optar entre una rebaja proporcional del precio o la rescisión del contrato, siempre que,
    en este último caso, no baje de la décima parte de la cabida la disminución de la que se le atribuyera al inmueble.»
    [CC art. 1470] «el comprador tendrá la obligación de pagar el exceso de precio si la mayor cabida o número no pasa de la vigésima parte de
    los señalados en el mismo contrato; pero si excedieren de dicha vigésima parte, el comprador podrá optar entre satisfacer el mayor
    valor del inmueble o desistir del contrato.» -/
def byUnit (unitPrice : NatCents) (m : Measure) (canSupply : Bool) : MeasureResult :=
  if m.actual < m.stated then
    if canSupply then ⟨unitPrice * m.stated, false⟩
    else ⟨unitPrice * m.actual, decide (m.stated ≤ 10 * (m.stated - m.actual))⟩
  else ⟨unitPrice * m.actual, decide (m.stated < 20 * (m.actual - m.stated))⟩

/-- The two lines are drawn differently: exactly one tenth too little opens the exit, exactly one twentieth too much does not. -/
theorem lines_of_measure :
    (byUnit 1000 ⟨1000, 900⟩ false).mayLeave = true ∧ (byUnit 1000 ⟨1000, 901⟩ false).mayLeave = false ∧
    (byUnit 1000 ⟨1000, 1050⟩ false).mayLeave = false ∧ (byUnit 1000 ⟨1000, 1051⟩ false).mayLeave = true := by decide

/-- FINDING: the buyer is bound to a property that is too small by more than one twentieth and less than one tenth, while the same
    difference the other way lets him go: getting too much opens the exit twice as early as getting too little. -/
theorem excess_opens_the_exit_earlier (u : NatCents) (s d : Nat) (h1 : s < 20 * d) (h2 : 10 * d < s) :
    (byUnit u ⟨s, s + d⟩ false).mayLeave = true ∧ (byUnit u ⟨s, s - d⟩ false).mayLeave = false := by
  have a : s - d < s := by omega
  have b : ¬ s + d < s := by omega
  have c : s + d - s = d := by omega
  have e : s - (s - d) = d := by omega
  simp only [byUnit, a, b, c, e, ite_true, ite_false]
  constructor
  · simpa using h1
  · simpa using h2

/-- Part of the area is of another quality than the contract says: leaving needs a loss of value above one tenth of the price.
    [CC art. 1469] «Lo mismo se hará, aunque resulte igual cabida, si alguna parte de ella no es de la calidad expresada en el contrato. La
    rescisión, en este caso, sólo tendrá lugar a voluntad del comprador, cuando el menos valor de la cosa vendida exceda de la décima parte
    del precio convenido.» -/
def mayLeaveForQuality (price lossOfValue : NatCents) : Prop := price < 10 * lossOfValue

instance (p l : NatCents) : Decidable (mayLeaveForQuality p l) := inferInstanceAs (Decidable (p < _))

/-- Sale for a lump sum. `boundariesAndArea`: the contract names the boundaries and, besides, the area. `within` is the area inside the
    boundaries, `handed` what the seller can hand over. The result is the price, unless the buyer refuses and the contract falls.
    [CC art. 1471] «En la venta de un inmueble, hecha por precio alzado y no a razón de un tanto por unidad de medida o número, no tendrá lugar
    el aumento o disminución del mismo, aunque resulte mayor o menor cabida o número de los expresados en el contrato.» «si, además de
    expresarse los linderos, indispensables en toda enajenación de inmuebles, se designaren en el contrato su cabida o número, el
    vendedor estará obligado a entregar todo lo que se comprenda dentro de los mismos linderos, aun cuando exceda de la cabida o número
    expresados en el contrato; y, si no pudiere, sufrirá una disminución en el precio, proporcional a lo que falte de cabida o número, a no
    ser que el contrato quede anulado por no conformarse el comprador con que se deje de entregar lo que se estipuló.»
    Reading adopted: the reduction is measured on what lies within the boundaries, which is what the seller owes. -/
def lumpSumPrice (price : NatCents) (boundariesAndArea : Bool) (within handed : Nat) : NatCents :=
  if boundariesAndArea ∧ handed < within then price * handed / within else price

/-- A lump sum never rises, and it stays the same whenever all within the boundaries is handed over, whatever area was stated. -/
theorem lump_sum_ignores_the_area (price : NatCents) (b : Bool) (within : Nat) : lumpSumPrice price b within within = price := by
  simp [lumpSumPrice]

/-- Last day of the actions on the measure. [CC art. 1472] «Las acciones que nacen de los tres artículos anteriores prescribirán a los seis
    meses, contados desde el día de la entrega.» -/
def measureActionEnds (delivery : Date) : Date := civilExpiry delivery (.months 6)

/-! ## Eviction -/

/-- What the parties agreed on the warranty against eviction. -/
inductive EvictionPact where
  | silentOrStipulated
  /-- The buyer gave the warranty up. -/
  | waived
  /-- He gave it up knowing the risk and submitting to its consequences. -/
  | waivedKnowingRisk
  deriving DecidableEq, Repr

structure Eviction where
  /-- Lost by a final judgment. -/
  finalJudgment : Bool
  /-- The winner's right is older than the purchase. -/
  olderRight : Bool
  /-- The buyer had the claim notified to the seller. -/
  sellerNotified : Bool
  pact : EvictionPact
  sellerInBadFaith : Bool
  valueAtEviction : NatCents
  /-- Fruits that the buyer was ordered to give up. -/
  fruits : NatCents
  /-- Costs of the lost lawsuit and, if there was one, of the one on the warranty. -/
  costs : NatCents
  /-- Costs of the contract that the buyer paid. -/
  contractCosts : NatCents
  /-- Damages, interest and expenses for pleasure or ornament. -/
  damages : NatCents
  deriving DecidableEq, Repr

/-- Whether the warranty is triggered. [CC art. 1475] «cuando se prive al comprador, por sentencia firme y en virtud de un derecho anterior a la
    compra, de todo o parte de la cosa comprada. El vendedor responderá de la evicción aunque nada se haya expresado en el contrato. Los
    contratantes, sin embargo, podrán aumentar, disminuir o suprimir esta obligación legal del vendedor.»
    [CC art. 1480] «El saneamiento no podrá exigirse hasta que haya recaído sentencia firme»
    [CC art. 1481] «Faltando la notificación, el vendedor no estará obligado al saneamiento.» -/
def Eviction.triggered (e : Eviction) : Bool := e.finalJudgment && e.olderRight && e.sellerNotified

/-- The pact that counts. [CC art. 1476] «Será nulo todo pacto que exima al vendedor de responder de la evicción, siempre que hubiere mala fe de
    su parte.» -/
def Eviction.effectivePact (e : Eviction) : EvictionPact := if e.sellerInBadFaith then .silentOrStipulated else e.pact

/-- What the seller owes for the loss of the whole thing.
    [CC art. 1477] «Cuando el comprador hubiese renunciado el derecho al saneamiento para el caso de evicción, llegado que sea éste, deberá el
    vendedor entregar únicamente el precio que tuviere la cosa vendida al tiempo de la evicción, a no ser que el comprador hubiese hecho la
    renuncia con conocimiento de los riesgos de la evicción y sometiéndose a sus consecuencias.»
    [CC art. 1478] «1.º La restitución del precio que tuviere la cosa vendida al tiempo de la evicción, ya sea mayor o menor que el de la venta.
    2.º Los frutos o rendimientos, si se le hubiere condenado a entregarlos al que le haya vencido en juicio. 3.º Las costas del pleito que
    haya motivado la evicción y, en su caso, las del seguido con el vendedor para el saneamiento. 4.º Los gastos del contrato, si los
    hubiese pagado el comprador. 5.º Los daños e intereses y los gastos voluntarios o de puro recreo u ornato, si se vendió de mala fe.»
    Not modelled: a pact that only raises or lowers the warranty. -/
def Eviction.owed (e : Eviction) : NatCents :=
  if e.triggered then
    match e.effectivePact with
    | .silentOrStipulated => e.valueAtEviction + e.fruits + e.costs + e.contractCosts + (if e.sellerInBadFaith then e.damages else 0)
    | .waived => e.valueAtEviction
    | .waivedKnowingRisk => 0
  else 0

/-- Bad faith undoes every waiver: with it the buyer gets no less than under any pact in good faith. -/
theorem bad_faith_never_pays (e : Eviction) (p : EvictionPact) :
    ({ e with sellerInBadFaith := false, pact := p } : Eviction).owed ≤ ({ e with sellerInBadFaith := true } : Eviction).owed := by
  unfold Eviction.owed Eviction.triggered Eviction.effectivePact
  by_cases h : (e.finalJudgment && e.olderRight && e.sellerNotified) = true <;> cases p <;> simp [h] <;>
    unfold NatCents at * <;> omega

/-- A plain waiver is not a renunciation of everything: the value of the thing is still owed. -/
theorem plain_waiver_leaves_the_value (e : Eviction) (h : e.triggered = true) (hf : e.sellerInBadFaith = false)
    (hp : e.pact = .waived) : e.owed = e.valueAtEviction := by
  simp [Eviction.owed, h, Eviction.effectivePact, hf, hp]

/-- Not even a seller in bad faith answers if the buyer did not have the claim notified to him. -/
theorem no_notice_no_warranty (e : Eviction) (h : e.sellerNotified = false) : e.owed = 0 := by
  simp [Eviction.owed, Eviction.triggered, h]

/-- Loss of a part. [CC art. 1479] «Si el comprador perdiere, por efecto de la evicción, una parte de la cosa vendida de tal importancia con
    relación al todo que sin dicha parte no la hubiera comprado, podrá exigir la rescisión del contrato; pero con la obligación de devolver
    la cosa sin más gravámenes que los que tuviese al adquirirla. Esto mismo se observará cuando se vendiesen dos o más cosas conjuntamente por
    un precio alzado, o particular para cada una de ellas, si constase claramente que el comprador no habría comprado la una sin la otra.» What he gets for a lesser part the article does not say. -/
def mayRescindForPart (triggered : Bool) (wouldNotHaveBought : Finding) : Option Bool :=
  if triggered then wouldNotHaveBought.decide true false else some false

/-! ## Hidden burdens on land -/

inductive BurdenRemedy where
  | rescission | compensation
  deriving DecidableEq, Repr

/-- A burden or servitude that is not apparent and that the deed does not mention, such that the buyer would not have bought.
    [CC art. 1483] «Si la finca vendida estuviese gravada, sin mencionarlo la escritura, con alguna carga o servidumbre no aparente, de tal naturaleza que
    deba presumirse no la habría adquirido el comprador si la hubiera conocido, podrá pedir la rescisión del contrato, a no ser que prefiera la indemnización correspondiente. Durante un año, a contar
    desde el otorgamiento de la escritura, podrá el comprador ejercitar la acción rescisoria o solicitar la indemnización. Transcurrido el
    año, sólo podrá reclamar la indemnización dentro de un período igual, a contar desde el día en que haya descubierto la carga o
    servidumbre.» -/
def burdenRemedyOpen (deed discovered on : Date) : BurdenRemedy → Bool
  | .rescission => decide (discovered ≤ on) && decide (on ≤ civilExpiry deed (.years 1))
  | .compensation => decide (discovered ≤ on) &&
      (decide (on ≤ civilExpiry deed (.years 1)) || decide (on ≤ civilExpiry discovered (.years 1)))

/-- On the day of the discovery compensation is always open, however late it comes: the article sets no outer limit. -/
theorem compensation_waits_for_discovery (deed d : Date) (h : Real d) : burdenRemedyOpen deed d d .compensation = true := by
  have a : d ≤ civilExpiry d (.years 1) := by
    have := addMonths_ge d h 12
    show d.toEpochDays ≤ (d.addMonths 12).toEpochDays
    omega
  simp [burdenRemedyOpen, a, Date.le_refl]

theorem burden_example :
    burdenRemedyOpen ⟨2020, 3, 2⟩ ⟨2026, 5, 4⟩ ⟨2027, 5, 4⟩ .compensation = true ∧
    burdenRemedyOpen ⟨2020, 3, 2⟩ ⟨2026, 5, 4⟩ ⟨2027, 5, 5⟩ .compensation = false ∧
    burdenRemedyOpen ⟨2020, 3, 2⟩ ⟨2026, 5, 4⟩ ⟨2026, 5, 4⟩ .rescission = false := by decide

/-! ## Hidden defects -/

structure Defect where
  /-- Makes the thing unfit for its use, or reduces the use so much that the buyer, had he known, would not have bought or paid less. -/
  serious : Bool
  /-- Manifest or in plain view. -/
  visible : Bool
  /-- The buyer is an expert who by his trade should easily have known it. -/
  expertBuyer : Bool
  knownToSeller : Bool
  /-- The contract excludes the warranty. -/
  excluded : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1484] «El vendedor estará obligado al saneamiento por los defectos ocultos que tuviere la cosa vendida, si la hacen impropia para el
    uso a que se la destina, o si disminuyen de tal modo este uso que, de haberlos conocido el comprador, no la habría adquirido o habría
    dado menos precio por ella; pero no será responsable de los defectos manifiestos o que estuvieren a la vista, ni tampoco de los que no
    lo estén, si el comprador es un perito que, por razón de su oficio o profesión, debía fácilmente conocerlos.»
    [CC art. 1485] «El vendedor responde al comprador del saneamiento por los vicios o defectos ocultos del animal o la cosa vendida, aunque los
    ignorase. Esta disposición no regirá cuando se haya estipulado lo contrario, y el vendedor ignorara los vicios o defectos ocultos de
    lo vendido.» -/
def Defect.warranted (d : Defect) : Bool :=
  d.serious && !d.visible && !d.expertBuyer && !(d.excluded && !d.knownToSeller)

/-- An exclusion ("as seen") protects only the seller who did not know. -/
theorem exclusion_protects_only_ignorance (d : Defect) (h : d.excluded = true) :
    d.warranted = (d.knownToSeller && { d with excluded := false }.warranted) := by
  cases d; simp_all [Defect.warranted, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

/-- What the buyer chooses. -/
inductive Choice where
  | withdrawal | reduction
  deriving DecidableEq, Repr

/-- What the buyer gets for a warranted defect while he has the thing. `sellerKnew`: he knew of the defect and did not tell. `reductionByExperts` is the reduction that experts find.
    [CC art. 1486] «el comprador podrá optar entre desistir del contrato, abonándosele los gastos que pagó, o rebajar una cantidad proporcional
    del precio, a juicio de peritos. Si el vendedor conocía los vicios o defectos ocultos de la cosa vendida y no los manifestó al
    comprador, tendrá éste la misma opción y además se le indemnizará de los daños y perjuicios, si optare por la rescisión.»
    [CC art. 1489] «En las ventas judiciales nunca habrá lugar a la responsabilidad por daños y perjuicios; pero sí a todo lo demás dispuesto en
    los artículos anteriores.» -/
def defectClaim (sellerKnew judicialSale : Bool) (price expenses reductionByExperts damages : NatCents) : Choice → NatCents
  | .withdrawal => price + expenses + (if sellerKnew && !judicialSale then damages else 0)
  | .reduction => reductionByExperts

/-- FINDING: art. 1486 grants damages against the seller who knew of the defect and kept silent only [CC art. 1486] «si optare por la rescisión». This rests on
    the letter of the article alone. A buyer
    who was deceived and keeps the thing gets from this article the same as from an honest seller. Whether the general duty to make good
    a loss caused by fraud (art. 1101) helps him, the article does not say. -/
theorem deceit_costs_nothing_if_the_thing_is_kept (j : Bool) (p e r d : NatCents) :
    defectClaim true j p e r d .reduction = defectClaim false j p e r d .reduction := rfl

/-- What became of a thing that had a hidden defect. -/
inductive Loss where
  | fromTheDefect
  | byChanceOrBuyersFault
  deriving DecidableEq, Repr

/-- What the buyer gets if the thing is lost. `valueWhenLost` is the value that it had then.
    [CC art. 1487] «Si la cosa vendida se perdiere por efecto de los vicios ocultos, conociéndolos el vendedor, sufrirá éste la pérdida, y deberá
    restituir el precio y abonar los gastos del contrato, con los daños y perjuicios. Si no los conocía, debe sólo restituir el precio y abonar
    los gastos del contrato que hubiese pagado el comprador.»
    [CC art. 1488] «podrá éste reclamar del vendedor el precio que pagó, con la rebaja del valor que la cosa tenía al tiempo de perderse. Si el
    vendedor obró de mala fe, deberá abonar al comprador los daños e intereses.» -/
def claimAfterLoss (l : Loss) (badFaith judicialSale : Bool) (price expenses valueWhenLost damages : NatCents) : NatCents :=
  let extra := if badFaith && !judicialSale then damages else 0
  match l with
  | .fromTheDefect => price + expenses + extra
  | .byChanceOrBuyersFault => price - valueWhenLost + extra

/-- Loss through the defect gives at least what loss by chance gives. -/
theorem loss_from_defect_gives_more (b j : Bool) (p e v d : NatCents) :
    claimAfterLoss .byChanceOrBuyersFault b j p e v d ≤ claimAfterLoss .fromTheDefect b j p e v d := by
  simp only [claimAfterLoss]; unfold NatCents at *; omega

/-- Last day of the actions for hidden defects. [CC art. 1490] «Las acciones que emanan de lo dispuesto en los cinco artículos precedentes se
    extinguirán a los seis meses, contados desde la entrega de la cosa vendida.» -/
def defectActionEnds (delivery : Date) : Date := civilExpiry delivery (.months 6)

/-- FINDING: the six months run from the delivery whether or not the defect could be seen, even against a seller who hid it. A defect that
    shows after them gives no action under these articles, and there is no exception for bad faith. This rests on the letter ("from the delivery"); it says nothing on other actions, as those for breach, for fraud (artt. 1101, 1269), of a consumer or on defects of buildings. -/
theorem late_defect_no_action (delivery found on : Date) (h : defectActionEnds delivery < found) (k : found ≤ on) :
    ¬ on ≤ defectActionEnds delivery := by
  intro c
  have a : (defectActionEnds delivery).toEpochDays < found.toEpochDays := h
  have b : found.toEpochDays ≤ on.toEpochDays := k
  have d : on.toEpochDays ≤ (defectActionEnds delivery).toEpochDays := c
  omega

/-- A hidden burden on land is treated better than a hidden defect in the building: six years after the sale the first still gives
    compensation, the second nothing under these articles (the act on building has its own terms: `Buildings.claimEnds`). -/
theorem burden_outlives_defect :
    burdenRemedyOpen ⟨2020, 3, 2⟩ ⟨2026, 5, 4⟩ ⟨2026, 5, 4⟩ .compensation = true ∧ defectActionEnds ⟨2020, 3, 2⟩ = ⟨2020, 9, 2⟩ := by decide

/-- Whether the actions of the Code on defects stand by themselves, and need not be given up for those for lack of conformity which a consumer has against
    a business (tangible movables only: art. 59 bis.2). `false`: he must choose between the two. `titleExcludesIt`: live animals, or second-hand goods bought at an administrative auction.
    [RDLEG:2007:1 art. 116] «El ejercicio de las acciones que contempla este título será incompatible con el ejercicio de las acciones derivadas
    del saneamiento previstas en el Código Civil.» Those rights cannot be given up in advance: [RDLEG:2007:1 art. 10] «La renuncia previa a
    los derechos que esta norma reconoce a los consumidores y usuarios es nula». They do not reach the sale of animals:
    [RDLEG:2007:1 art. 114] «Lo previsto en este título no será de aplicación a: a) Los animales vivos. b) Los bienes de segunda mano adquiridos en subasta
    administrativa a la que los consumidores y usuarios puedan asistir personalmente.» There the Code alone answers.
    Damages stay open in any case: [RDLEG:2007:1 art. 116] «En todo caso, el consumidor o usuario tendrá derecho, de acuerdo con la legislación civil y
    mercantil, a ser indemnizado por los daños y perjuicios derivados de la falta de conformidad.»
    Only that title is meant; what it gives is not modelled here. -/
def mayCumulate (consumerGoodsSale titleExcludesIt : Bool) : Bool := !consumerGoodsSale || titleExcludesIt

/-! ## Several things and animals -/

/-- Whether a defect in one of several things or animals sold together undoes the sale of the others.
    [CC art. 1491] «el vicio redhibitorio de cada uno dará solamente lugar a su redhibición, y no a la de los otros, a no ser que aparezca que el
    comprador no habría comprado el sano o sanos sin el vicioso. Se presume esto último cuando se compra un tiro, yunta, pareja o juego,
    aunque se haya señalado un precio separado a cada uno de los animales que lo componen.»
    [CC art. 1492] «Lo dispuesto en el artículo anterior respecto de la venta de animales se entiende igualmente aplicable a la de las
    cosas.» For a set `f` = `unassessed` is read as the presumption. -/
def wholeLotFalls (isSet : Bool) (wouldNotHaveBoughtOthers : Finding) : Option Bool :=
  match wouldNotHaveBoughtOthers with
  | .established => some true
  | .denied => some false
  | .unassessed => if isSet then some true else none

/-- How an animal was sold. -/
structure AnimalSale where
  contagious : Bool
  /-- The contract names the service or use for which it is bought, and the animal proves useless for it. -/
  uselessForStatedUse : Bool
  /-- Kept for production. -/
  productive : Bool
  atFairOrAuction : Bool
  forSlaughter : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1494] «No serán objeto del contrato de venta los ganados y animales que padezcan enfermedades contagiosas. Cualquier contrato que se
    hiciere respecto de ellos será nulo. También será nulo el contrato de venta de los ganados y animales, si, expresándose en el mismo
    contrato el servicio o uso para que se adquieren, resultaren inútiles para prestarlo.» -/
def AnimalSale.void (a : AnimalSale) : Bool := a.contagious || a.uselessForStatedUse

/-- Whether there is a warranty for hidden defects of the animal at all.
    [CC art. 1493] «El saneamiento por los vicios ocultos de los animales destinados a una finalidad productiva no tendrá lugar en las ventas
    hechas en feria o en pública subasta, o cuando sean destinados a sacrificio o matanza de acuerdo con la legislación aplicable, salvo el
    caso previsto en el artículo siguiente.» -/
def AnimalSale.hasWarranty (a : AnimalSale) : Bool := !(a.productive && (a.atFairOrAuction || a.forSlaughter))

/-- The place of the sale takes the warranty away only for animals kept for production: a pet bought at a fair has it. And no place or
    purpose saves the sale of a contagious animal. -/
theorem fair_and_slaughter (a : AnimalSale) :
    (a.productive = false → a.hasWarranty = true) ∧ (a.contagious = true → a.void = true) := by
  constructor <;> intro h <;> simp [AnimalSale.hasWarranty, AnimalSale.void, h]

/-- A hidden defect that even an expert could not find counts as *redhibitorio*, and the expert who misses it by ignorance or bad faith pays.
    [CC art. 1495] «Cuando el vicio oculto de los animales, aunque se haya practicado reconocimiento facultativo, sea de tal naturaleza que no
    basten los conocimientos periciales para su descubrimiento, se reputará redhibitorio. Pero si el profesor, por ignorancia o mala fe,
    dejara de descubrirlo o manifestarlo, será responsable de los daños y perjuicios.» -/
def vetLiable (discoverable : Bool) (missedByIgnoranceOrBadFaith : Bool) : Bool := discoverable && missedByIgnoranceOrBadFaith

/-- Last day of the action for defects of an animal, withdrawal or reduction. `localUsage`: the days that local usage sets.
    [CC art. 1496] «La acción redhibitoria que se funde en los vicios o defectos de los animales, deberá interponerse dentro de cuarenta días,
    contados desde el de su entrega al comprador, salvo que, por el uso en cada localidad, se hallen establecidos mayores o menores
    plazos.»
    [CC art. 1499] «gozará también el comprador de la facultad expresada en el artículo 1.486; pero deberá usar de ella dentro del mismo término»
    It lies only for some defects: [CC art. 1496] «sólo se podrá ejercitar respecto de los vicios y defectos de los mismos que estén determinados por la ley o
    por los usos locales». Not modelled: the claim for want of veterinary care, for which the text sets no term of its own:
    [CC art. 1484] «El vendedor de un animal responde frente al comprador por el incumplimiento de sus deberes de asistencia veterinaria y
    cuidados necesarios para garantizar su salud y bienestar, si el animal sufre una lesión, enfermedad o alteración significativa de la
    conducta que tiene origen anterior a la venta.» -/
def animalActionEnds (delivery : Date) (localUsage : Option Nat) : Date := civilExpiry delivery (.days (localUsage.getD 40))

theorem animal_example : animalActionEnds ⟨2026, 3, 2⟩ none = ⟨2026, 4, 11⟩ ∧ defectActionEnds ⟨2026, 3, 2⟩ = ⟨2026, 9, 2⟩ := by decide

/-- [CC art. 1497] «Si el animal muriese a los tres días de comprado, será responsable el vendedor, siempre que la enfermedad que ocasionó la
    muerte existiera antes del contrato, a juicio de los facultativos.» Reading adopted: within the three days. For a later death this
    article is silent (`none`), and the general rules on defects of the animal remain. -/
def sellerAnswersForDeath (bought died : Date) (illnessExistedBefore : Finding) : Option Bool :=
  if died ≤ bought.addDays 3 then illnessExistedBefore.decide true false else none

/-! ## Duties of the buyer -/

/-- Day on which the price is due. [CC art. 1500] «El comprador está obligado a pagar el precio de la cosa vendida en el tiempo y lugar fijado
    por el contrato. Si no se hubieren fijado, deberá hacerse el pago en el tiempo y lugar en que se haga la entrega de la cosa vendida.» -/
def priceDue (agreed : Option Date) (delivery : Date) : Date := agreed.getD delivery

/-- Whether interest runs between delivery and payment. [CC art. 1501] «El comprador deberá intereses por el tiempo que medie entre la entrega de la
    cosa y el pago del precio, en los tres casos siguientes: 1.º Si así se hubiere convenido. 2.º Si la cosa vendida y entregada produce
    fruto o renta. 3.º Si se hubiere constituido en mora, con arreglo al artículo 1.100.» -/
def owesInterest (agreed yieldsFruitOrRent inDefault : Bool) : Bool := agreed || yieldsFruitOrRent || inDefault

/-- [CC art. 1502] «Si el comprador fuere perturbado en la posesión o dominio de la cosa adquirida, o tuviere fundado temor de serlo por una acción
    reivindicatoria o hipotecaria, podrá suspender el pago del precio hasta que el vendedor haya hecho cesar la perturbación o el peligro, a
    no ser que afiance la devolución del precio en su caso, o se haya estipulado que, no obstante cualquiera contingencia de aquella
    clase, el comprador estará obligado a verificar el pago.» -/
def maySuspendPayment (disturbedOrFears sellerGivesSecurity agreedToPayAnyway : Bool) : Bool :=
  disturbedOrFears && !sellerGivesSecurity && !agreedToPayAnyway

/-- How a seller demanded the price or announced the end of the contract. -/
inductive Demand where
  | judicial | notarial
  /-- A letter, also registered or by *burofax*, a message, a word. -/
  | private_
  deriving DecidableEq, Repr

/-- Whether the buyer of land or a building may still pay after the agreed day. `autoClause`: the contract says that it ends by itself.
    [CC art. 1504] «En la venta de bienes inmuebles, aun cuando se hubiera estipulado que por falta de pago del precio en el tiempo convenido tendrá
    lugar de pleno derecho la resolución del contrato, el comprador podrá pagar, aun después de expirado el término, ínterin no haya sido
    requerido judicialmente o por acta notarial. Hecho el requerimiento, el Juez no podrá concederle nuevo término.» -/
def mayStillPay (_autoClause : Bool) (demands : List (Demand × Date)) (on : Date) : Bool :=
  !demands.any fun d => decide (d.1 ≠ .private_) && decide (d.2 ≤ on)

/-- Neither the clause nor any number of private letters closes the door: only a court or a notary does. -/
theorem letters_do_not_close_the_door (c : Bool) (ds : List (Demand × Date)) (on : Date) (h : ∀ d ∈ ds, d.1 = .private_) :
    mayStillPay c ds on = true := by
  simp only [mayStillPay, Bool.not_eq_true', List.any_eq_false]
  intro d hd
  simp [h d hd]

/-- Once closed, it stays closed. -/
theorem demand_is_final (c : Bool) (ds : List (Demand × Date)) (on later : Date) (h : mayStillPay c ds on = false) (k : on ≤ later) :
    mayStillPay c ds later = false := by
  simp only [mayStillPay, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  obtain ⟨d, hd, h1, h2⟩ := h
  exact ⟨d, hd, h1, Date.le_trans h2 k⟩

/-- Land and buildings when the seller fears for thing and price. [CC art. 1503] «Si el vendedor tuviere fundado motivo para temer la pérdida de
    la cosa inmueble vendida y el precio, podrá promover inmediatamente la resolución de la venta. Si no existiere este motivo, se
    observará lo dispuesto en el artículo 1.124.» There the court can still set a term:
    [CC art. 1124] «El Tribunal decretará la resolución que se reclame, a no haber causas justificadas que le autoricen para señalar
    plazo.» Readings adopted: not after a demand under art. 1504, whose last sentence forbids it, nor when the seller has the fear of art. 1503, which sends to
    art. 1124 only where it is missing. For movables: outside the case in which the sale has ended by itself (`movableSaleEnds`). -/
def courtMayGrantTerm (movable demandedByCourtOrNotary justifiedCauses fearsLoss : Bool) : Bool :=
  justifiedCauses && (movable || (!demandedByCourtOrNotary && !fearsLoss))

/-- Movables: the sale ends by itself in the seller's interest. `none` if no term was fixed for the delivery: the article supposes one. [CC art. 1505] «la resolución de la venta tendrá lugar de pleno derecho, en
    interés del vendedor, cuando el comprador, antes de vencer el término fijado para la entrega de la cosa, no se haya presentado a
    recibirla, o, presentándose, no haya ofrecido al mismo tiempo el precio, salvo que para el pago de éste se hubiese pactado mayor
    dilación.» The end is for the seller to use, so the buyer cannot rely on it. -/
def movableSaleEnds (deliveryTermFixed cameInTime offeredPrice longerTermAgreed : Bool) : Option Bool :=
  if deliveryTermFixed then some (!cameInTime || (!offeredPrice && !longerTermAgreed)) else none

/-- The same missed payment ends the sale of a movable by itself and leaves the sale of a house standing until a formal demand. -/
theorem house_and_movable_part (on : Date) :
    movableSaleEnds true true false false = some true ∧ mayStillPay true [] on = true := ⟨rfl, rfl⟩

/-! ## Exchange -/

/-- What a party to an exchange can do if the thing received was not the other's. Before he hands over his own he need not do it:
    [CC art. 1539] «Si uno de los contratantes hubiese recibido la cosa que se le prometió en permuta, y acreditase que no era propia del que la
    dio, no podrá ser obligado a entregar la que él ofreció en cambio, y cumplirá con devolver la que recibió.» After he lost the thing:
    [CC art. 1540] «El que pierda por evicción la cosa recibida en permuta, podrá optar entre recuperar la que dio en cambio, o reclamar la
    indemnización de daños y perjuicios; pero sólo podrá usar del derecho a recuperar la cosa que él entregó mientras ésta subsista en
    poder del otro permutante, y sin perjuicio de los derechos adquiridos entre tanto sobre ella con buena fe por un tercero.» -/
structure ExchangeRights where
  mayWithhold : Bool
  mayRecover : Bool
  mayClaimDamages : Bool
  deriving DecidableEq, Repr

def exchangeRights (notOwned handedOverOwn evicted stillWithOther : Bool) : ExchangeRights :=
  ⟨notOwned && !handedOverOwn, evicted && handedOverOwn && stillWithOther, evicted && handedOverOwn⟩

/-- Damages never depend on where the other thing is; recovery does. -/
theorem recovery_needs_the_thing (n h e : Bool) :
    (exchangeRights n h e false).mayRecover = false ∧
    (exchangeRights n h e false).mayClaimDamages = (exchangeRights n h e true).mayClaimDamages := by
  cases n <;> cases h <;> cases e <;> decide

end SpanishLaw.Civil.Sale
