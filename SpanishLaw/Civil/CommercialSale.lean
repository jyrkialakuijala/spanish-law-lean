import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Civil.Sale

/-!
# Commercial sale

When a sale is commercial, goods on sample and unseen goods, late and partial delivery, risk, defects of quantity and quality and
hidden defects with their short time limits, earnest money, costs, exchange. What the Commercial Code leaves open is filled from the
Civil Code (`Sale.lean`).

COVERS CCOM 325-346
LEFT OUT CCOM 327: how the experts are named
LEFT OUT CCOM 332: deposit in court of refused goods
LEFT OUT CCOM 340: rank of the seller among the creditors
LEFT OUT CCOM 346: exchange follows the same rules
-/

namespace SpanishLaw.Civil.CommercialSale

open SpanishLaw.Core

/-! ## Which sales are commercial -/

structure SaleFacts where
  movable : Bool
  /-- Bought to be sold again, in the same form or another, with intent to profit from the resale. -/
  forResale : Bool
  /-- For consumption by the buyer or by the one who gave him the order. -/
  forConsumption : Bool
  /-- Farmers and owners selling their harvest or stock, or goods in which they receive their rents. -/
  ownHarvest : Bool
  /-- Craftsmen selling in their workshop what they made. -/
  craftsmanInWorkshop : Bool
  /-- One who is no trader reselling the rest of what he bought to consume. -/
  leftoverByNonTrader : Bool
  deriving DecidableEq, Repr

/-- [CCOM art. 325] «Será mercantil la compraventa de cosas muebles para revenderlas, bien en la misma forma que se compraron, o bien en otra
    diferente, con ánimo de lucrarse en la reventa.»
    [CCOM art. 326] «No se reputarán mercantiles: 1.º Las compras de efectos destinados al consumo del comprador o de la persona por cuyo encargo se
    adquirieren. 2.º Las ventas que hicieren los propietarios y los labradores o ganaderos, de los frutos o productos de sus cosechas o
    ganados, o de las especies en que se les paguen las rentas. 3.º Las ventas que, de los objetos construidos o fabricados por los
    artesanos, hicieren éstos en sus talleres. 4.º La reventa que haga cualquier persona no comerciante del resto de los acopios que hizo
    para su consumo.» -/
def SaleFacts.commercial (s : SaleFacts) : Bool :=
  s.movable && s.forResale && !(s.forConsumption || s.ownHarvest || s.craftsmanInWorkshop || s.leftoverByNonTrader)

/-- The purpose of the buyer decides, not whether the parties are traders. A trader who buys a machine for his own workshop makes no commercial
    sale by these articles: he neither resells it nor is it named elsewhere. Land and buildings never are. -/
theorem purpose_decides (s : SaleFacts) (h : s.movable = false ∨ s.forResale = false) : s.commercial = false := by
  rcases h with h | h <;> simp [SaleFacts.commercial, h]

/-- What fills the gaps. [CCOM art. 50] «Los contratos mercantiles, en todo lo relativo a sus requisitos, modificaciones, excepciones, interpretación
    y extinción y a la capacidad de los contratantes, se regirán, en todo lo que no se halle expresamente establecido en este Código o en las
    Leyes especiales, por las reglas generales del Derecho común.» -/
def rule {α : Type} (inCommercialCode : Option α) (inCivilCode : α) : α := inCommercialCode.getD inCivilCode

/-! ## Agreement on quality -/

inductive Basis where
  /-- On samples or a quality known in the trade; do the goods conform? -/
  | sampleOrGrade (conform : Bool)
  /-- Goods not in sight that cannot be classed by a known quality. -/
  | unseen
  /-- The buyer reserved a trial by express agreement. -/
  | trialReserved
  | seen
  deriving DecidableEq, Repr

/-- Whether the buyer may refuse the goods or leave the contract because of their quality; `none` for goods in sight, on which these two articles are silent.
    [CCOM art. 327] «el comprador no podrá rehusar el recibo de los géneros contratados, si fueren conformes a las muestras o a la calidad prefijada en
    el contrato.» «Si los peritos declarasen ser de recibo se estimará consumada la venta, y en el caso contrario, se rescindirá el
    contrato, sin perjuicio de la indemnización a que tenga derecho el comprador.»
    [CCOM art. 328] «En las compras de géneros que no se tengan a la vista ni puedan clasificarse por una calidad determinada y conocida en el
    comercio, se entenderá que el comprador se reserva la facultad de examinarlos y de rescindir libremente el contrato si los géneros no le
    convinieren. También tendrá el comprador el derecho de rescisión si por pacto expreso se hubiere reservado ensayar el género
    contratado.» -/
def mayRefuse : Basis → Option Bool
  | .sampleOrGrade conform => some !conform
  | .unseen => some true
  | .trialReserved => some true
  | .seen => none

/-! ## Delivery -/

/-- Hours that the seller has if no term was agreed. [CCOM art. 337] «Si no se hubiere estipulado el plazo para la entrega de las mercaderías
    vendidas, el vendedor deberá tenerlas a disposición del comprador dentro de las veinticuatro horas siguientes al contrato.» -/
def deliveryHours (agreedHours : Option Nat) : Nat := agreedHours.getD 24

/-- What the buyer of a late delivery can ask; damages in both cases. [CCOM art. 329] «Si el vendedor no entregare en el plazo estipulado los efectos
    vendidos podrá el comprador pedir el cumplimiento o la rescisión del contrato, con indemnización, en uno y otro casos, de los perjuicios
    que se le hayan irrogado por la tardanza.»
    No court grace: [CCOM art. 61] «No se reconocerán términos de gracia, cortesía u otros, que bajo cualquier denominación, difieran el cumplimiento
    de las obligaciones mercantiles, sino los que las partes hubieren prefijado en el contrato, o se apoyaren en una disposición terminante de
    Derecho.» -/
def mayRescindForDelay (agreed delivered : Date) : Bool := decide (agreed < delivered)

/-- In commerce one day late opens the exit; the civil court could still set a term, and no commercial rule gives it that power. -/
theorem one_day_is_enough : mayRescindForDelay ⟨2026, 5, 4⟩ ⟨2026, 5, 5⟩ = true ∧ Sale.courtMayGrantTerm true false true false = true := by decide

/-- Units for which the sale is performed when part of the goods is offered. [CCOM art. 330] «no estará obligado el comprador a recibir una parte, ni aun
    bajo promesa de entregar el resto; pero si aceptare la entrega parcial quedará consumada la venta en cuanto a los géneros recibidos, salvo
    el derecho del comprador a pedir por el resto el cumplimiento del contrato o su rescisión, con arreglo al artículo anterior» -/
def performedFor (offered : Nat) (accepted : Bool) : Nat := if accepted then offered else 0

/-- Who pays what. [CCOM art. 338] «Los gastos de la entrega de los géneros en las ventas mercantiles serán de cargo del vendedor hasta ponerlos,
    pesados o medidos, a disposición del comprador, a no mediar pacto expreso en contrario. Los de su recibo y extracción fuera del lugar de la
    entrega serán de cuenta del comprador.» The second sentence does not repeat the proviso; reading adopted: the parties can shift these costs too, since
    no rule forbids it: [CC art. 1255] «Los contratantes pueden establecer los pactos, cláusulas y condiciones que tengan por conveniente, siempre que no
    sean contrarios a las leyes, a la moral ni al orden público.» -/
def costOn (agreed : Option Sale.Party) (beforeDisposal : Bool) : Sale.Party :=
  agreed.getD (if beforeDisposal then .seller else .buyer)

/-! ## Risk -/

structure Risk where
  /-- The goods are at the disposal of the buyer at the agreed place and time. -/
  atDisposal : Bool
  sellerAtFault : Bool
  /-- Sold by number, weight or measure, or not certain and marked so that they can be told. -/
  notIdentified : Bool
  /-- By express agreement or usage the buyer may examine them first. -/
  examinationPending : Bool
  /-- Not to be handed over until they have reached the agreed state. -/
  conditionPending : Bool
  /-- The buyer was satisfied, or the goods were deposited in court, and the seller keeps them as depositary. -/
  sellerIsDepositary : Bool
  deriving DecidableEq, Repr

/-- Whether loss or damage without fault falls on the buyer.
    [CCOM art. 331] «La pérdida o deterioro de los efectos antes de su entrega, por accidente imprevisto o sin culpa del vendedor, dará derecho al
    comprador para rescindir el contrato, a no ser que el vendedor se hubiere constituido en depositario de las mercancías con arreglo al
    artículo 339, en cuyo caso se limitará su obligación a la que nazca del depósito.»
    [CCOM art. 333] «Los daños y menoscabos que sobrevinieren a las mercaderías, perfecto el contrato y teniendo el vendedor los efectos a disposición
    del comprador en el lugar y tiempo convenidos, serán de cuenta del comprador, excepto en los casos de dolo o negligencia del vendedor.»
    [CCOM art. 334] «Los daños y menoscabos que sufran las mercaderías, aun por caso fortuito, serán de cuenta del vendedor en los casos siguientes: 1.º
    Si la venta se hubiere hecho por número, peso o medida, o la cosa vendida no fuere cierta y determinada, con marcas y señales que la
    identifiquen. 2.º Si por pacto expreso o por uso del comercio, atendida la naturaleza de la cosa vendida, tuviere el comprador la facultad
    de reconocerla y examinarla previamente. 3.º Si el contrato tuviere la condición de no hacer la entrega hasta que la cosa vendida
    adquiera las condiciones estipuladas.»
    [CCOM art. 339] «Este se constituirá depositario de los efectos vendidos»
    Reading adopted: art. 334 is an exception to art. 333, and the deposit of art. 339 ends both. -/
def Risk.onBuyer (r : Risk) : Bool :=
  !r.sellerAtFault &&
    (r.sellerIsDepositary || (r.atDisposal && !r.notIdentified && !r.examinationPending && !r.conditionPending))

/-- What the seller gives back when the loss is his. [CCOM art. 335] «Si los efectos vendidos perecieren o se deterioraren a cargo del vendedor,
    devolverá al comprador la parte del precio que hubiere recibido.» -/
def Risk.refund (r : Risk) (received : NatCents) : NatCents := if r.onBuyer then 0 else received

/-- FINDING: the two codes put the risk between contract and delivery on different sides. A certain thing lost without fault before it is at the
    buyer's disposal is the buyer's loss in a civil sale and the seller's in a commercial one. For the civil side this rests on the reading of art. 1452
    adopted in `Sale.Risk.onBuyer`, that the buyer still owes the price; for the commercial side artt. 331 and 335 say it. -/
theorem risk_passes_later_in_commerce :
    (⟨false, false, false, false, false, false⟩ : Sale.Risk).onBuyer = true ∧
    (⟨false, false, false, false, false, false⟩ : Risk).onBuyer = false := by decide

/-- Goods that are neither at the buyer's disposal nor in deposit are never at his risk. -/
theorem no_disposal_no_risk (r : Risk) (h1 : r.atDisposal = false) (h2 : r.sellerIsDepositary = false) (p : NatCents) :
    r.refund p = p := by simp [Risk.refund, Risk.onBuyer, h1, h2]

/-! ## Complaints -/

/-- How the goods were received. -/
inductive Receipt where
  /-- Examined at receipt to the buyer's satisfaction, by his own act or because the seller asked for it. -/
  | examined
  /-- In bales or packages, not examined. -/
  | packed
  /-- Not packed and not examined. -/
  | loose
  deriving DecidableEq, Repr

/-- Whether the buyer can still act for a defect of quantity or quality that an examination would show.
    [CCOM art. 336] «El comprador que al tiempo de recibir las mercaderías las examinare a su contento, no tendrá acción para repetir contra el vendedor
    alegando vicio o defecto de cantidad o calidad en las mercaderías. El comprador tendrá el derecho de repetir contra el vendedor, por
    defecto en la cantidad o calidad de las mercaderías recibidas enfardadas o embaladas, siempre que ejercite su acción dentro de los cuatro
    días siguientes al de su recibo y no proceda la avería de caso fortuito, vicio propio de la cosa o fraude.»
    `otherCause`: accident, inherent vice or fraud. For goods that were neither packed nor examined the article has no rule: `none`. -/
def visibleDefectAction (r : Receipt) (received on : Date) (otherCause : Bool) : Option Bool :=
  match r with
  | .examined => some false
  | .packed => some (decide (on ≤ received.addDays 4) && !otherCause)
  | .loose => none

/-- The seller closes the matter at once by asking for the examination. [CCOM art. 336] «El vendedor podrá evitar esta reclamación exigiendo, en el acto
    de la entrega, que se haga el reconocimiento, en cuanto a cantidad y calidad, a contento del comprador.» -/
theorem examination_ends_complaints (received on : Date) (c : Bool) : visibleDefectAction .examined received on c = some false := rfl

theorem four_days_example :
    visibleDefectAction .packed ⟨2026, 5, 4⟩ ⟨2026, 5, 8⟩ false = some true ∧
    visibleDefectAction .packed ⟨2026, 5, 4⟩ ⟨2026, 5, 9⟩ false = some false := by decide

/-- Last day for the complaint about a hidden defect. [CCOM art. 342] «El comprador que no haya hecho reclamación alguna fundada en los vicios
    internos de la cosa vendida, dentro de los treinta días siguientes a su entrega, perderá toda acción y derecho a repetir por esta causa contra
    el vendedor.» -/
def hiddenDefectComplaintEnds (delivery : Date) : Date := civilExpiry delivery (.days 30)

/-- Whether the buyer can sue for a hidden defect on day `on`. Reading adopted: art. 342 asks for a complaint and sets no time for the action, so that
    of the Civil Code holds (six months from delivery, `Sale.defectActionEnds`), by [CCOM art. 943] «Las acciones que en virtud de este Código no
    tengan un plazo determinado para deducirse en juicio se regirán por las disposiciones del derecho común.» -/
def hiddenDefectAction (delivery : Date) (complaint : Option Date) (on : Date) : Bool :=
  complaint.any (fun c => decide (c ≤ hiddenDefectComplaintEnds delivery)) && decide (on ≤ Sale.defectActionEnds delivery)

/-- Without a complaint within the thirty days there is no action, though the six months of the Civil Code still run. -/
theorem silence_loses_the_action (d on : Date) : hiddenDefectAction d none on = false := rfl

theorem thirty_days_example :
    hiddenDefectAction ⟨2026, 5, 4⟩ (some ⟨2026, 6, 3⟩) ⟨2026, 11, 4⟩ = true ∧
    hiddenDefectAction ⟨2026, 5, 4⟩ (some ⟨2026, 6, 4⟩) ⟨2026, 6, 10⟩ = false ∧
    Sale.defectActionEnds ⟨2026, 5, 4⟩ = ⟨2026, 11, 4⟩ := by decide

/-- The complaint of the trader always ends before the civil action does. -/
theorem complaint_before_action (d : Date) (h : Real d) (hm : Modern d) : hiddenDefectComplaintEnds d ≤ Sale.defectActionEnds d := by
  have a := addMonths_ge d h 6
  have b := toEpochDays_addDays d 30 (by unfold Modern at hm; omega)
  show (d.addDays ((30 : Nat) : Int)).toEpochDays ≤ (d.addMonths 6).toEpochDays
  have c : ((30 : Nat) : Int) = 30 := rfl
  rw [c]; omega

/-! ## Price, earnest money, warranty -/

/-- Whether a sum given as earnest money (*señal*) lets a party buy itself out of the contract. `agreed`: what they agreed on that effect, if anything.
    [CCOM art. 343] «Las cantidades que, por vía de señal, se entreguen en las ventas mercantiles, se reputarán siempre dadas a cuenta del precio y en
    prueba de la ratificación del contrato, salvo pacto en contrario.» -/
def earnestAllowsExit (commercial : Bool) (agreed : Option Bool) : Bool := agreed.getD !commercial

/-- The same sum means opposite things if nothing else was agreed: in a commercial sale it confirms the contract, in a civil one it lets either side leave
    (art. 1454). What was agreed decides in both. -/
theorem earnest_money_parts_the_codes (a c : Bool) :
    earnestAllowsExit true none = false ∧ earnestAllowsExit false none = true ∧ earnestAllowsExit c (some a) = a := ⟨rfl, rfl, rfl⟩

/-- For a civil sale this is the rule of `Sale.mayBuyOut` on earnest money. -/
theorem civil_rule_agrees : Sale.mayBuyOut .earnest false = some (earnestAllowsExit false none) ∧
    Sale.mayBuyOut .earnest true = some (earnestAllowsExit false (some false)) := ⟨rfl, rfl⟩

inductive InterestRule where
  /-- *Interés legal del dinero*. -/
  | legalInterest
  /-- Agreed interest or, failing that, the special rate against late payment. -/
  | latePaymentAct
  deriving DecidableEq, Repr

/-- Interest for a price paid late. [CCOM art. 341] «La demora en el pago del precio de la cosa comprada constituirá al comprador en la obligación de pagar
    el interés legal de la cantidad que adeude al vendedor.» Between businesses, or a business and an administration, the special act governs:
    [L:2004:3 art. 3] «Esta Ley será de aplicación a todos los pagos efectuados como contraprestación en las operaciones comerciales realizadas entre
    empresas, o entre empresas y la Administración» «Quedan fuera del ámbito de aplicación de esta Ley: a) Los pagos efectuados en las operaciones comerciales en las que
    intervengan consumidores.»
    [L:2004:3 art. 5] «incurrirá en mora y deberá pagar el interés pactado en el contrato o el fijado por esta Ley automáticamente por el mero
    incumplimiento del pago en el plazo pactado o legalmente establecido» -/
def lateInterest (betweenBusinesses : Bool) : InterestRule := if betweenBusinesses then .latePaymentAct else .legalInterest

/-- Whether the sale can be undone for a price far off the value. [CCOM art. 344] «No se rescindirán las ventas mercantiles por causa de lesión; pero
    indemnizará daños y perjuicios el contratante que hubiere procedido con malicia o fraude en el contrato o en su cumplimiento, sin perjuicio
    de la acción criminal.» -/
def lesionOutcome (maliceOrFraud : Bool) : Bool × Bool := (false, maliceOrFraud)

/-- Whether the seller answers for eviction and defects. [CCOM art. 345] «En toda venta mercantil el vendedor quedará obligado a la evicción y
    saneamiento en favor del comprador, salvo pacto en contrario.» Reading adopted: the limits of the Civil Code on such pacts hold here too, since the
    Commercial Code does not lift them: [CC art. 1476] «Será nulo todo pacto que exima al vendedor de responder de la evicción, siempre que hubiere
    mala fe de su parte.» For defects: [CC art. 1485] «Esta disposición no regirá cuando se haya estipulado lo contrario, y el vendedor ignorara los vicios o
    defectos ocultos de lo vendido.» There `badFaith` is that he knew of them. -/
def answers (excludedByPact badFaith : Bool) : Bool := !excludedByPact || badFaith

/-- Day from which the price is due. [CCOM art. 339] «Puestas las mercaderías vendidas a disposición del comprador, y dándose éste por satisfecho, o
    depositándose aquéllas judicialmente, en el caso previsto en el artículo 332, empezará para el comprador la obligación de pagar el precio al
    contado o en los plazos convenidos con el vendedor.» -/
def priceRuns (atDisposal satisfied depositedInCourt : Bool) : Bool := (atDisposal && satisfied) || depositedInCourt

end SpanishLaw.Civil.CommercialSale
