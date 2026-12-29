import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Conformity of goods and digital content, commercial guarantees

The legal guarantee in sales to consumers: when goods or digital content are not in conformity, for how long the business answers, who has to prove what, what the consumer can demand and in which order,
limitation, the producer, changes of digital services and the voluntary guarantee. The rules are those in force since 1 January 2022; for goods delivered before that day the old periods are at the end.

COVERS RDLEG:2007:1 114-127
COVERS RDLEG:2007:1 127-bis
LEFT OUT RDLEG:2007:1 114: relation to data protection and telecommunications law; details of each excluded service
LEFT OUT RDLEG:2007:1 115-ter: length of the time for updates; that the newest version is owed unless agreed otherwise
LEFT OUT RDLEG:2007:1 117: rights of third persons that hinder the use, where a law may make the contract void instead
LEFT OUT RDLEG:2007:1 119-quater: means of payment of the refund
LEFT OUT RDLEG:2007:1 119-ter: ending the contract for some of several goods; withdrawal of the consent to the use of personal data; content created by the consumer, data protection after the end of the contract
LEFT OUT RDLEG:2007:1 121: no presumption where the business proves that the digital environment of the consumer does not fit or that he did not cooperate
LEFT OUT RDLEG:2007:1 123: documents that the business must hand over for a repair
LEFT OUT RDLEG:2007:1 125: periods and conditions of the producer's liability, which follow those of the business
LEFT OUT RDL:2021:7 df-8: the other days of entry into force of that decree-law
LEFT OUT RDLEG:2007:1 127-bis: price lists of spare parts, data for the receipt
-/

namespace SpanishLaw.Business.Warranty

open SpanishLaw.Core

/-! ## Scope -/

inductive Subject where
  | goods
  | secondHandGoods
  /-- Second-hand goods bought at an administrative auction which consumers can attend. -/
  | secondHandAtAdministrativeAuction
  | digital
  | liveAnimal
  /-- A service that is not a digital one, even if delivered by digital means. -/
  | otherService
  /-- Internet access, health, gambling, financial services, free open-source software, and the like. -/
  | excludedDigital
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 114] «Están incluidos en el ámbito de aplicación de este título los contratos de compraventa de bienes existentes o de bienes que hayan de producirse o fabricarse y los contratos de suministro de contenidos o servicios digitales» «Lo previsto en
    este título no será de aplicación a» «Los animales vivos.» «Los bienes de segunda mano adquiridos en subasta administrativa a la que los consumidores y usuarios puedan asistir personalmente.» «La prestación de servicios distintos de los servicios digitales» «Los servicios
    financieros.» The seller must be a business and the buyer a consumer: that is assessed in `Consumers.lean`. -/
def governed : Subject → Bool
  | .goods | .secondHandGoods | .digital => true
  | _ => false

theorem animals_outside : governed .liveAnimal = false := rfl

/-! ## Conformity -/

/-- What is assessed. -/
structure Assessment where
  /-- As described and agreed: kind, quantity, quality, functions, accessories, agreed updates, and fit for the special purpose that the business accepted. -/
  subjective : Finding
  /-- Fit for the usual purposes, as the sample, with the accessories and qualities, durability included, that can reasonably be expected; with the updates needed. -/
  objective : Finding
  /-- Told specifically at the contract that a certain feature departs from what is usual, and that is the feature in question. -/
  toldOfDeparture : Bool
  /-- He accepted this departure expressly and separately. -/
  acceptedSeparately : Bool
  /-- Wrongly installed by the business or under its responsibility as part of the contract, or by the consumer because of its bad instructions. -/
  badInstallation : Bool
  deriving DecidableEq, Repr

/-- Whether the thing conforms; `none` while a question is open.
    [RDLEG:2007:1 art. 115] «se considerarán conformes con el contrato cuando cumplan los requisitos subjetivos y objetivos establecidos que sean de aplicación siempre que, cuando corresponda, hayan sido instalados o integrados correctamente, todo ello sin perjuicio de los derechos de
    terceros a los que se refiere el segundo párrafo del artículo 117» [RDLEG:2007:1 art. 115-bis] «Ajustarse a la descripción, tipo de bien, cantidad y calidad y poseer la funcionalidad, compatibilidad, interoperabilidad y demás características que se establezcan en el contrato.»
    [RDLEG:2007:1 art. 115-ter] «Ser aptos para los fines a los que normalmente se destinen bienes o contenidos o servicios digitales del mismo tipo» «No habrá lugar a responsabilidad por faltas de conformidad en el sentido de lo dispuesto en los apartados 1 o 2 cuando, en el momento de la
    celebración del contrato, el consumidor o usuario hubiese sido informado de manera específica de que una determinada característica de los bienes o de los contenidos o servicios digitales se apartaba de los requisitos objetivos de conformidad establecidos en los apartados 1 o 2 y el
    consumidor o usuario hubiese aceptado de forma expresa y por separado dicha divergencia.» [RDLEG:2007:1 art. 115-quater] «se equiparará a la falta de conformidad» -/
def Assessment.conforms (a : Assessment) : Option Bool :=
  if a.badInstallation then some false
  else match a.subjective, (if a.toldOfDeparture && a.acceptedSeparately then .established else a.objective) with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- A general remark that the goods are "as seen" does not help the seller: without separate express acceptance the usual qualities are owed. -/
theorem as_seen_is_not_enough (told : Bool) : Assessment.conforms ⟨.established, .denied, told, false, false⟩ = some false := by cases told <;> decide

/-- Whether a statement in advertising, by the business or by the producer, counts for what can be expected.
    [RDLEG:2007:1 art. 115-ter] «El empresario no quedará obligado por tales declaraciones públicas, si demuestra alguno de los siguientes hechos» «Que desconocía y no cabía razonablemente esperar que conociera la declaración en cuestión.» «la declaración pública había sido corregida del
    mismo o similar modo en el que había sido realizada» «Que la declaración pública no pudo influir en la decisión de adquirir el bien o el contenido o servicio digital.» -/
def publicStatementCounts (unknownProved correctedProved noInfluenceProved : Bool) : Bool := !unknownProved && !correctedProved && !noInfluenceProved

/-- Whether the business answers for a defect caused only by an update that the consumer did not install.
    [RDLEG:2007:1 art. 115-ter] «En caso de que el consumidor o usuario no instale en un plazo razonable las actualizaciones proporcionadas de conformidad con el apartado anterior, el empresario no será responsable de ninguna falta de conformidad causada únicamente por la ausencia de la
    correspondiente actualización, siempre que se cumplan las siguientes condiciones» -/
def answersForMissingUpdate (toldOfUpdateAndConsequence badInstructions : Bool) : Bool := !toldOfUpdateAndConsequence || badInstructions

/-! ## How long the business answers -/

/-- What was supplied. -/
inductive Supply where
  /-- Goods, also with digital elements supplied once. -/
  | goods
  /-- Second-hand goods, with the shorter period in months that was agreed, if any. -/
  | secondHand (agreedMonths : Option Nat)
  /-- Digital content or service in one act or a series of single acts. -/
  | digitalOnce
  /-- Digital content or service supplied without interruption for so many months. -/
  | digitalContinuous (months : Nat)
  /-- Goods whose digital elements are supplied without interruption for so many months. -/
  | goodsWithContinuousDigital (months : Nat)
  deriving DecidableEq, Repr

/-- Months in which a defect must show itself. A shorter period agreed for second-hand goods below a year does not stand; the full period applies then (reading adopted: the clause is void and the law fills the gap).
    [RDLEG:2007:1 art. 120] «el empresario será responsable de las faltas de conformidad que existan en el momento de la entrega o del suministro y se manifiesten en un plazo de tres años desde la entrega en el caso de bienes o de dos años en el caso de contenidos o servicios digitales, sin perjuicio
    de lo dispuesto en el artículo 115 ter, apartado 2, letras a) y b)» «En los bienes de segunda mano, el empresario y el consumidor o usuario podrán pactar un plazo menor al indicado en el párrafo anterior, que no podrá ser inferior a un año desde la entrega.» «que se produzca o se manifieste dentro del
    plazo durante el cual deben suministrarse los contenidos o servicios digitales de acuerdo con el contrato» «No obstante, si el contrato de compraventa de bienes con elementos digitales establece el suministro continuo de los contenidos o servicios digitales durante un período inferior a tres años, el
    plazo de responsabilidad será de tres años a partir del momento de la entrega.» -/
def Supply.months : Supply → Nat
  | .goods | .secondHand none => 36
  | .secondHand (some m) => if 12 ≤ m ∧ m ≤ 36 then m else 36
  | .digitalOnce => 24
  | .digitalContinuous m => m
  | .goodsWithContinuousDigital m => max 36 m

/-- Last day on which the defect may appear. `suspendedDays`: days during which the goods were with the business to be put right.
    [RDLEG:2007:1 art. 122] «suspenden el cómputo de los plazos a que se refieren los artículos 120 y 121» «El período de suspensión comenzará en el momento en que el consumidor o usuario ponga el bien o el contenido o servicio digital a disposición del empresario y concluirá en el momento en que se produzca
    la entrega del bien o el suministro del contenido o servicio digital, ya conforme, al consumidor o usuario.» -/
def liableUntil (s : Supply) (delivered : Date) (suspendedDays : Nat) : Date := (civilExpiry delivered (.months s.months)).addDays suspendedDays

/-- Goods never have less than three years, second-hand goods never less than one. -/
theorem minimum_periods (s : Supply) : (∀ m, s = .goods ∨ s = .goodsWithContinuousDigital m → 36 ≤ s.months) ∧ (∀ m, s = .secondHand m → 12 ≤ s.months) := by
  constructor
  · intro m h; rcases h with h | h <;> subst h <;> simp [Supply.months] <;> omega
  · intro m h; subst h; cases m with
    | none => simp [Supply.months]
    | some m => simp only [Supply.months]; split <;> omega

/-- A washing machine delivered on 15 January 2024: the last day is 15 January 2027, and ten days later after ten days in the workshop. A used car with an agreed term of six months has the full three years. -/
theorem period_examples :
    liableUntil .goods ⟨2024, 1, 15⟩ 0 = ⟨2027, 1, 15⟩ ∧ liableUntil .goods ⟨2024, 1, 15⟩ 10 = ⟨2027, 1, 25⟩ ∧ (Supply.secondHand (some 6)).months = 36 ∧ (Supply.secondHand (some 12)).months = 12 := by decide

/-- After a repair or replacement the same defect is covered for a further year, whatever is left of the main period.
    [RDLEG:2007:1 art. 122] «Durante el año posterior a la entrega del bien o el suministro del contenido o servicio digital ya conforme, el empresario responderá de las faltas de conformidad que motivaron la puesta en conformidad, presumiéndose que se trata de la misma falta de conformidad cuando se reproduzcan
    los defectos del mismo origen que los inicialmente manifestados.» -/
def sameDefectUntil (s : Supply) (delivered givenBack : Date) (suspendedDays : Nat) : Date :=
  let main := liableUntil s delivered suspendedDays
  let extra := civilExpiry givenBack (.months 12)
  if main ≤ extra then extra else main

theorem repair_never_shortens (s : Supply) (d g : Date) (n : Nat) : liableUntil s d n ≤ sameDefectUntil s d g n := by
  unfold sameDefectUntil; simp only []; split
  · assumption
  · exact Int.le_refl _

/-! ## Burden of proof -/

/-- Months in which a defect that shows itself is presumed to have been there at delivery. For second-hand goods `agreed` is the shorter period of the presumption.
    [RDLEG:2007:1 art. 121] «Salvo prueba en contrario, se presumirá que las faltas de conformidad que se manifiesten en los dos años siguientes a la entrega del bien o en el año siguiente al suministro del contenido o servicio digital suministrado en un acto único o en una serie de actos individuales, ya existían
    cuando el bien se entregó o el contenido o servicio digital se suministró, excepto cuando para los bienes esta presunción sea incompatible con su naturaleza o la índole de la falta de conformidad.» «En los bienes de segunda mano, el empresario y el consumidor y usuario podrán pactar un plazo de presunción menor al
    indicado en el párrafo anterior, que no podrá ser inferior al período de responsabilidad pactado por la falta de conformidad» «cuando el contrato prevea el suministro continuo de contenidos o servicios digitales durante un período de tiempo determinado, la carga de la prueba» «recaerá sobre el empresario cuando la falta de
    conformidad se manifieste en dicho período de tiempo» For goods with continuing digital elements this holds for the digital part; for the thing itself take `.goods`. -/
def presumptionMonths (s : Supply) (agreed : Option Nat) : Nat :=
  match s, agreed with
  | .secondHand _, some a => if s.months ≤ a ∧ a ≤ 24 then a else 24
  | .goods, _ | .secondHand _, none => 24
  | .digitalOnce, _ => 12
  | .digitalContinuous m, _ => m
  | .goodsWithContinuousDigital _, _ => s.months

inductive ProofOn where
  | business | consumer
  deriving DecidableEq, Repr

/-- Who must prove whether the defect was there at delivery. `incompatible`: the presumption does not fit the nature of the goods or of the defect. -/
def proofOn (s : Supply) (agreed : Option Nat) (delivered shown : Date) (suspendedDays : Nat) (incompatible : Bool) : ProofOn :=
  if shown ≤ (civilExpiry delivered (.months (presumptionMonths s agreed))).addDays suspendedDays ∧ incompatible = false then .business else .consumer

/-- In the third year the seller still answers for goods, but the consumer has to prove that the defect was there from the start. -/
theorem third_year :
    proofOn .goods none ⟨2024, 1, 15⟩ ⟨2026, 1, 15⟩ 0 false = .business ∧ proofOn .goods none ⟨2024, 1, 15⟩ ⟨2026, 1, 16⟩ 0 false = .consumer ∧ (⟨2026, 1, 16⟩ : Date) ≤ liableUntil .goods ⟨2024, 1, 15⟩ 0 := by decide

/-- The day of delivery, unless something else is proved. [RDLEG:2007:1 art. 123] «Salvo prueba en contrario, la entrega o el suministro se entienden hechos en el día que figure en la factura o tique de compra, o en el albarán de entrega correspondiente si este fuera posterior.» -/
def deliveryDay (invoice : Date) (deliveryNote proved : Option Date) : Date :=
  proved.getD (match deliveryNote with | some n => if invoice ≤ n then n else invoice | none => invoice)

/-- FINDING: for second-hand goods the presumption can be shortened only together with the liability and below two years. If the liability stays at three years, or is agreed at two years or more, no shorter presumption than two years is valid, because it may not be below
    the period of liability. [RDLEG:2007:1 art. 121] «que no podrá ser inferior al período de responsabilidad pactado» Reading adopted: where no shorter liability was agreed, the legal period of three years is the one that counts. -/
theorem presumption_cannot_be_shortened_alone (a : Nat) (m : Option Nat) (h : 24 ≤ (Supply.secondHand m).months) : presumptionMonths (.secondHand m) (some a) = 24 := by
  simp only [presumptionMonths]; split <;> omega

/-! ## What the consumer can demand -/

inductive Remedy where
  | repair | replacement | priceReduction | termination
  deriving DecidableEq, Repr

/-- The facts on which the choice depends. -/
structure Defect where
  /-- Repair or replacement cannot be had, or costs out of proportion: against the other, or in itself. -/
  repairExcluded : Bool
  replacementExcluded : Bool
  /-- The business did not put it right, not within a reasonable time, not free of charge, or said that it would not. -/
  notPutRight : Bool
  /-- A defect shows itself after the attempt to put it right. -/
  againAfterAttempt : Bool
  /-- So serious that price reduction or termination at once is justified. -/
  serious : Finding
  /-- Of slight importance; the business must prove it. -/
  slightProved : Bool
  /-- The consumer gave personal data in return. -/
  paidWithData : Bool
  deriving DecidableEq, Repr

/-- Whether the second step is open: price reduction or termination.
    [RDLEG:2007:1 art. 119] «El consumidor o usuario podrá exigir una reducción proporcionada del precio o la resolución del contrato, en cualquiera de los siguientes supuestos» «resulte imposible o desproporcionada en el sentido del apartado 3 del artículo 118» «Aparezca cualquier falta de conformidad después del intento del
    empresario de poner los bienes o los contenidos o servicios digitales en conformidad.» «La falta de conformidad sea de tal gravedad que se justifique la reducción inmediata del precio o la resolución del contrato.» «El empresario haya declarado, o así se desprenda claramente de las circunstancias, que no pondrá los bienes o los
    contenidos o servicios digitales en conformidad en un plazo razonable o sin mayores inconvenientes para el consumidor o usuario.» -/
def Defect.secondStep (d : Defect) : Option Bool :=
  if (d.repairExcluded && d.replacementExcluded) || d.notPutRight || d.againAfterAttempt then some true else d.serious.decide true false

/-- Whether a remedy can be demanded. The choice between repair and replacement is for goods; for digital content and services see `digitalPutRight`.
    [RDLEG:2007:1 art. 118] «el consumidor o usuario tendrá derecho a elegir entre la reparación o la sustitución, salvo que una de estas dos opciones resultare imposible o que, en comparación con la otra medida correctora, suponga costes desproporcionados para el empresario» «El empresario podrá negarse a poner los bienes o los
    contenidos o servicios digitales en conformidad cuando resulte imposible o suponga costes desproporcionados» [RDLEG:2007:1 art. 119-ter] «La resolución no procederá cuando la falta de conformidad sea de escasa importancia, salvo en los supuestos en que el consumidor o usuario haya facilitado datos personales como contraprestación,
    correspondiendo la carga de la prueba al empresario.» -/
def Defect.available (d : Defect) : Remedy → Option Bool
  | .repair => some !d.repairExcluded
  | .replacement => some !d.replacementExcluded
  | .priceReduction => d.secondStep
  | .termination => if d.slightProved && !d.paidWithData then some false else d.secondStep

/-- Digital content and services: he can demand that they be put in conformity, but the text gives him no choice of the way. [RDLEG:2007:1 art. 118] «Si los contenidos o servicios digitales no fueran conformes con el contrato, el consumidor o usuario tendrá derecho a exigir que sean puestos en conformidad.» -/
def digitalPutRight (impossibleOrDisproportionate : Bool) : Bool := !impossibleOrDisproportionate

/-- An ordinary first defect gives repair or replacement at the choice of the consumer, not the money back. -/
theorem first_defect_no_money_back (slight data : Bool) :
    let d : Defect := ⟨false, false, false, false, .denied, slight, data⟩
    d.available .repair = some true ∧ d.available .replacement = some true ∧ d.available .termination = some false ∧ d.available .priceReduction = some false := by
  cases slight <;> cases data <;> decide

/-- Whenever he can terminate, he can also ask for a reduction. -/
theorem termination_implies_reduction (d : Defect) (h : d.available .termination = some true) : d.available .priceReduction = some true := by
  simp only [Defect.available] at h ⊢; split at h
  · simp at h
  · exact h

/-- One failed attempt is enough. -/
theorem one_attempt (d : Defect) (h : d.againAfterAttempt = true) : d.available .priceReduction = some true := by simp [Defect.available, Defect.secondStep, h]

/-- The cost of putting it right for the consumer. [RDLEG:2007:1 art. 118] «Serán gratuitas para el consumidor o usuario. Dicha gratuidad comprenderá los gastos necesarios en que se incurra para que los bienes sean puestos en conformidad, especialmente los gastos de envío, transporte, mano de obra o materiales.» «El consumidor o
    usuario no será responsable de ningún pago por el uso normal de los bienes sustituidos durante el período previo a su sustitución.» Taking out and installing again is included. -/
def consumerPays (_shipping _labour _materials _reinstallation _useBeforeReplacement : NatCents) : NatCents := 0

/-- The reduced price: the price less the same share as the value at delivery falls behind. Rounded down for the consumer's payment.
    [RDLEG:2007:1 art. 119-bis] «La reducción del precio será proporcional a la diferencia existente entre el valor que el bien o el contenido o servicio digital hubiera tenido en el momento de la entrega o suministro de haber sido conforme con el contrato y el valor que el bien o el contenido o servicio digital efectivamente entregado o
    suministrado tenga en el momento de dicha entrega o suministro.» For digital content supplied over a period `price` is the part for the time without conformity: «la reducción en precio se aplicará al período de tiempo durante el cual los contenidos o servicios digitales no hubiesen sido conformes». -/
def reducedPrice (price valueConforming valueActual : NatCents) : NatCents := price * min valueActual valueConforming / valueConforming

theorem reduced_at_most_price (price c a : NatCents) (h : 0 < c) : reducedPrice price c a ≤ price := by
  unfold reducedPrice
  calc price * min a c / c ≤ price * c / c := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
    _ = price := Nat.mul_div_cancel _ h

/-- Bought for 800 euros, worth 1,000 without and 750 with the defect: the price is 600. -/
theorem reduction_example : reducedPrice (euros 800) (euros 1000) (euros 750) = euros 600 := by decide

/-- Last day of the refund. For goods it runs only once they, or the proof that they were sent back, have arrived.
    [RDLEG:2007:1 art. 119-quater] «en un plazo de catorce días a partir de la fecha en la que el empresario haya sido informado de la decisión del consumidor o usuario de reclamar su correspondiente derecho» «No obstante lo anterior, en el caso de que se trate de la resolución de un contrato de compraventa de bienes, el plazo para el reembolso
    en el párrafo anterior empezará a contar a partir de que se haya dado cumplimiento a lo previsto en el 119 ter 4.a).» -/
def refundDue (goodsAndTermination : Bool) (told : Date) (returnedOrProof : Option Date) : Option Date :=
  if goodsAndTermination then returnedOrProof.map (civilExpiry · (.days 14)) else some (civilExpiry told (.days 14))

/-- Refund when a digital service supplied for a period is ended: only the time without conformity and the time still to come.
    [RDLEG:2007:1 art. 119-ter] «el empresario reembolsará al consumidor o usuario únicamente la parte proporcional del precio pagado correspondiente al período de tiempo durante el cual los contenidos o servicios digitales no fuesen conformes, así como toda parte del precio pagado por el consumidor o usuario como pago a cuenta de cualquier período restante
    del contrato en caso de que este no hubiese sido resuelto» -/
def digitalRefund (paid : NatCents) (days conformingDays : Nat) : NatCents := paid - paid * min conformingDays days / days

theorem digital_refund_example : digitalRefund (euros 120) 360 90 = euros 90 := by decide

/-- Meanwhile he can hold back what he has not paid yet. [RDLEG:2007:1 art. 117] «El consumidor o usuario tendrá derecho a suspender el pago de cualquier parte pendiente del precio del bien o del contenido o servicio digital adquirido hasta que el empresario cumpla con las obligaciones establecidas en el presente título.» Damages come on top: «podrá
    exigir, además, la indemnización de daños y perjuicios, si procede» -/
def mayHoldBack (unpaid : NatCents) (dutiesFulfilled : Bool) : NatCents := if dutiesFulfilled then 0 else unpaid

/-- The remedies of the Civil Code for hidden defects cannot be used besides. [RDLEG:2007:1 art. 116] «El ejercicio de las acciones que contempla este título será incompatible con el ejercicio de las acciones derivadas del saneamiento previstas en el Código Civil.» «En todo caso, el consumidor o usuario tendrá derecho, de acuerdo con la legislación civil y
    mercantil, a ser indemnizado por los daños y perjuicios derivados de la falta de conformidad.» -/
def compatible (warrantyOfCivilCode : Bool) : Bool := !warrantyOfCivilCode

/-! ## Limitation, producer, recourse -/

/-- Last day to sue. [RDLEG:2007:1 art. 124] «prescribirá a los cinco años desde la manifestación de la falta de conformidad» -/
def claimUntil (shown : Date) : Date := civilExpiry shown (.years 5)

theorem claim_example : claimUntil ⟨2026, 3, 1⟩ = ⟨2031, 3, 1⟩ := by decide

/-- Whether the producer can be addressed directly, and only to put the thing right. [RDLEG:2007:1 art. 125] «Cuando al consumidor o usuario le resulte imposible o le suponga una carga excesiva dirigirse al empresario por la falta de conformidad, podrá reclamar directamente al productor con el fin de conseguir que el bien o el contenido o servicio digital sea
    puesto en conformidad.» «cuando esta se refiera al origen, identidad o idoneidad de los bienes» -/
def againstProducer (r : Remedy) (sellerOutOfReach aboutOriginIdentityOrFitness : Bool) : Bool :=
  (decide (r = .repair) || decide (r = .replacement)) && sellerOutOfReach && aboutOriginIdentityOrFitness

/-- Last day for the recourse of the one who answered. [RDLEG:2007:1 art. 125] «dispondrá del plazo de un año para repetir frente al responsable de la falta de conformidad. Dicho plazo se computará a partir del momento en que se ejecutó la medida correctora.» -/
def recourseUntil (remedyCarriedOut : Date) : Date := civilExpiry remedyCarriedOut (.years 1)

/-! ## Changes of a digital service -/

/-- Whether the business may change it beyond what conformity needs. [RDLEG:2007:1 art. 126] «si se cumplen, de forma cumulativa, los siguientes requisitos» «El contrato permite tal modificación y proporciona una razón válida para realizarla.» «La modificación se realiza sin costes adicionales para el consumidor o usuario.» -/
def changeAllowed (contractAllowsWithReason noExtraCost clearlyTold : Bool) (mayTerminate toldOnDurableMediumInTime : Bool) : Bool :=
  contractAllowsWithReason && noExtraCost && clearlyTold && (!mayTerminate || toldOnDurableMediumInTime)

/-- Last day to leave because of the change, `none` if he cannot. [RDLEG:2007:1 art. 126-bis] «salvo si dicho efecto negativo es de menor importancia» «en un plazo de treinta días naturales a partir de la recepción de la información o a partir del momento en que el empresario modifique los contenidos o servicios digitales, si esto ocurriera de forma posterior» «Este
    artículo no será de aplicación si el empresario ha dado al consumidor y usuario la posibilidad de mantener, sin costes adicionales, los contenidos o servicios digitales sin la modificación y estos siguen siendo conformes.» Packages with internet access or numbered telephony are outside: [RDLEG:2007:1 art. 114] «Los artículos 126 y 126 bis no se aplicarán cuando un paquete» -/
def leaveUntil (negative minor mayKeepOld telecomPackage : Bool) (told changed : Date) : Option Date :=
  if negative && !minor && !mayKeepOld && !telecomPackage then some (civilExpiry (if told ≤ changed then changed else told) (.days 30)) else none

/-! ## Commercial guarantee and after-sales service -/

/-- Which terms bind the guarantor: the document or the more favourable advertising. [RDLEG:2007:1 art. 127] «Si las condiciones establecidas en el documento de garantía comercial son menos favorables para el consumidor o usuario que las enunciadas en la publicidad asociada, la garantía comercial será vinculante según las condiciones enunciadas en la publicidad relativa a la garantía
    comercial, a menos que antes de la celebración del contrato la publicidad asociada se haya corregido del mismo modo o de modo comparable a aquella.» Lengths in months here. -/
def guaranteeMonths (document advertised : Nat) (correctedBefore : Bool) : Nat := if correctedBefore then document else max document advertised

/-- Defects of form do not free the guarantor: [RDLEG:2007:1 art. 127] «El incumplimiento de este apartado no afectará al carácter vinculante de la garantía comercial para el garante.» -/
def guaranteeBinds (_formObserved : Bool) : Bool := true

/-- Until when spare parts must be available, and until when goods left for repair can be asked back.
    [RDLEG:2007:1 art. 127-bis] «así como de repuestos durante el plazo mínimo de diez años a partir de la fecha en que el bien deje de fabricarse» «prescribirá un año después del momento de la entrega» -/
def sparePartsUntil (lastProduced : Date) : Date := civilExpiry lastProduced (.years 10)
def reclaimRepairedUntil (handedOver : Date) : Date := civilExpiry handedOver (.years 1)

/-! ## Goods delivered before 1 January 2022 -/

/-- Periods of the wording that was in force until 31 December 2021. -/
structure OldPeriods where
  liableUntil : Date
  presumedUntil : Date
  claimUntil : Date
  deriving DecidableEq, Repr

/-- `agreedMonths`: a shorter liability agreed for second-hand goods. `none` for goods delivered from 1 January 2022 on.
    [RDLEG:2007:1@2021-12-31 art. 123] «El vendedor responde de las faltas de conformidad que se manifiesten en un plazo de dos años desde la entrega. En los productos de segunda mano, el vendedor y el consumidor y usuario podrán pactar un plazo menor, que no podrá ser inferior a un año desde la entrega.» «se presumirá que las faltas de conformidad
    que se manifiesten en los seis meses posteriores a la entrega del producto, sea éste nuevo o de segunda mano, ya existían cuando la cosa se entregó» «prescribirá a los tres años desde la entrega del producto»
    Reading adopted: the decree-law that changed the periods set only its day of entry into force and no transitional rule for them ([RDL:2021:7 art. df-8] «entrará en vigor el 1 de enero de 2022, salvo los artículos 126 y 126 bis que se aplicarán solo a los contratos celebrados a partir de esa fecha»), so a delivery before that day keeps the old
    wording ([CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren lo contrario.»). Not modelled: a repair or replacement suspended the periods. A shorter agreement below a year does not stand, as in `Supply.months`. -/
def oldPeriods (delivered : Date) (secondHand : Bool) (agreedMonths : Option Nat) : Option OldPeriods :=
  if delivered < ⟨2022, 1, 1⟩ then
    let months := match secondHand, agreedMonths with
      | true, some m => if 12 ≤ m ∧ m ≤ 24 then m else 24
      | _, _ => 24
    some ⟨civilExpiry delivered (.months months), civilExpiry delivered (.months 6), civilExpiry delivered (.years 3)⟩
  else none

/-- The last day of the old rules: two years, six months and three years; unless a period was suspended or interrupted, all claims had run out by the end of 2024. -/
theorem old_periods_example : oldPeriods ⟨2021, 12, 31⟩ false none = some ⟨⟨2023, 12, 31⟩, ⟨2022, 6, 30⟩, ⟨2024, 12, 31⟩⟩ ∧ oldPeriods ⟨2022, 1, 1⟩ false none = none := by decide

end SpanishLaw.Business.Warranty
