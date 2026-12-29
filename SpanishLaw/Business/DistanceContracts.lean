import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Distance and off-premises contracts, the right of withdrawal

When Title III of Book II of the consumer code governs, what the business must tell and in which form, the right of withdrawal (*derecho de desistimiento*): its period, its exceptions, money and goods
afterwards; and the general rules on withdrawal of arts. 68 to 79, which fill the gaps. Financial services have rules of their own (`DistanceFinancialServices.lean`).

COVERS RDLEG:2007:1 68-79
COVERS RDLEG:2007:1 92-113
LEFT OUT RDLEG:2007:1 69, 72, 78: written notice of the right; proof of the exercise; other actions remain
LEFT OUT RDLEG:2007:1 74: useful expenses of the consumer
LEFT OUT RDLEG:2007:1 76-bis: useful expenses; impossibility to give back what was received under the complementary contract, as in art. 75
LEFT OUT RDLEG:2007:1 92: contracts after personal contact outside the premises or on an excursion are inputs
LEFT OUT RDLEG:2007:1 94, 95: relation to the act on electronic commerce; duties of operators of means of communication
LEFT OUT RDLEG:2007:1 96: exclusion lists, proof of the objection
LEFT OUT RDLEG:2007:1 97: full list of the information; only the items with a legal consequence
LEFT OUT RDLEG:2007:1 97-bis: information on the ranking of offers in online marketplaces
LEFT OUT RDLEG:2007:1 98, 99: form of the information, confirmation on a durable medium
LEFT OUT RDLEG:2007:1 106: supply of water and energy after a withdrawal
LEFT OUT RDLEG:2007:1 107: content created by the consumer
LEFT OUT RDLEG:2007:1 112: payment by card: order between business and consumer after a cancelled charge
-/

namespace SpanishLaw.Business.DistanceContracts

open SpanishLaw.Core

/-! ## Scope -/

inductive Channel where
  /-- Only means of distance communication up to and at the conclusion, within an organized system. -/
  | distance
  /-- Off premises, on a visit that the consumer asked for or in another place. -/
  | offPremises
  /-- An unsolicited visit to his home, or an excursion organized to sell. -/
  | unsolicitedVisitOrExcursion
  | onPremises
  deriving DecidableEq, Repr

/-- Contracts that the title does not govern. -/
inductive Excluded where
  | socialServices | healthCare | gambling | financialServices | realProperty | newBuildingOrDwellingLease | packageTravel | timeshare | beforeNotary
  | regularHomeDeliveryOfFood | passengerTransport | vendingMachine | publicTelephone | judicialSale
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 92] «los contratos celebrados a distancia con los consumidores y usuarios en el marco de un sistema organizado de venta o prestación de servicios a distancia, sin la presencia física simultánea del empresario
    y del consumidor y usuario» «Todos los contratos y ofertas celebrados fuera del establecimiento mercantil se presumen sometidos a las disposiciones de este título, correspondiendo al empresario la prueba en contrario.»
    [RDLEG:2007:1 art. 93] «La regulación establecida en este título no será de aplicación» «A los contratos de servicios relacionados con la salud, prestados por un profesional sanitario a pacientes» «A los contratos de servicios
    financieros.» «A los contratos de creación, adquisición o transferencia de bienes inmuebles o de derechos sobre los mismos.» «A los contratos relativos a los viajes combinados del artículo 151.1.b), excepto los
    apartados 2 y 6 del artículo 98.» «A los contratos de servicios de transporte de pasajeros, sin perjuicio de la aplicación del artículo 98.2.»
    There is no lowest price below which the title would not apply. From 25 January 2027 part of it extends to financial services. -/
def governed (c : Channel) (x : Option Excluded) : Bool := decide (c ≠ .onPremises) && x.isNone

/-- The order button is needed for package travel and passenger transport too, though the rest of the title does not hold. -/
def orderButtonRule (electronic : Bool) (c : Channel) (x : Option Excluded) : Bool :=
  electronic && decide (c = .distance) && (x.isNone || x = some .packageTravel || x = some .passengerTransport)

/-- Whether a clause that departs from the title is valid. [RDLEG:2007:1 art. 92] «Sin perjuicio de lo establecido en el artículo 10 y del carácter irrenunciable de los derechos reconocidos al consumidor y usuario en este título, serán
    válidas las cláusulas contractuales que sean más beneficiosas para el consumidor y usuario.» -/
def departureValid (betterForConsumer : Bool) : Bool := betterForConsumer

/-! ## Before and at the conclusion -/

/-- Whether the consumer is bound by an electronic order that costs money.
    [RDLEG:2007:1 art. 98] «estos deberán etiquetarse, de manera que sea fácilmente legible, únicamente con la expresión ''pedido con obligación de pago'' o una formulación análoga no ambigua que indique que la realización del pedido
    implica la obligación de realizar un pago al empresario. En caso contrario, el consumidor o usuario no quedará obligado por el contrato o pedido.» -/
def boundByOrder (buttonSaysPayment : Bool) : Bool := buttonSaysPayment

/-- For which contracts the written confirmation after a call is needed: package travel is excluded from the title except for paragraphs 2 and 6 of art. 98, passenger transport except for paragraph 2 only. -/
def callRule (c : Channel) (x : Option Excluded) : Bool := decide (c = .distance) && (x.isNone || x = some .packageTravel)

/-- Whether he is bound after a call that the business made, where `callRule` holds. [RDLEG:2007:1 art. 98] «deberá confirmar la oferta al consumidor y usuario por escrito, o salvo oposición del mismo, en cualquier soporte de naturaleza duradera. El consumidor y
    usuario sólo quedará vinculado una vez que haya aceptado la oferta mediante su firma o mediante el envío de su acuerdo por escrito» -/
def boundAfterCall (offerConfirmed acceptedInWriting : Bool) : Bool := offerConfirmed && acceptedInWriting

/-- A "yes" on the telephone, even recorded, does not bind him. -/
theorem spoken_yes_is_not_enough (offerConfirmed : Bool) : boundAfterCall offerConfirmed false = false := by simp [boundAfterCall]

/-- When a commercial call may be made; hours of the day in whole minutes from midnight.
    [RDLEG:2007:1 art. 96] «En ningún caso, las llamadas telefónicas se efectuarán antes de las 9 horas ni más tarde de las 21 horas ni festivos o fines de semana.» -/
def callTimeOk (p : Place) (day : Date) (minute : Nat) : Bool := p.adminDay day && decide (540 ≤ minute ∧ minute ≤ 1260)

/-- [RDLEG:2007:1 art. 96] «un sistema automatizado de llamadas sin intervención humana o el telefax necesitará el consentimiento expreso previo del consumidor y usuario» -/
def automatedCallOk (expressPriorConsent : Bool) : Bool := expressPriorConsent

theorem call_example : callTimeOk .plain ⟨2026, 12, 29⟩ 1260 = true ∧ callTimeOk .plain ⟨2026, 12, 29⟩ 1261 = false ∧ callTimeOk .plain ⟨2026, 12, 26⟩ 600 = false := by decide

/-- Whether the consumer may have the contract annulled. [RDLEG:2007:1 art. 100] «El contrato celebrado sin que se haya facilitado al consumidor y usuario la copia del contrato celebrado o la confirmación del mismo, de acuerdo con los
    artículos 98.7 y 99.2, podrá ser anulado a instancia del consumidor y usuario» «En ningún caso podrá ser invocada la causa de nulidad por el empresario, salvo que el incumplimiento sea exclusivo del consumidor y usuario.» -/
def annullable (confirmationGiven byConsumer faultOnlyOfConsumer : Bool) : Bool := !confirmationGiven && (byConsumer || faultOnlyOfConsumer)

/-- Costs about which he was not told he does not pay. [RDLEG:2007:1 art. 97] «el consumidor o usuario no tendrá la obligación de abonar dichos gastos o costes» -/
def extraCostOwed (told : Bool) (cost : NatCents) : NatCents := if told then cost else 0

/-- Last day to remind the consumer of a renewal; `noticeEnds` is the last day on which he can say that he does not renew.
    [RDLEG:2007:1 art. 97] «se informará al consumidor o usuario, con quince días de antelación de forma previa al vencimiento del plazo para comunicar la voluntad de no renovación» -/
def renewalReminderBy (noticeEnds : Date) : Date := noticeEnds.addDays (-15)

/-- Silence. [RDLEG:2007:1 art. 101] «En ningún caso la falta de respuesta a la oferta de contratación podrá considerarse como aceptación de ésta.» -/
def silenceAccepts : Bool := false

/-! ## The period of withdrawal -/

/-- [RDLEG:2007:1 art. 102] «Salvo las excepciones previstas en el artículo 103, el consumidor o usuario tendrá derecho a desistir del contrato durante un periodo de catorce días naturales sin indicar el motivo» «En el caso de los contratos
    celebrados en el contexto de visitas no solicitadas efectuadas por el empresario en el domicilio del consumidor o usuario o de excursiones organizadas por el empresario con el objetivo o efecto de promocionar o vender bienes o
    servicios, el plazo de desistimiento se amplía a treinta días naturales.» -/
def withdrawalDays (c : Channel) : Nat := if c = .unsolicitedVisitOrExcursion then 30 else 14

/-- What was bought, with the day that starts the period. -/
inductive Object where
  /-- Services, water, gas, electricity or heating without a fixed volume, digital content without a physical medium. -/
  | serviceOrSupply (contract : Date)
  /-- Goods: the day on which the consumer, or a third person he named other than the carrier, had them. -/
  | goods (inHand : Date)
  /-- Several goods in one order, or parts of one: the day of the last. -/
  | inParts (last : Date)
  /-- Regular deliveries over a set time: the day of the first. -/
  | periodic (first : Date)
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 104] «El día de la celebración del contrato, en el caso de los contratos de servicios.» «El día que el consumidor y usuario o un tercero por él indicado, distinto del transportista, adquiera la posesión material de los bienes
    solicitados» «adquiera la posesión material del último de los bienes» «adquiera la posesión material del último componente o pieza» «adquiera la posesión material del primero de esos bienes» -/
def Object.start : Object → Date
  | .serviceOrSupply d | .goods d | .inParts d | .periodic d => d

/-- Last day to send the declaration. `informed`: the day on which the information on the right was given, `none` if never.
    [RDLEG:2007:1 art. 104] «Sin perjuicio de lo dispuesto en el artículo 105, el plazo de desistimiento concluirá a los catorce días naturales o, en su caso, a los treinta días naturales»
    [RDLEG:2007:1 art. 105] «el periodo de desistimiento finalizará doce meses después de la fecha de expiración del periodo de desistimiento inicial» «Si el empresario ha facilitado al consumidor o usuario la información contemplada en el
    apartado anterior en el plazo de doce meses a partir de la fecha contemplada en el artículo 104, el plazo de desistimiento expirará a los catorce días naturales o, en su caso, a los treinta días naturales de la fecha en que el
    consumidor y usuario reciba la información.»
    Reading adopted: the twelve months for a late information run from the day that starts the period. Holidays do not move the end. -/
def withdrawalEnds (days : Nat) (start : Date) (informed : Option Date) : Date :=
  let initial := civilExpiry start (.days days)
  let silent := civilExpiry initial (.months 12)
  match informed with
  | none => silent
  | some d => if d ≤ start then initial else if d ≤ civilExpiry start (.months 12) then civilExpiry d (.days days) else silent

/-- What counts is the sending. [RDLEG:2007:1 art. 106] «Para determinar la observancia del plazo para desistir se tendrá en cuenta la fecha de expedición de la declaración de desistimiento.» No form is prescribed: «otro tipo de declaración
    inequívoca» [RDLEG:2007:1 art. 70] «mediante el envío del documento de desistimiento o mediante la devolución de los productos recibidos» -/
def inTime (days : Nat) (start : Date) (informed : Option Date) (sent : Date) : Bool := decide (sent ≤ withdrawalEnds days start informed)

/-- Information that comes late, but within the year, never leaves less time than information in time. -/
theorem late_information_never_shortens (days : Nat) (start d : Date) (hm : Modern start) (hl : start ≤ d) (h : d ≤ civilExpiry start (.months 12)) :
    withdrawalEnds days start (some start) ≤ withdrawalEnds days start (some d) := by
  have hs : start.toEpochDays ≤ d.toEpochDays := hl
  unfold Modern at hm
  have e1 := toEpochDays_addDays start days (by omega)
  have e2 := toEpochDays_addDays d days (by omega)
  have a : withdrawalEnds days start (some start) = start.addDays days := by
    unfold withdrawalEnds; simp only []; rw [ite_eq_left (show start ≤ start from Int.le_refl _)]; rfl
  rw [a]
  unfold withdrawalEnds
  simp only []
  split
  · exact Int.le_refl _
  · show (start.addDays days).toEpochDays ≤ (d.addDays days).toEpochDays
    omega

/-- A parcel received on 1 December 2026. Told in time he has until the 15th, never told until 15 December of the next year, told on 1 June 2027 until 15 June. -/
theorem period_example :
    withdrawalEnds 14 ⟨2026, 12, 1⟩ (some ⟨2026, 11, 28⟩) = ⟨2026, 12, 15⟩ ∧ withdrawalEnds 14 ⟨2026, 12, 1⟩ none = ⟨2027, 12, 15⟩ ∧
    withdrawalEnds 14 ⟨2026, 12, 1⟩ (some ⟨2027, 6, 1⟩) = ⟨2027, 6, 15⟩ := by decide

/-- From 25 January 2027: a contract made at a distance through an online interface needs a withdrawal function there, and receipt of the withdrawal must be confirmed.
    [RDLEG:2007:1@2027-01-25 art. 106-bis] «La función de desistimiento se etiquetará con la expresión “desistir del contrato aquí” o una formulación inequívoca equivalente y fácilmente legible. La función de desistimiento estará disponible de forma permanente durante todo el plazo de desistimiento.»
    «el empresario enviará al consumidor un acuse de recibo del desistimiento en un soporte duradero» Reading adopted: it is asked of contracts concluded from that day on; the text has no rule on earlier ones. What follows from its absence the article does not say. -/
def withdrawalFunctionOk (concluded : Date) (onlineInterface labelledClearly availableAllThePeriod receiptSent : Bool) : Bool :=
  decide (concluded < ⟨2027, 1, 25⟩) || !onlineInterface || (labelledClearly && availableAllThePeriod && receiptSent)

/-! ## Exceptions -/

inductive Exception where
  /-- A service wholly performed. -/
  | service (performed paid startedWithConsent knewOfLoss : Bool)
  | priceFollowsFinancialMarket
  | madeToSpecification
  | perishable
  | sealedForHygiene (unsealed : Bool)
  | mixedInseparably
  /-- Alcohol priced at the contract, not deliverable before 30 days, of a value that follows the market. -/
  | wineFutures
  /-- An urgent repair for which he called the business, and whether this is something more than that. -/
  | urgentRepair (additional : Bool)
  | sealedRecordingsOrSoftware (unsealed : Bool)
  | newspapers (subscription : Bool)
  | publicAuction
  /-- Lodging not as a dwelling, transport of goods, car hire, food, leisure. -/
  | leisureOrCarHire (fixedDate : Bool)
  /-- Digital content without a physical medium. -/
  | digitalContent (started paid priorConsent knewOfLoss confirmed : Bool)
  | none
  deriving DecidableEq, Repr

/-- Whether the right is excluded.
    [RDLEG:2007:1 art. 103] «El derecho de desistimiento no será aplicable a los contratos que se refieran a» «una vez que el servicio haya sido completamente ejecutado, y si el contrato impone al consumidor o usuario una obligación de pago, cuando la ejecución haya comenzado, con previo consentimiento expreso del consumidor o
    usuario y con el conocimiento por su parte de que, una vez que el empresario haya ejecutado íntegramente el contrato, habrá perdido su derecho de desistimiento» «El suministro de bienes confeccionados conforme a las especificaciones del
    consumidor y usuario o claramente personalizados.» «El suministro de bienes que puedan deteriorarse o caducar con rapidez.» «que hayan sido desprecintados tras la entrega» «se hayan mezclado de forma indisociable con otros bienes» «no puedan ser
    entregadas antes de 30 días» «el derecho de desistimiento debe aplicarse a dichos servicios o bienes adicionales» «con la excepción de los contratos de suscripción para el suministro de tales publicaciones» «Los contratos celebrados mediante
    subastas públicas.» «si los contratos prevén una fecha o un periodo de ejecución específicos» «cuando la ejecución haya comenzado y, si el contrato impone al consumidor o usuario una obligación de pago, cuando se den las siguientes condiciones»
    «El empresario haya proporcionado una confirmación con arreglo al artículo 98.7 o al artículo 99.2.» -/
def Exception.excludes : Exception → Bool
  | .service performed paid consent knew => performed && (!paid || (consent && knew))
  | .sealedForHygiene u | .sealedRecordingsOrSoftware u => u
  | .urgentRepair additional => !additional
  | .newspapers subscription => !subscription
  | .leisureOrCarHire fixed => fixed
  | .digitalContent started paid consent knew confirmed => started && (!paid || (consent && knew && confirmed))
  | .none => false
  | _ => true

/-- Goods sealed for hygiene can go back while the seal is whole. Whether they belong to this kind at all is assessed before. -/
theorem the_seal_decides : (Exception.sealedForHygiene false).excludes = false ∧ (Exception.sealedForHygiene true).excludes = true := by decide

/-- A paid download without the confirmation on a durable medium can still be given back after it has started. -/
theorem download_without_confirmation (s c k : Bool) : (Exception.digitalContent s true c k false).excludes = false := by cases s <;> cases c <;> cases k <;> decide

/-- Whether the right exists at all: the title governs and no exception holds. -/
def hasRight (c : Channel) (x : Option Excluded) (e : Exception) : Bool := governed c x && !e.excludes

/-- Buying in the shop gives no right by law; only the promise of the seller does: [RDLEG:2007:1 art. 68] «cuando así se le reconozca en la oferta, promoción publicidad o en el propio contrato». -/
theorem no_right_in_the_shop (x : Option Excluded) (e : Exception) : hasRight .onPremises x e = false := by simp [hasRight, governed]

/-- What a clause makes of the right. [RDLEG:2007:1 art. 102] «Serán nulas de pleno derecho las cláusulas que impongan al consumidor y usuario una penalización por el ejercicio de su derecho de desistimiento o la renuncia al mismo.»
    [RDLEG:2007:1 art. 68] «Serán nulas de pleno de derecho las cláusulas que impongan al consumidor y usuario una penalización por el ejercicio de su derecho de desistimiento.» [RDLEG:2007:1 art. 79] «En ningún caso podrá el empresario exigir anticipo de pago o
    prestación de garantías» for the case that a contractual right is used. -/
def clauseVoid (penalty waiver : Bool) : Bool := penalty || waiver

/-! ## Money back -/

/-- What was paid in an order. -/
structure Order where
  price : NatCents
  /-- Delivery cost paid, and what the cheapest ordinary delivery would have cost. -/
  delivery : NatCents
  cheapestDelivery : NatCents
  deriving DecidableEq, Repr

/-- What the business gives back. [RDLEG:2007:1 art. 107] «El empresario reembolsará todo pago recibido del consumidor y usuario, incluidos, en su caso, los costes de entrega» «No obstante lo dispuesto en el apartado 1, en caso de que el consumidor y usuario
    haya seleccionado expresamente una modalidad de entrega diferente a la modalidad menos costosa de entrega ordinaria, el empresario no estará obligado a reembolsar los costes adicionales que de ello se deriven.» -/
def Order.refund (o : Order) (consumerChoseDearerDelivery : Bool) : NatCents :=
  o.price + if consumerChoseDearerDelivery then min o.delivery o.cheapestDelivery else o.delivery

/-- The price itself always comes back whole. -/
theorem price_comes_back (o : Order) (b : Bool) : o.price ≤ o.refund b := Nat.le_add_right _ _

/-- Last day of the refund. [RDLEG:2007:1 art. 107] «antes de que hayan transcurrido 14 días naturales desde la fecha en que haya sido informado de la decisión de desistimiento» -/
def refundDue (informedOfWithdrawal : Date) : Date := civilExpiry informedOfWithdrawal (.days 14)

/-- Whether the business may still hold the money back. [RDLEG:2007:1 art. 107] «Salvo en caso de que el empresario se haya ofrecido a recoger él mismo los bienes, en los contratos de venta, el empresario podrá retener el reembolso hasta haber recibido los bienes, o
    hasta que el consumidor y usuario haya presentado una prueba de la devolución de los bienes, según qué condición se cumpla primero.» -/
def mayWithhold (sale offeredToCollect goodsReceived proofOfReturn : Bool) : Bool := sale && !offeredToCollect && !goodsReceived && !proofOfReturn

/-- What he can claim after that day. [RDLEG:2007:1 art. 76] «Transcurrido dicho plazo sin que el consumidor y usuario haya recuperado la suma adeudada, tendrá derecho a reclamarla duplicada, sin perjuicio de que además se le indemnicen los daños y
    perjuicios que se le hayan causado en lo que excedan de dicha cantidad.» [RDLEG:2007:1 art. 68] «se regirá en primer término por las disposiciones legales que lo establezcan en cada caso y en su defecto por lo dispuesto en este Título»
    Reading adopted: art. 107 is silent on delay, so the double of art. 76 holds for distance contracts too, unless the money may still be withheld. -/
def claimable (due : NatCents) (refundBy today : Date) (withheldLawfully : Bool) (damage : NatCents) : NatCents :=
  if refundBy < today ∧ withheldLawfully = false then max (2 * due) damage else due

theorem delay_doubles : claimable (euros 60) ⟨2026, 12, 15⟩ ⟨2026, 12, 16⟩ false 0 = euros 120 ∧ claimable (euros 60) ⟨2026, 12, 15⟩ ⟨2026, 12, 15⟩ false 0 = euros 60 := by decide

/-- Goods that cannot be had. [RDLEG:2007:1 art. 110] «En caso de retraso injustificado por parte del empresario respecto a la devolución de las sumas abonadas, el consumidor y usuario podrá reclamar que se le pague el doble del importe adeudado, sin perjuicio a su derecho de ser indemnizado por los daños y perjuicios sufridos en lo que excedan de dicha cantidad»
    A substitute needs notice, the same price and equal quality: [RDLEG:2007:1 art. 111] «cuando el consumidor y usuario hubiera sido informado expresamente de tal posibilidad, el empresario podrá suministrar sin aumento de precio un bien o servicio de
    características similares que tenga la misma o superior calidad» -/
def substituteAllowed (toldOfIt samePriceOrLess equalOrBetter : Bool) : Bool := toldOfIt && samePriceOrLess && equalOrBetter

/-- Last day of performance. [RDLEG:2007:1 art. 109] «Salvo que las partes hayan acordado otra cosa, el empresario deberá ejecutar el pedido sin ninguna demora indebida y a más tardar en el plazo de 30 días naturales a partir de la celebración del contrato.» -/
def performanceDue (contract : Date) (agreed : Option Date) : Date := agreed.getD (civilExpiry contract (.days 30))

/-! ## What the consumer owes -/

/-- Last day to send the goods back. [RDLEG:2007:1 art. 108] «a más tardar en el plazo de 14 días naturales a partir de la fecha en que comunique su decisión de desistimiento del contrato al empresario» -/
def returnDue (withdrawal : Date) : Date := civilExpiry withdrawal (.days 14)

/-- Cost of sending back. [RDLEG:2007:1 art. 108] «Salvo si el propio empresario se ofrece a recoger los bienes» «El consumidor y usuario sólo soportará los costes directos de devolución de los bienes, salvo si el empresario ha aceptado asumirlos o no le ha
    informado de que le corresponde asumir esos costes.» Goods of an off-premises contract that were delivered to his home and by their nature cannot go back by post the business collects at its own cost: `businessPaysOrCollects`. -/
def returnCost (cost : NatCents) (businessPaysOrCollects toldThatHePays : Bool) : NatCents := if businessPaysOrCollects || !toldThatHePays then 0 else cost

/-- Loss of value. [RDLEG:2007:1 art. 108] «El consumidor o usuario sólo será responsable de la disminución de valor de los bienes resultante de una manipulación de los mismos distinta a la necesaria para establecer su naturaleza, sus características o su
    funcionamiento. En ningún caso el consumidor o usuario será responsable de la disminución de valor de los bienes si el empresario no le ha informado de su derecho de desistimiento» -/
def lossOwed (lossFromExcessiveHandling : NatCents) (informed : Bool) : NatCents := if informed then lossFromExcessiveHandling else 0

/-- What he pays for a service begun at his express request, in proportion to the whole. `price` is the total agreed, or the market value if that total is excessive.
    [RDLEG:2007:1 art. 108] «En caso de que el precio total sea excesivo, el importe proporcional se calculará sobre la base del valor de mercado de la parte ya prestada del servicio.» «abonará al empresario un importe proporcional a la parte ya prestada del servicio en el momento en que haya informado al empresario del ejercicio del derecho de desistimiento, en relación con el objeto total del contrato» «El
    consumidor o usuario no asumirá ningún coste por» a service if «El empresario no haya facilitado información con arreglo al artículo 97.1.j) o l)» or «El consumidor o usuario no haya solicitado expresamente que la prestación del servicio se inicie durante el
    plazo de desistimiento»; nothing else is owed: «Con excepción de lo dispuesto en el artículo 107.2, y en este artículo, el consumidor y usuario no incurrirá en ninguna responsabilidad» -/
def serviceOwed (price : NatCents) (rendered whole : Nat) (informed expressRequest : Bool) : NatCents :=
  if informed && expressRequest then price * min rendered whole / whole else 0

theorem service_owed_at_most_price (price : NatCents) (r w : Nat) (i e : Bool) (hw : 0 < w) : serviceOwed price r w i e ≤ price := by
  unfold serviceOwed; split
  · calc price * min r w / w ≤ price * w / w := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
      _ = price := Nat.mul_div_cancel _ hw
  · exact Nat.zero_le _

/-- A business that does not inform loses everything it could charge after a withdrawal: return, loss of value and service rendered. -/
theorem silence_costs_the_business (cost loss price : NatCents) (r w : Nat) (e : Bool) :
    returnCost cost false false = 0 ∧ lossOwed loss false = 0 ∧ serviceOwed price r w false e = 0 := by simp [returnCost, lossOwed, serviceOwed]

/-- Which paragraph of art. 108 sets the proportional price of a service begun early. [RDLEG:2007:1 art. 108] «En caso de desistimiento del contrato, el consumidor o usuario se abstendrá de utilizar el contenido o servicio digital y de ponerlo a disposición
    de terceros.» is paragraph 3, and the proportional price paragraph 4. -/
inductive Paragraph108 where
  | returnOfGoods | lossOfValue | noUseOfDigitalContent | proportionalPrice | noCost | noOtherLiability
  deriving DecidableEq, Repr

def Paragraph108.number : Paragraph108 → Nat
  | .returnOfGoods => 1 | .lossOfValue => 2 | .noUseOfDigitalContent => 3 | .proportionalPrice => 4 | .noCost => 5 | .noOtherLiability => 6

/-- FINDING: the duty to inform on the price of an early start points to the wrong paragraph. [RDLEG:2007:1 art. 97] «deberá abonar al empresario unos gastos razonables de conformidad con el artículo 108.3»; paragraph 3 is about digital content since the
    paragraphs were renumbered, and the payment is in paragraph 4. -/
theorem wrong_paragraph_in_97 : Paragraph108.number .proportionalPrice ≠ 3 ∧ Paragraph108.number .noUseOfDigitalContent = 3 := by decide

/-- If the goods are lost. [RDLEG:2007:1 art. 75] «cuando la imposibilidad de devolución le sea imputable, el consumidor y usuario responderá del valor de mercado que hubiera tenido la prestación en el momento del ejercicio del derecho de desistimiento, salvo que
    dicho valor fuera superior al precio de adquisición, en cuyo caso responderá de éste» If the business had not informed him of the right, the loss is attributable to him only when he lacked the care that he takes in his own affairs. The right itself remains. -/
def lostGoodsOwed (attributable : Bool) (marketValue price : NatCents) : NatCents := if attributable then min marketValue price else 0

/-! ## Linked contracts -/

/-- [RDLEG:2007:1 art. 77] «el ejercicio del derecho de desistimiento implicará al tiempo la resolución del crédito sin penalización alguna para el consumidor y usuario»
    [RDLEG:2007:1 art. 76-bis] «Sin perjuicio de lo dispuesto en el artículo 29 de la Ley 16/2011, de 24 de junio, de contratos de crédito al consumo, el ejercicio, por parte del consumidor y usuario de su derecho de desistimiento conforme a las disposiciones de
    esta ley, tendrá por efecto la extinción automática y sin coste alguno para el consumidor y usuario de todo contrato complementario, excepto en aquellos casos en que sean complementarios de contratos celebrados a distancia o fuera del establecimiento en los que, sin perjuicio de su extinción automática, el consumidor y usuario deberá asumir los costes previstos en los
    artículos 107.2 y 108 de esta norma»: there too the contract ends, only the costs of those articles remain. What was paid for it comes back within 14 days, and after that doubled: «podrá reclamar que se le pague el doble de la suma adeudada» -/
def linkedContractEnds (creditByBusinessOrByAgreementWithIt complementary : Bool) : Bool := creditByBusinessOrByAgreementWithIt || complementary

/-! ## The general period of arts. 68 to 79 -/

/-- Last day of a right of withdrawal that another law gives without rules of its own. [RDLEG:2007:1 art. 71] «El consumidor y usuario dispondrá de un plazo mínimo de catorce días naturales para ejercer el derecho de desistimiento.» «el plazo para su ejercicio
    finalizará doce meses después de la fecha de expiración del periodo de desistimiento inicial» «Si el deber de información y documentación se cumple durante el citado plazo de doce meses, el plazo legalmente previsto para el ejercicio del derecho de
    desistimiento empezará a contar desde ese momento.» [RDLEG:2007:1 art. 73] «El ejercicio del derecho de desistimiento no implicará gasto alguno para el consumidor y usuario.» [RDLEG:2007:1 art. 74] «El consumidor y usuario no tendrá que rembolsar
    cantidad alguna por la disminución del valor del bien, que sea consecuencia de su uso conforme a lo pactado o a su naturaleza, o por el uso del servicio.» -/
def generalWithdrawalEnds (start : Date) (informed : Option Date) : Date :=
  let initial := civilExpiry start (.days 14)
  let silent := civilExpiry initial (.months 12)
  match informed with
  | none => silent
  | some d => if d ≤ start then initial else if d ≤ silent then civilExpiry d (.days 14) else silent

/-- FINDING: the general and the special rule part when the information comes in the last fourteen days of the long period. In a distance sale it no longer changes the end, under art. 71 it opens fourteen new days. (This rests on the reading of `withdrawalEnds`
    that art. 105.2 counts its year from the start of the period.) -/
theorem information_at_the_very_end :
    withdrawalEnds 14 ⟨2025, 12, 1⟩ (some ⟨2026, 12, 14⟩) = ⟨2026, 12, 15⟩ ∧ generalWithdrawalEnds ⟨2025, 12, 1⟩ (some ⟨2026, 12, 14⟩) = ⟨2026, 12, 28⟩ := by decide

/-- Who answers. [RDLEG:2007:1 art. 113] «responderán solidariamente el empresario por cuya cuenta se actúe y el mandatario, comisionista o agente que hayan actuado en nombre propio» Reading adopted: the heading speaks of contracts off premises only, while the text names the duties of the whole title. -/
def agentLiable (offPremises inOwnName : Bool) : Bool := offPremises && inOwnName

end SpanishLaw.Business.DistanceContracts
