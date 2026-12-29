import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Carriage of goods by land

Ley 15/2009: consignment note, loading, waiting time, price and payment, liability of the carrier and its limits, reservations on delivery, limitation, removals. Luggage
of passengers on the road under Ley 16/1987.

COVERS L:2009:15 1-66
COVERS L:2009:15 10-bis, 67-79, da-7
COVERS L:1987:16 23
LEFT OUT L:2009:15 1-2, 4, 6-9: definitions; international carriage follows the treaties and the law of the Union first
LEFT OUT L:2009:15 5: how cooperatives of carriers contract with their members
LEFT OUT L:2009:15 10, 11, 12, 15, 16: contents, copies and electronic form of the consignment note, and written form of continuing contracts
LEFT OUT L:2009:15 10-bis: contents of the note, and that the price must cover the costs of the carrier, which only has sanctions of public law
LEFT OUT L:2009:15 17, 21, 23-27: fit vehicle, packing, papers, dangerous goods, inspection and refusal of packages; faults there are inputs of the liability
LEFT OUT L:2009:15 20: loading rules of special kinds of transport
LEFT OUT L:2009:15 19: compensation in proportion when the shipper hands over a part of the goods
LEFT OUT L:2009:15 22: that a higher sum for waiting can be agreed expressly
LEFT OUT L:2009:15 75: the other risks of a removal, which work as in general carriage
LEFT OUT L:1987:16 da-13: the listed cases in which a driver may load
LEFT OUT L:2009:15 28-32, 34-36, 44, 45: orders during the journey, obstacles, inspection by experts, deposit and sale of the goods
LEFT OUT L:2009:15 33: times of delivery by rail
LEFT OUT L:2009:15 38: formula of the administration for the price of fuel; the new price is an input
LEFT OUT L:2009:15 39: partial performance caused by the shipper, and price if none was agreed
LEFT OUT L:2009:15 41: abusive terms of payment under the act on late payment
LEFT OUT L:2009:15 43: extension of a contract for a fixed time
LEFT OUT L:2009:15 48: that the presumptions for removals add to it
LEFT OUT L:2009:15 59: goods that turn up again
LEFT OUT L:2009:15 61: supplements for a declared value
LEFT OUT L:2009:15 65: choice of the carrier to sue is given; the end of that choice by a lawsuit is not modelled
LEFT OUT L:2009:15 67-70: carriage by several modes when the place of the damage is known, or another mode than agreed was used
LEFT OUT L:2009:15 71-74: services and papers of a removal
LEFT OUT L:2009:15 79: interruption by the rules of commerce, partial acceptance and recourse between carriers
LEFT OUT L:1987:16 23: passengers by train, and breach of formalities of public law; the law of the Union on passengers is not read here

The limits hang on the public income index per day (IPREM), an input here in cents.
-/

namespace SpanishLaw.Civil.Carriage

open SpanishLaw.Core

/-! ## Agreement and consignment note -/

/-- Parts of the act. -/
inductive Part where
  | general
  /-- Chapter on the liability of the carrier. -/
  | liability
  /-- Chapter on removals. -/
  | removals
  | fuelRevision
  deriving DecidableEq, Repr

/-- Whether the parties can agree otherwise. General terms can only do so if they are better for the one who adheres. Rules of the general part
    that set a limit of their own to an agreement (loading, waiting money, term of payment) are given with that limit below. The chapter on
    liability is closed downwards only: a higher limit can be agreed (art. 61).
    [L:2009:15 art. 3] «Salvo expresa estipulación contraria de esta ley o de la legislación especial aplicable, las partes podrán excluir
    determinados contenidos de esta ley mediando el correspondiente pacto. También podrá ser así, respecto de las condiciones generales de los
    contratos de transportes cuando sus obligaciones resulten más beneficiosas para el adherente.»
    [L:2009:15 art. 46] «Las cláusulas contractuales que pretendan reducir o aminorar el régimen de responsabilidad del porteador previsto en
    esta ley, serán ineficaces y se tendrán por no puestas.»
    [L:2009:15 art. 78] «Las normas de este capítulo tienen carácter imperativo.»
    [L:2009:15 art. 38] «El pacto en contrario a lo dispuesto en este artículo se considerará nulo.» -/
def Part.maySetAside (p : Part) (inGeneralTerms betterForAdherent : Bool) : Bool :=
  p == .general && (!inGeneralTerms || betterForAdherent)

/-- Whoever deals in transport as a business is the carrier himself. [L:2009:15 art. 5] «sólo podrán contratarlos en nombre propio.» Others can
    plead that they acted for somebody: «cuando se acredite que así se había hecho constar de forma expresa y suficiente en el momento de
    contratar, indicado la identidad de la persona en cuyo nombre se contrata, y que la intermediación se realizó con carácter gratuito.» -/
def boundInOwnName (transportBusiness saidForWhomAndFree : Bool) : Bool := transportBusiness || !saidForWhomAndFree

/-- When the note must be made out: with the carrier who drives, for each consignment above 150 euros by road; in other cases when one party asks
    for it.
    [L:2009:15 art. 10-bis] «En los contratos celebrados con el porteador efectivo deberá formalizarse una carta de porte, con efectos
    probatorios, por cada envío siempre que el precio del transporte sea superior a ciento cincuenta euros»
    [L:2009:15 art. 10] «Cualquiera de las partes del contrato podrá exigir a la otra que se extienda una carta de porte» -/
def noteRequired (withActualCarrier controlDocumentNeeded aPartyAsks : Bool) (price : NatCents) : Bool :=
  aPartyAsks || (withActualCarrier && controlDocumentNeeded && decide (euros 150 < price))

/-- The contract stands without it. [L:2009:15 art. 13] «La ausencia o irregularidad de la carta de porte prevista en el artículo 10 bis no
    producirá la inexistencia o la nulidad del contrato.» -/
def contractValid (_noteMade : Bool) : Bool := true

/-- What a note signed by both proves about the goods. [L:2009:15 art. 14] «La carta de porte firmada por ambas partes hará fe de la conclusión y
    del contenido del contrato, así como de la recepción de las mercancías por el porteador, salvo prueba en contrario. 2. En ausencia de
    anotación en la carta de porte, o en documento separado firmado por el porteador y el cargador o expedidor, de las reservas suficientemente
    motivadas del porteador, se presumirá que las mercancías y su embalaje están en el estado descrito en la carta de porte» -/
def presumedInDescribedState (signedByBoth reasonedReservation disproved : Bool) : Bool := signedByBoth && !reasonedReservation && !disproved

/-! ## Loading, waiting -/

inductive Operation where
  | loading | unloading | stowage | unstowage
  deriving DecidableEq, Repr

inductive Doer where
  | shipper | consignee | carrier
  deriving DecidableEq, Repr

/-- Who does it. `writtenBefore`: agreed in writing, before the vehicle came, that the carrier loads and unloads for a supplement;
    `stowageTaken`: he expressly took over the stowage. In parcel services loading is the carrier's unless agreed otherwise, and stowage always.
    [L:2009:15 art. 20] «serán por cuenta, respectivamente, del cargador y del destinatario, salvo que antes de la efectiva presentación del
    vehículo para su carga se haya pactado por escrito que corresponden al porteador contra el pago de un suplemento respecto del precio del
    transporte.» «salvo que expresamente se asuman por el porteador.» «las operaciones de carga y descarga, salvo que se pacte otra cosa, serán
    por cuenta del porteador. En esta clase de servicios, la estiba y desestiba de las mercancías corresponderán, en todo caso, al porteador.»
    Drivers of heavy vehicles may take part only in listed cases: [L:1987:16 art. da-13] «Los conductores de vehículos de transporte de
    mercancías de más de 7,5 toneladas de masa máxima autorizada no podrán participar en las operaciones de carga o descarga» «salvo en los
    siguientes supuestos» -/
def Operation.doer (o : Operation) (parcelService writtenBefore stowageTaken agreedNotCarrier : Bool) : Doer :=
  let other := match o with
    | .loading | .stowage => Doer.shipper
    | .unloading | .unstowage => Doer.consignee
  match o with
  | .loading | .unloading => if parcelService then (if agreedNotCarrier then other else .carrier) else if writtenBefore then .carrier else other
  | .stowage | .unstowage => if parcelService || stowageTaken then .carrier else other

/-- The one who loads bears the damage by loading; but the carrier bears bad stowage done on his instructions. [L:2009:15 art. 20] «el porteador
    responderá de los daños sufridos por las mercancías debidos a una estiba inadecuada cuando tal operación se haya llevado a cabo por el
    cargador siguiendo las instrucciones del porteador.» -/
def carrierBearsStowageDamage (doer : Doer) (onHisInstructions : Bool) : Bool := doer == .carrier || onHisInstructions

/-- Hours that count for the waiting money on one day: none for the first hour of the wait, each further hour begun, ten at most.
    [L:2009:15 art. 22] «Cuando el vehículo haya de esperar un plazo superior a una hora hasta que se concluya su carga o descarga, el porteador
    podrá exigir al cargador una indemnización en concepto de paralización.» «por cada hora o fracción de paralización, sin que se tenga en
    cuenta la primera hora ni se computen más de diez horas diarias por este concepto.» -/
def hoursCounted (minutes : Nat) (firstDay : Bool) : Nat :=
  min 10 (((if firstDay then minutes - 60 else minutes) + 59) / 60)

/-- Waiting money for the day `n` of the wait (from 1), if no higher one was agreed.
    [L:2009:15 art. 22] «una indemnización en cuantía equivalente al Indicador Público de Renta de Efectos Múltiples/día multiplicado por 2» «el
    segundo día será indemnizado en cuantía equivalente a la señalada para el primer día incrementada en un 25 por ciento. Cuando la paralización
    del vehículo fuese superior a dos días, el tercer día y siguientes serán indemnizados en cuantía equivalente a la señalada para el primer día
    incrementada en un 50 por ciento.»
    Reading adopted: the increase is taken on the money of the hours of that day. The same measure serves when a professional vehicle stands
    still for any cause that is not the carrier's: [L:2009:15 art. da-7] «se utilizará como un criterio de referencia el establecido en el
    artículo 22.3 de esta ley.» -/
def waitingMoney (indexPerDay : NatCents) (n minutes : Nat) : NatCents :=
  2 * indexPerDay * hoursCounted minutes (n == 1) * (if n ≤ 1 then 100 else if n = 2 then 125 else 150) / 100

/-- With an index of 20 euros a day: an hour costs nothing, an hour and ten minutes 40 euros, a whole first day 400, the third day 600. -/
theorem waiting_example :
    waitingMoney (euros 20) 1 60 = 0 ∧ waitingMoney (euros 20) 1 70 = euros 40 ∧ waitingMoney (euros 20) 1 1440 = euros 400 ∧ waitingMoney (euros 20) 3 1440 = euros 600 := by decide

/-- What the carrier or the shipper does when the other fails at the start.
    [L:2009:15 art. 18] «el cargador podrá desistir de la expedición de que se trate y buscar inmediatamente otro porteador.»
    [L:2009:15 art. 19] «En caso de incumplimiento, el cargador le indemnizará en cuantía equivalente al precio del transporte previsto, o bien
    le ofrecerá la realización de un transporte de similares características que se encuentre inmediatamente disponible.» -/
def shipperOwesForNoGoods (price : NatCents) (offersSimilarTransportAtOnce : Bool) : NatCents := if offersSimilarTransportAtOnce then 0 else price

/-! ## Price -/

/-- Who owes the price; the shipper stays liable behind a consignee who took it on.
    [L:2009:15 art. 37] «Cuando nada se haya pactado expresamente, se entenderá que la obligación del pago del precio del transporte y demás
    gastos corresponde al cargador. 2. Cuando se haya pactado el pago del precio del transporte y los gastos por el destinatario, éste asumirá
    dicha obligación al aceptar las mercancías. No obstante, el cargador responderá subsidiariamente en caso de que el destinatario no pague.» -/
def shipperPays (agreedOnConsignee consigneeAccepted consigneePays : Bool) : Bool := !(agreedOnConsignee && consigneeAccepted) || !consigneePays

/-- Price of carriage by road after a change of the price of fuel, up or down, between the contract and the journey. Text since 16 April 2026; the
    decree-law that brought it has no rule on older contracts. `changeBps`: size of the change of the price of fuel. `revised`: by the formula of the administration.
    `lowerThreshold`: lower threshold agreed in writing, in basis points. In a continuing contract every change counts.
    [L:2009:15 art. 38] «La previsión del apartado anterior se aplicará, en todo caso y de forma automática, siempre que el precio del
    combustible hubiera experimentado una variación igual o superior al 5 por ciento, salvo que, expresamente y por escrito, se hubiera pactado
    un umbral menor previa o simultáneamente a la celebración del contrato.» «independientemente del porcentaje en el que hubiera variado el
    precio del combustible.» -/
def priceDue (agreed revised : NatCents) (changeBps : BasisPoints) (lowerThreshold : Option BasisPoints) (continuing : Bool) : NatCents :=
  if continuing || decide (min 500 (lowerThreshold.getD 500) ≤ changeBps) then revised else agreed

/-- Whether a higher threshold helps: it never does. -/
theorem higher_threshold_is_void (a r : NatCents) (c t : BasisPoints) (h : 500 ≤ t) : priceDue a r c (some t) false = priceDue a r c none false := by
  have : min 500 t = 500 := Nat.min_eq_left h
  simp [priceDue, this]

/-- Last day before default in payment. `invoice`: day of receipt of the invoice; `doubtful`: its day is in doubt, or the payer makes the invoice
    himself.
    [L:2009:15 art. 41] «el obligado al pago del transporte incurrirá en mora en el plazo de treinta días» «Cuando la fecha de recibo de la
    factura o la solicitud de pago equivalente se preste a duda, así como en todos los casos de autofacturación por parte del obligado al pago,
    los treinta días anteriormente señalados se computarán desde la fecha de entrega de las mercancías en destino.» -/
def payBy (invoice delivery : Date) (doubtful : Bool) : Date := civilExpiry (if doubtful then delivery else invoice) (.days 30)

/-- Whether an agreed longer term stands. General terms that can only be taken or left cannot lengthen it, and sixty days are the most by the act
    on late payment.
    [L:2009:15 art. 41] «El pacto en contrario se considerará nulo en todos aquellos casos en que tenga un contenido abusivo en perjuicio del
    porteador» «Asimismo, carecerá de efecto el pacto en contrario cuando se contenga en unas condiciones generales respecto de las que la parte
    que no las ha propuesto sólo puede mostrar su aceptación o rechazo global.»
    [L:2004:3 art. 4] «podrán ser ampliados mediante pacto de las partes sin que, en ningún caso, se pueda acordar un plazo superior a 60 días
    naturales.» -/
def longerTermStands (days : Nat) (inTakeItOrLeaveItTerms abusive : Bool) : Bool := decide (days ≤ 60) && !inTakeItOrLeaveItTerms && !abusive

/-- Right to keep the goods, and the last day to ask for deposit and sale. [L:2009:15 art. 40] «el porteador podrá negarse a entregar las
    mercancías a no ser que se le garantice el pago mediante caución suficiente.» «en el plazo máximo de diez días desde que se produjo el
    impago.» -/
def mayRetain (unpaid securityGiven : Bool) : Bool := unpaid && !securityGiven
def askForSaleBy (unpaidSince : Date) : Date := civilExpiry unpaidSince (.days 10)

/-- Cash on delivery: what the carrier who did not collect owes to the shipper, and when he hands over what he collected.
    [L:2009:15 art. 42] «El porteador que entregue la mercancía sin cobrar la cantidad pactada responderá frente al cargador hasta el importe del
    reembolso, sin perjuicio de su derecho de repetir contra el destinatario.» «en el plazo de diez días, salvo que se haya pactado otro mayor.» -/
def owesUncollected (toCollect collected : NatCents) : NatCents := toCollect - collected
def handOverBy (collected : Date) (agreedDays : Option Nat) : Date := civilExpiry collected (.days (max 10 (agreedDays.getD 10)))

/-- End of a continuing contract without a term. [L:2009:15 art. 43] «con un plazo de antelación razonable, que en ningún caso podrá ser inferior
    a treinta días naturales.» -/
def earliestEnd (notice : Date) : Date := notice.addDays 30

/-! ## Liability of the carrier -/

/-- What the carrier can prove. -/
inductive Cause where
  | unexplained
  | faultOfShipperOrConsignee
  | theirInstruction (causedByCarrierNegligence : Bool)
  | inherentVice
  | unavoidable
  | defectOfVehicle
  deriving DecidableEq, Repr

/-- [L:2009:15 art. 47] «El porteador responderá de la pérdida total o parcial de las mercancías, así como de las averías que sufran, desde el
    momento de su recepción para el transporte hasta el de su entrega en destino. Asimismo, el porteador responderá de los daños derivados del
    retraso en la ejecución del transporte» «El porteador responderá de los actos y omisiones de los auxiliares, dependientes o independientes, a
    cuyos servicios recurra para el cumplimiento de sus obligaciones.»
    [L:2009:15 art. 48] «si prueba que la pérdida, la avería o el retraso han sido ocasionados por culpa del cargador o del destinatario, por una
    instrucción de éstos no motivada por una acción negligente del porteador, por vicio propio de las mercancías o por circunstancias que el
    porteador no pudo evitar y cuyas consecuencias no pudo impedir. 2. En ningún caso podrá alegar como causa de exoneración los defectos de los
    vehículos empleados para el transporte.» -/
def Cause.frees : Cause → Bool
  | .unexplained | .defectOfVehicle => false
  | .faultOfShipperOrConsignee | .inherentVice | .unavoidable => true
  | .theirInstruction n => !n

/-- Typical risks for which a likely link is enough. -/
inductive Risk where
  | openVehicleAgreed | badPacking | handledByShipperOrConsignee | delicateNature | badMarking
  /-- `usualMeasures`: the carrier took them and followed the special instructions. -/
  | liveAnimals (usualMeasures : Bool)
  /-- Delicate nature of the goods in a vehicle with controlled temperature or humidity. -/
  | natureInConditionedVehicle (usualMeasures : Bool)
  deriving DecidableEq, Repr

/-- Whether loss or damage is presumed to come from the risk, so that the carrier is free. The claimant can prove the contrary. Not for delay.
    [L:2009:15 art. 49] «El porteador quedará exonerado de responsabilidad cuando pruebe que, atendidas las circunstancias del caso concreto, la
    pérdida o avería han podido resultar verosímilmente de alguno de los siguientes riesgos» «No obstante, el legitimado para reclamar podrá
    probar que el daño no fue causado, en todo o en parte, por ninguno de tales riesgos.»
    [L:2009:15 art. 50] «cuando pruebe que, teniendo en cuenta las circunstancias del transporte, ha adoptado las medidas que normalmente le
    incumben y ha seguido las instrucciones especiales que le pudieran haber sido impartidas.»
    [L:2009:15 art. 51] «cuando pruebe que ha tomado las medidas que le incumbían en relación con la elección, mantenimiento y empleo de las
    instalaciones del vehículo» -/
def Risk.presumedCause (r : Risk) (likely contraryProven : Bool) : Bool :=
  likely && !contraryProven && match r with
    | .liveAnimals m | .natureInConditionedVehicle m => m
    | _ => true

/-- With two causes he answers for his part. [L:2009:15 art. 48] «sólo responderá en la medida en que esta última haya contribuido a la
    producción del daño.» -/
def carriersPart (damage : NatCents) (hisPercent : Nat) : NatCents := damage * min hisPercent 100 / 100

/-- When the consignee can refuse all that arrives: the rest is of no use to him without the missing part, or damage makes the goods useless for
    sale or consumption.
    [L:2009:15 art. 54] «cuando le sea entregada tan sólo una parte de las que componen el envío y pruebe que no puede usarlas sin las no
    entregadas.» «cuando las mismas hagan que las mercancías resulten inútiles para su venta o consumo» -/
def mayRefuseAll (partUselessWithoutRest damagedBeyondUse : Bool) : Bool := partUselessWithoutRest || damagedBeyondUse

/-- When goods not delivered count as lost: the first day after which they can. [L:2009:15 art. 54] «También podrán considerarse perdidas las
    mercancías cuando hayan transcurrido veinte días desde la fecha convenida para la entrega sin que ésta se haya efectuado; o, a falta de
    plazo, cuando hubiesen transcurrido treinta días desde que el porteador se hizo cargo de las mercancías.» -/
def lostAfter (agreedDelivery : Option Date) (takenOver : Date) : Date := match agreedDelivery with
  | some d => civilExpiry d (.days 20)
  | none => civilExpiry takenOver (.days 30)

/-- Damaged goods: the fall in value between the sound and the damaged goods at the place and time of taking over, never more than for the loss
    of the damaged part.
    [L:2009:15 art. 53] «La indemnización equivaldrá a la diferencia entre el valor de las mercancías en el momento y lugar en que el porteador
    las recibió para su transporte y el valor que esas mismas mercancías habrían tenido con las averías en idéntico tiempo y lugar.» «la
    indemnización no podrá exceder de la cantidad que correspondería en caso de pérdida de la parte depreciada.» -/
def fallInValue (sound damaged : NatCents) : NatCents := sound - damaged

/-- Market value of goods sold just before the journey, if nothing else is agreed or proved: price of the invoice without the carriage.
    [L:2009:15 art. 55] «El valor de las mercancías se determinará atendiendo al precio de mercado o, en su defecto, al valor de mercancías de su
    misma naturaleza y calidad. En caso de que las mercancías hayan sido vendidas inmediatamente antes del transporte, se presumirá, salvo pacto
    en contrario, que su valor de mercado es el precio que aparece en la factura de venta, deducidos el precio y los demás costes del transporte
    que, en su caso, figuren en dicha factura.» -/
def presumedValue (invoicePrice carriageInInvoice : NatCents) : NatCents := invoicePrice - carriageInInvoice

/-- Conduct that takes away the limits: intent, or a conscious and wilful breach from which the damage followed of necessity.
    [L:2009:15 art. 62] «No se aplicarán las normas del presente capítulo que excluyan o limiten la responsabilidad del porteador o que inviertan
    la carga de la prueba, cuando el daño o perjuicio haya sido causado por él o por sus auxiliares, dependientes o independientes, con actuación
    dolosa o con una infracción consciente y voluntaria del deber jurídico asumido que produzca daños que, sin ser directamente queridos, sean
    consecuencia necesaria de la acción.» -/
structure Harm where
  /-- Value of the goods lost, or fall in value of the damaged ones, at the place and time of taking over. -/
  goods : Nat
  /-- Gross mass of the goods lost or damaged, in kilograms. -/
  grossMass : Nat
  /-- Proven harm by delay. -/
  delay : Nat
  deriving DecidableEq, Repr

/-- Limit for loss and damage. `declared`: value declared in the note against a supplement, which counts only if it is higher, or a higher limit
    agreed.
    [L:2009:15 art. 57] «La indemnización por pérdida o avería no podrá exceder de un tercio del Indicador Público de Renta de Efectos
    Múltiples/día por cada kilogramo de peso bruto de mercancía perdida o averiada.»
    [L:2009:15 art. 61] «el valor de las mercancías, que sustituirá al límite de indemnización previsto siempre que sea superior a él.» -/
def goodsLimit (indexPerDay grossMass : Nat) (declared : Option Nat) : Nat :=
  max (indexPerDay * grossMass / 3) (declared.getD 0)

/-- Compensation besides the price of the carriage. `totalLoss`: what would be due if everything were lost; it bounds the sum. `specialInterest`:
    proven harm up to the special interest declared.
    [L:2009:15 art. 52] «la cuantía de la indemnización vendrá determinada por el valor de las no entregadas, tomando como base el valor que
    tuvieran en el momento y lugar en que el porteador las recibió para su transporte.»
    [L:2009:15 art. 56] «En caso de retraso, se indemnizará el perjuicio que se pruebe que ha ocasionado dicho retraso.»
    [L:2009:15 art. 57] «2. La indemnización por los perjuicios derivados de retraso no excederá del precio del transporte. 3. En caso de
    concurrencia de indemnizaciones por varios de estos conceptos, el importe total a satisfacer por el porteador no superará la suma debida en
    caso de pérdida total de las mercancías.» -/
def compensation (h : Harm) (indexPerDay price totalLoss : Nat) (declared : Option Nat) (specialInterest : Nat) (limitsLost : Bool) : Nat :=
  if limitsLost then h.goods + h.delay + specialInterest
  else min totalLoss (min h.goods (goodsLimit indexPerDay h.grossMass declared) + min h.delay price) + specialInterest

/-- FINDING: the limit goes by weight and not by value. With an index of 20 euros a day a laptop of 1,000 euros that weighs two kilograms brings
    13.33 euros, besides the price of the carriage, if the carrier loses it without intent or wilful breach, unless the sender declared its value
    in the note or agreed a higher limit. [L:2009:15 art. 57] «por cada kilogramo de peso bruto» -/
theorem light_goods_are_unprotected :
    compensation ⟨euros 1000, 2, 0⟩ (euros 20) (euros 10) 1333 none 0 false = 1333 ∧
    compensation ⟨euros 1000, 2, 0⟩ (euros 20) (euros 10) (euros 1000) (some (euros 1000)) 0 false = euros 1000 := by decide

/-- For delay alone the customer never gets more than the price of the carriage, whatever he lost by it. -/
theorem delay_capped_by_price (mass i p t d : Nat) : compensation ⟨0, mass, d⟩ i p t none 0 false ≤ p := by
  simp only [compensation, Bool.false_eq_true, ite_false]
  omega

/-- What comes back besides: price and costs, in whole or in proportion, and reasonable costs of salvage; nothing else.
    [L:2009:15 art. 58] «En caso de pérdida o avería total, además de la indemnización a que haya lugar, serán reintegrados en su totalidad el
    precio del transporte y los demás gastos devengados con ocasión del mismo. Si la pérdida o avería es parcial, se reintegrarán a prorrata. 2.
    En ambos casos, los gastos de salvamento en que haya incurrido el cargador o destinatario se reintegrarán también, siempre que hayan sido
    razonables y proporcionados. 3. No se resarcirá ningún otro daño o perjuicio.» -/
def refunds (priceAndCosts lostPart whole reasonableSalvage : Nat) : Nat := priceAndCosts * lostPart / whole + reasonableSalvage

/-- The regime reaches every action, also one in tort and against the helpers. [L:2009:15 art. 63] «con independencia de cuál sea el
    procedimiento a través del que se ejercite o su fundamento contractual o extracontractual, tanto si se hace valer frente al porteador como si
    se dirige contra sus auxiliares.» -/
def limitsApplyTo (_inTort _againstHelper : Bool) : Bool := true

/-- Carriers one after the other under one note: who can be sued. [L:2009:15 art. 65] «únicamente podrán dirigirse contra el primer porteador,
    contra el último o contra el que haya ejecutado la parte del transporte en cuyo curso se ha producido el hecho en que se fundamenta la
    acción.» Among themselves the one at fault bears it: [L:2009:15 art. 66] «Cuando el hecho causante del daño sea imputable a un único
    porteador, éste habrá de soportar el coste total de la indemnización.» All answer for the whole: [L:2009:15 art. 64] «todos ellos responderán
    de la ejecución íntegra de éste» -/
def successiveCarrierSuable (isFirst isLast harmOnHisLeg : Bool) : Bool := isFirst || isLast || harmOnHisLeg

/-- Several modes of transport, place of the damage unknown. [L:2009:15 art. 68] «Cuando no pueda determinarse la fase del trayecto en que
    sobrevinieron los daños, la responsabilidad del porteador se decidirá con arreglo a lo establecido en la presente ley.» -/
def thisActGoverns (harmPlaceKnown onLandLeg : Bool) : Bool := !harmPlaceKnown || onLandLeg

/-! ## Reservations -/

inductive Complaint where
  | apparentDamage | hiddenDamage | delay
  deriving DecidableEq, Repr

/-- Last day for the written reservation of the consignee.
    [L:2009:15 art. 60] «El destinatario deberá manifestar por escrito sus reservas al porteador o a sus auxiliares describiendo de forma general
    la pérdida o avería en el momento de la entrega. En caso de averías y pérdidas no manifiestas, las reservas deberán formularse dentro de los
    siguientes siete días naturales a la entrega.» «en el plazo de veintiún días desde el siguiente al de la entrega de las mercancías al
    destinatario.»
    Reading adopted: the day after the delivery is the first of the twenty-one. -/
def Complaint.reserveBy (delivered : Date) : Complaint → Date
  | .apparentDamage => delivered
  | .hiddenDamage => civilExpiry delivered (.days 7)
  | .delay => civilExpiry delivered (.days 21)

/-- No reservation is needed after a common examination. [L:2009:15 art. 60] «La reserva no será necesaria cuando el porteador y el destinatario
    hayan examinado la mercancía conjuntamente y estuvieran de acuerdo sobre su estado y las causas que lo motivan.» -/
def reservationNeeded (examinedTogetherAndAgreed : Bool) : Bool := !examinedTogetherAndAgreed

/-- What silence does. -/
inductive Silence where
  /-- The goods are presumed to have been delivered as described; the consignee can prove the contrary. -/
  | burdenOfProof
  | claimLost
  deriving DecidableEq, Repr

/-- [L:2009:15 art. 60] «Cuando no se formulen reservas se presumirá, salvo prueba en contrario, que las mercancías se entregaron en el estado
    descrito en la carta de porte.» «El retraso tan sólo dará lugar a indemnización cuando se hayan dirigido reservas escritas al porteador» -/
def Complaint.silence : Complaint → Silence
  | .delay => .claimLost
  | _ => .burdenOfProof

/-- Days that count for hidden damage in a removal: all but Sundays and holidays, so Saturdays count.
    [L:2009:15 art. 77] «dentro de los siete días siguientes al de la entrega, descontando domingos y festivos.» -/
def removalDay (p : Place) (d : Date) : Bool := d.dayOfWeek != .sunday && !d.isNationalHoliday && !p.localHoliday d

def removalReserveBy (p : Place) (delivered : Date) (apparent : Bool) : Date :=
  if apparent then delivered else countDays (removalDay p) 60 7 delivered

/-- Whether the claim for damage in a removal is lost by silence.
    [L:2009:15 art. 77] «La acción por pérdida o avería de los bienes objeto de la mudanza se extingue si el destinatario no manifiesta por
    escrito sus reservas» «Lo dispuesto en el apartado anterior no se aplicará cuando el destinatario sea un consumidor y el porteador no le haya
    informado por escrito, de forma clara y destacada, antes de la entrega, acerca de la forma y plazos en que deberá manifestar las reservas así
    como de las consecuencias de su ausencia.» -/
def removalClaimLost (reservedInTime consumer informedInWriting : Bool) : Bool := !reservedInTime && !(consumer && !informedInWriting)

/-- Delivered on Monday 1 June 2026: hidden damage until Tuesday the 9th. -/
theorem removal_example : removalReserveBy Place.plain ⟨2026, 6, 1⟩ false = ⟨2026, 6, 9⟩ := by decide

/-- FINDING: silence hurts the family that moves more than the merchant. Without a reservation in time the consignee of goods can still prove the
    damage; in a removal the claim is gone, unless the consumer was not told in writing. -/
theorem removal_is_harsher : Complaint.hiddenDamage.silence = .burdenOfProof ∧ removalClaimLost false true true = true := ⟨rfl, rfl⟩

/-- Limit in a removal: by the space needed, not by weight; none if the remover did not tell the customer that he can insure, and none for other
    goods of the customer, such as the walls of the flat. `volume`: in whole cubic metres. Whether intent takes this limit away too is not said:
    art. 62 speaks of the rules of its own chapter only, so it is not modelled.
    [L:2009:15 art. 76] «no podrá exceder de veinte veces el Indicador Público de Efectos Múltiples/día por cada metro cúbico del espacio de
    carga necesario para el cumplimiento del contrato. 2. Esta limitación de la responsabilidad no será de aplicación a los daños que, con
    ocasión de la mudanza, puedan sufrir bienes del cargador distintos de los transportados.»
    [L:2009:15 art. 74] «No será de aplicación la limitación de responsabilidad del porteador señalada en el artículo 76 cuando éste incumpla la
    obligación de información anteriormente reseñada.» -/
def removalCompensation (indexPerDay volume damage : Nat) (toldAboutInsurance goodsCarried : Bool) : Nat :=
  if toldAboutInsurance && goodsCarried then min damage (20 * indexPerDay * volume) else damage

/-- In a removal the remover loads and unloads. [L:2009:15 art. 74] «Las operaciones de carga y descarga, salvo que expresamente se pacte lo
    contrario, serán de cuenta del porteador.» -/
def removerLoads (expresslyAgreedOtherwise : Bool) : Bool := !expresslyAgreedOtherwise

/-- Risks that free the remover. [L:2009:15 art. 75] «c) Carga o descarga de bienes cuya dimensión o peso no sea adecuado para los medios de
    transporte acordados, siempre que el porteador haya avisado al cargador del riesgo de daños y éste hubiera insistido en la ejecución de la
    prestación.» -/
def oversizedPieceFrees (warned customerInsisted : Bool) : Bool := warned && customerInsisted

/-! ## Limitation -/

inductive Action where
  | partialLossDamageOrDelay (delivered : Date)
  | totalLoss (agreedDelivery : Option Date) (takenOver : Date)
  /-- Price, waiting money, cash on delivery and all others. -/
  | other (contract : Date) (couldBeRaised : Date)
  deriving DecidableEq, Repr

/-- Day from which the time runs.
    [L:2009:15 art. 79] «a) En las acciones de indemnización por pérdida parcial o avería en las mercancías o por retraso, desde su entrega al
    destinatario. b) En las acciones de indemnización por pérdida total de las mercancías, a partir de los veinte días de la expiración del plazo
    de entrega convenido o, si no se ha pactado plazo de entrega, a partir de los treinta días del momento en que el porteador se hizo cargo de
    la mercancía. c) En todos los demás casos, incluida la reclamación del precio del transporte, de la indemnización por paralizaciones o
    derivada de la entrega contra reembolso y de otros gastos del transporte, transcurridos tres meses a partir de la celebración del contrato de
    transporte o desde el día en que la acción pudiera ejercitarse, si fuera posterior.» -/
def Action.start : Action → Date
  | .partialLossDamageOrDelay d => d
  | .totalLoss a t => lostAfter a t
  | .other c r => Date.max (civilExpiry c (.months 3)) r

/-- First written claim: received, and the day on which it was refused in writing with the papers sent back. -/
structure WrittenClaim where
  received : Date
  refused : Option Date
  deriving DecidableEq, Repr

/-- Last day for the lawsuit; `none` while a written claim is not refused. A claim received before the time began to run stops it only from its
    beginning. A second claim with the same object does not suspend again.
    [L:2009:15 art. 79] «Las acciones a las que pueda dar lugar el transporte regulado en esta ley prescribirán en el plazo de un año. Sin
    embargo, en el caso de que tales acciones se deriven de una actuación dolosa o con una infracción consciente y voluntaria del deber jurídico
    asumido que produzca daños que, sin ser directamente queridos, sean consecuencia necesaria de la acción, el plazo de prescripción será de dos
    años.» «Sin perjuicio de ello, la reclamación por escrito suspenderá la referida prescripción, reanudándose su cómputo sólo a partir del
    momento en que el reclamado rechace la reclamación por escrito y devuelva los documentos que, en su caso, acompañaron a la reclamación. Una
    reclamación posterior que tenga el mismo objeto no suspenderá nuevamente la prescripción.» -/
def Action.until_ (a : Action) (wilful : Bool) (claim : Option WrittenClaim) : Option Date :=
  let last := civilExpiry a.start (.years (if wilful then 2 else 1))
  match claim with
  | none => some last
  | some c => if last < c.received then some last else match c.refused with
    | none => none
    | some r => some (last.addDays (r.toEpochDays - (Date.max a.start c.received).toEpochDays))

/-- Delivered damaged on 10 January 2026, claimed in writing on 1 February, refused on 3 March (30 days): last day 9 February 2027. -/
theorem limitation_example :
    (Action.partialLossDamageOrDelay ⟨2026, 1, 10⟩).until_ false (some ⟨⟨2026, 2, 1⟩, some ⟨2026, 3, 3⟩⟩) = some ⟨2027, 2, 9⟩ := by decide

/-- FINDING: a carrier who does not answer a written claim, or keeps the papers, stops the time against himself for good. [L:2009:15 art. 79]
    «reanudándose su cómputo sólo a partir del momento en que el reclamado rechace la reclamación por escrito» -/
theorem unanswered_claim_never_expires (a : Action) (w : Bool) (r : Date) (h : ¬ civilExpiry a.start (.years (if w then 2 else 1)) < r) :
    a.until_ w (some ⟨r, none⟩) = none := by simp [Action.until_, h]

/-! ## Luggage of passengers on the road -/

/-- What the bus company owes for a piece of luggage lost or damaged. `underUnionRules`: harm by an accident, in carriage within the regulation of
    the Union on bus passengers; any other case has the lower limit. `better`: higher sum agreed.
    [L:1987:16 art. 23] «salvo que expresamente se pacten unas cuantías o condiciones más favorables para el viajero, estará limitada a 1.200
    euros por pieza de equipaje» «En cualquier otro supuesto, la responsabilidad por los daños o pérdidas que sufran los equipajes estará
    limitada, salvo que expresamente se pacten unas cuantías o condiciones más favorables para el viajero, a 450 euros por pieza.» -/
def luggage (damage : NatCents) (underUnionRules : Bool) (better : Option NatCents) : NatCents :=
  let limit := if underUnionRules then euros 1200 else euros 450
  min damage (max limit (better.getD limit))

/-- Hand luggage is watched by the passenger; the company answers if its liability is proved, or if all had left the bus at a stop and the driver
    did not lock it.
    [L:1987:16 art. 23] «serán de su cuenta los daños que éstos puedan sufrir mientras se encuentren a bordo del vehículo, salvo que pruebe la
    responsabilidad de la empresa transportista» «En todo caso, se considerará responsable a la empresa transportista de la posible pérdida o
    deterioro de los bultos de mano ocurrida en algún momento en que, con ocasión de una parada, todos los ocupantes hubieran abandonado el
    vehículo sin que, inmediatamente después, el conductor hubiera cerrado las puertas de acceso al mismo.» -/
def handLuggage (provenFaultOfCompany allLeftAtStop doorsLockedAtOnce : Bool) : Bool := provenFaultOfCompany || (allLeftAtStop && !doorsLockedAtOnce)

end SpanishLaw.Civil.Carriage
