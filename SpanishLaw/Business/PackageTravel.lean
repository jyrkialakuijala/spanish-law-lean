import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Package travel and linked travel arrangements

What a package (*viaje combinado*) and a linked arrangement (*servicios de viaje vinculados*) are, changes of price and services, withdrawal before departure, liability during the trip, damages and
limitation, under Book IV of the consumer code. The rights of air, rail, ship and coach passengers come from European regulations and are not here.

COVERS RDLEG:2007:1 150-165, 167-169
LEFT OUT RDLEG:2007:1 151: definitions of the single services; rental vehicles by reference to other rules; lodging as part of transport
LEFT OUT RDLEG:2007:1 153, 155, 156: the lists of information and of the contents of the contract; copy of the contract; proof of the information
LEFT OUT RDLEG:2007:1 161: alternative arrangements when a significant part of the services cannot be performed; longer periods of lodging under European rules on passengers; recourse against third persons
LEFT OUT RDLEG:2007:1 162: limits of liability by international conventions
LEFT OUT RDLEG:2007:1 163: how the retailer passes on complaints; help in difficulty
LEFT OUT RDLEG:2007:1 164, 165, 167: kinds and amount of the financial security, set by the authorities
LEFT OUT RDLEG:2007:1 168: forms of the information
LEFT OUT RDLEG:2007:1 170: penalties under the laws on tourism
-/

namespace SpanishLaw.Business.PackageTravel

open SpanishLaw.Core

/-! ## What a package is -/

/-- Kinds of travel services in one trip. -/
structure Services where
  transport : Bool
  lodging : Bool
  vehicleRental : Bool
  /-- Another tourist service that is not part of the three. -/
  other : Bool
  /-- The other services make up this share of the value, in basis points. -/
  otherShare : BasisPoints
  /-- They were advertised as an essential feature or are one for another reason. -/
  otherEssential : Bool
  /-- They were chosen only after the trip had begun. -/
  otherChosenAfterStart : Bool
  deriving DecidableEq, Repr

def Services.mainKinds (s : Services) : Nat := s.transport.toNat + s.lodging.toNat + s.vehicleRental.toNat

/-- Whether there are two kinds of services that count.
    [RDLEG:2007:1 art. 151] «la combinación de, al menos, dos tipos de servicios de viaje a efectos del mismo viaje o vacación» «no se considerará un viaje combinado si estos servicios turísticos no representan una proporción igual o superior al veinticinco por ciento del valor de la combinación y no se anuncian o no constituyen por alguna
    otra razón una característica esencial de la combinación, o si solo han sido seleccionados y contratados después de que se haya iniciado la ejecución de un servicio de viaje contemplado en los mencionados apartados» -/
def Services.combined (s : Services) : Bool :=
  decide (2 ≤ s.mainKinds) || (decide (s.mainKinds = 1) && s.other && (decide (2500 ≤ s.otherShare) || s.otherEssential) && !s.otherChosenAfterStart)

/-- The same test for linked arrangements: small extra services do not count, but there it is no matter that they were chosen after the trip had begun. [RDLEG:2007:1 art. 151] «no constituirán servicios de viaje vinculados si estos últimos no representan una proporción igual o superior al veinticinco por ciento del valor de la combinación y no
    se anuncian o no constituyen por alguna otra razón una característica esencial del viaje o vacación» -/
def Services.combinedForLinked (s : Services) : Bool :=
  decide (2 ≤ s.mainKinds) || (decide (s.mainKinds = 1) && s.other && (decide (2500 ≤ s.otherShare) || s.otherEssential))

/-- How the services were sold. -/
structure Sale where
  /-- One business put them together before a single contract. -/
  singleContract : Bool
  /-- One point of sale, all chosen before he agreed to pay. -/
  onePointOfSaleBeforePaying : Bool
  inclusivePrice : Bool
  calledPackage : Bool
  /-- A contract that lets him choose among kinds of services afterwards. -/
  choiceAfterContract : Bool
  /-- Linked booking online: name, payment data and e-mail address were passed on and the second contract came so many minutes after the confirmation of the first. -/
  dataPassedOnAfter : Option Nat
  /-- One visit or contact, each service chosen and paid separately. -/
  oneVisitSeparatePayment : Bool
  /-- Another business was brought in specifically, so many minutes after the confirmation. -/
  targetedSecondContractAfter : Option Nat
  deriving DecidableEq, Repr

private def within24h : Option Nat → Bool
  | some m => decide (m ≤ 1440)
  | none => false

/-- [RDLEG:2007:1 art. 151] «son combinados por un solo empresario, incluso a petición o según la selección del viajero, antes de que se celebre un único contrato por la totalidad de los servicios» «son contratados en un único punto de venta y seleccionados antes de que el viajero acepte pagar» «son ofrecidos, vendidos o facturados a un precio a tanto alzado
    o global» «son anunciados o vendidos como «viaje combinado» o bajo una denominación similar» «son transmitidos por el empresario con el que se celebra el primer contrato a otro u otros empresarios con quienes se celebra otro contrato, a más tardar veinticuatro horas después de la confirmación de la reserva del primer servicio de viaje» -/
def Sale.isPackageSale (s : Sale) : Bool :=
  s.singleContract || s.onePointOfSaleBeforePaying || s.inclusivePrice || s.calledPackage || s.choiceAfterContract || within24h s.dataPassedOnAfter

inductive Kind where
  | package | linked | separate
  deriving DecidableEq, Repr

/-- Linked arrangements are what is left: [RDLEG:2007:1 art. 151] «sin constituir un viaje combinado, den lugar a la celebración de contratos distintos con cada uno de los prestadores individuales de servicios de viaje, si un empresario facilita» «con ocasión de una única visita o contacto con su punto de venta, la selección y el pago separado de cada servicio de
    viaje por parte de los viajeros» «la contratación de al menos un servicio de viaje adicional con otro empresario, siempre que tenga lugar a más tardar veinticuatro horas después de la confirmación de la reserva del primer servicio de viaje» -/
def kind (v : Services) (s : Sale) : Kind :=
  if v.combined && s.isPackageSale then .package
  else if v.combinedForLinked && (s.oneVisitSeparatePayment || within24h s.targetedSecondContractAfter) then .linked
  else .separate

/-- Hotel with a concert ticket: a package only if the ticket makes up a quarter of the value or is an essential feature. -/
theorem quarter_rule :
    let sale : Sale := ⟨true, false, false, false, false, none, false, none⟩
    kind ⟨false, true, false, true, 2500, false, false⟩ sale = .package ∧ kind ⟨false, true, false, true, 2499, false, false⟩ sale = .separate ∧
    kind ⟨false, true, false, true, 100, true, false⟩ sale = .package ∧ kind ⟨true, true, false, false, 0, false, false⟩ sale = .package := by decide

/-- An online booking of the hotel after the flight: with the traveller's data passed on it is a package, by a targeted link only a linked arrangement, after 24 hours neither. -/
theorem click_through :
    let v : Services := ⟨true, true, false, false, 0, false, false⟩
    kind v ⟨false, false, false, false, false, some 1440, false, none⟩ = .package ∧ kind v ⟨false, false, false, false, false, none, false, some 60⟩ = .linked ∧
    kind v ⟨false, false, false, false, false, some 1441, false, some 1441⟩ = .separate := by decide

/-- Trips that the book does not govern. [RDLEG:2007:1 art. 150] «La regulación establecida en este libro no será de aplicación a» «Los viajes combinados y los servicios de viaje vinculados de duración inferior a veinticuatro horas, a menos que se incluya el alojamiento» «de manera ocasional, sin reiteración en un mismo año y sin ánimo de lucro, siempre que vayan dirigidos única y exclusivamente a los miembros de la entidad que lo organiza y no al público en general y no se utilicen medios publicitarios para su promoción, ni sean de general conocimiento» «contratados sobre la base de un convenio
    general para la organización de viajes de negocios» A business traveller without such an agreement is protected. -/
def governed (hours : Nat) (withLodging occasionalForMembersNonProfit generalBusinessTravelAgreement : Bool) : Bool :=
  (decide (24 ≤ hours) || withLodging) && !occasionalForMembersNonProfit && !generalBusinessTravelAgreement

/-- Saying that one is only an intermediary does not help. [RDLEG:2007:1 art. 150] «aunque declaren que actúan exclusivamente como prestadores de un servicio de viaje, como intermediarios o en cualquier otra calidad» -/
def disclaimerHelps : Bool := false

/-! ## Before the trip -/

/-- Costs that were not named before the contract. [RDLEG:2007:1 art. 154] «el viajero no tendrá que soportarlos» What was told before becomes part of the contract: «formará parte integrante del contrato de viaje combinado y no se modificará salvo que las partes contratantes acuerden expresamente lo contrario» -/
def extraCostOwed (named : Bool) (cost : NatCents) : NatCents := if named then cost else 0

/-- Mistakes in the booking: technical defects of the system that can be laid to the business, and mistakes made while booking when it had agreed to arrange it. [RDLEG:2007:1 art. 152] «cuando el empresario haya aceptado gestionar la reserva de un viaje combinado» «El empresario no será responsable de los errores de reserva atribuibles al viajero o causados por circunstancias inevitables y extraordinarias.» -/
def answersForBookingError (technicalDefectOfItsSystem agreedToArrange byTraveller unavoidable : Bool) : Bool := (technicalDefectOfItsSystem || agreedToArrange) && !byTraveller && !unavoidable

/-- Last day to tell the organizer or the retailer that somebody else will travel.
    [RDLEG:2007:1 art. 157] «con una antelación razonable de al menos siete días naturales al inicio del viaje combinado» The new traveller must meet the conditions; both answer for the rest of the price: «responderán solidariamente de la cantidad pendiente de pago del precio acordado» -/
def transferNoticeBy (departure : Date) : Date := departure.addDays (-7)

/-- A rise of the price. -/
structure Rise where
  /-- The contract reserves it, with the way to compute it, and gives the right to a reduction too. -/
  reserved : Bool
  /-- Caused by fuel, taxes and fees of third persons, or exchange rates. -/
  allowedCause : Bool
  /-- Notified with reasons and computation on a durable medium on this day. -/
  notified : Date
  price : NatCents
  increase : NatCents
  deriving DecidableEq, Repr

inductive RiseEffect where
  | invalid
  | binds
  /-- He may accept or end the contract without penalty. -/
  | choice
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 158] «los precios únicamente podrán incrementarse si en el mismo se reserva expresamente esa posibilidad y se establece que el viajero tiene derecho a una reducción del precio conforme al apartado 4» «a más tardar veinte días naturales antes del inicio del viaje combinado» «excede del ocho por ciento del precio total del viaje combinado» -/
def Rise.effect (r : Rise) (departure : Date) : RiseEffect :=
  if r.reserved ∧ r.allowedCause ∧ r.notified ≤ departure.addDays (-20) then
    if 8 * r.price < 100 * r.increase then .choice else .binds
  else .invalid

theorem rise_examples :
    Rise.effect ⟨true, true, ⟨2027, 6, 11⟩, euros 1000, euros 80⟩ ⟨2027, 7, 1⟩ = .binds ∧ Rise.effect ⟨true, true, ⟨2027, 6, 11⟩, euros 1000, euros 81⟩ ⟨2027, 7, 1⟩ = .choice ∧
    Rise.effect ⟨true, true, ⟨2027, 6, 12⟩, euros 1000, euros 10⟩ ⟨2027, 7, 1⟩ = .invalid := by decide

/-- What comes back when the costs of art. 158.1 fall between contract and departure: only if the contract reserves a rise. [RDLEG:2007:1 art. 158] «Si el contrato estipula la posibilidad de aumentar los precios, el viajero tendrá derecho a una reducción del precio correspondiente a toda disminución de los costes» «tendrán derecho a deducir los gastos administrativos
    reales del reembolso debido al viajero» -/
def reductionOwed (contractReservesRise : Bool) (fallOfCosts realAdministrativeCosts : NatCents) : NatCents := if contractReservesRise then fallOfCosts - realAdministrativeCosts else 0

/-- Other changes by the organizer. [RDLEG:2007:1 art. 159] «El organizador no podrá modificar unilateralmente las cláusulas del contrato antes del inicio del viaje combinado, con excepción del precio de conformidad con el artículo 158, salvo que se haya reservado este derecho en el contrato, que el cambio sea insignificante y que el propio organizador o, en su caso, el minorista informen al viajero» -/
def minorChangeAllowed (reserved insignificant told : Bool) : Bool := reserved && insignificant && told

inductive Answer where
  | accepts | terminates | silent
  deriving DecidableEq, Repr

/-- After a substantial change he may accept or leave without penalty; silence means leaving. [RDLEG:2007:1 art. 159] «en el supuesto de que el viajero no notifique su decisión en el plazo indicado en la letra b) se entenderá que opta por resolver el contrato sin penalización alguna» -/
def stays : Answer → Bool
  | .accepts => true
  | _ => false

theorem silence_ends_the_contract : stays .silent = false := rfl

/-! ## Leaving before departure -/

/-- What he pays when he leaves before departure. `standard`: a reasonable standard penalty in the contract. `extraordinary`: unavoidable and extraordinary circumstances at the destination that affect the trip significantly.
    [RDLEG:2007:1 art. 160] «En cualquier momento anterior al inicio del viaje combinado el viajero podrá resolver el contrato» «En ausencia de una penalización tipo, el importe de la penalización por la resolución del contrato equivaldrá al precio del viaje combinado menos el ahorro de costes y los ingresos derivados de la utilización alternativa de los servicios de viaje.»
    «No obstante lo dispuesto en el apartado anterior, cuando concurran circunstancias inevitables y extraordinarias en el lugar de destino o en las inmediaciones que afecten de forma significativa a la ejecución del viaje combinado o al transporte de pasajeros al lugar de destino, el viajero tendrá derecho a resolver el contrato antes del inicio del mismo sin
    pagar ninguna penalización.» For contracts concluded off premises: «el viajero dispondrá de un plazo de catorce días para ejercer su derecho desistimiento del contrato de viaje combinado, sin necesidad de justificación». The text does not say when these fourteen days begin; whether he is within them is an input. -/
def penalty (standard : Option NatCents) (price saved reused : NatCents) (extraordinary offPremisesWithinFourteenDays : Bool) : NatCents :=
  if extraordinary || offPremisesWithinFourteenDays then 0 else standard.getD (price - (saved + reused))

theorem penalty_examples : penalty none (euros 1500) (euros 400) (euros 300) false false = euros 800 ∧ penalty (some (euros 500)) (euros 1500) 0 0 true false = 0 := by decide

/-- A penalty by the statutory computation is never more than the price. -/
theorem penalty_le_price (p s r : NatCents) (e o : Bool) : penalty none p s r e o ≤ p := by
  unfold penalty; split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

/-- Last day on which the organizer can cancel because too few travellers signed up; for trips under two days it is counted in hours (48), given here as two days. The contract may set an earlier limit.
    [RDLEG:2007:1 art. 160] «veinte días naturales antes del inicio del viaje combinado en el caso de los viajes de más de seis días de duración» «siete días naturales antes del inicio del viaje combinado en el caso de los viajes de entre dos y seis días de duración» «cuarenta y ocho horas antes del inicio del viaje combinado en el caso de viajes de menos de dos días de duración» -/
def tooFewNoticeBy (days : Nat) (departure : Date) : Date := departure.addDays (if 6 < days then -20 else if 2 ≤ days then -7 else -2)

/-- Whether the organizer owes damages when he cancels. [RDLEG:2007:1 art. 160] «El organizador podrá cancelar el contrato y reembolsar al viajero la totalidad de los pagos que este haya realizado, pero no será responsable de compensación adicional alguna si» «el organizador se ve en la imposibilidad de ejecutar el contrato por circunstancias inevitables y extraordinarias y se
    notifica la cancelación al viajero sin demora indebida antes del inicio del viaje combinado» -/
def cancelsWithoutDamages (tooFew : Bool) (days : Nat) (departure notified : Date) (unavoidableAndToldAtOnce : Bool) : Bool :=
  (tooFew && decide (notified ≤ tooFewNoticeBy days departure)) || unavoidableAndToldAtOnce

theorem cancel_examples :
    tooFewNoticeBy 7 ⟨2027, 7, 21⟩ = ⟨2027, 7, 1⟩ ∧ tooFewNoticeBy 6 ⟨2027, 7, 21⟩ = ⟨2027, 7, 14⟩ ∧ cancelsWithoutDamages true 7 ⟨2027, 7, 21⟩ ⟨2027, 7, 2⟩ false = false := by decide

/-- Last day of the refund in all these cases. [RDLEG:2007:1 art. 160] «en un plazo no superior a catorce días naturales después de la terminación del contrato de viaje combinado» [RDLEG:2007:1 art. 159] «en un plazo no superior a catorce días naturales a partir de la fecha de resolución del contrato» -/
def refundDue (ended : Date) : Date := civilExpiry ended (.days 14)

/-! ## During the trip -/

inductive Seller where
  | organizer | retailer
  deriving DecidableEq, Repr

/-- Whether a seller answers for a defect in the other's field. `handledComplaintProved` is `true` also when no complaint reached him. Both answer for their own; for the other's only if they did not handle the complaint.
    [RDLEG:2007:1 art. 161] «responderán frente al viajero del correcto cumplimiento de los servicios de viaje incluidos en el contrato en función de las obligaciones que les correspondan por su ámbito de gestión del viaje combinado, con independencia de que estos servicios los deban ejecutar ellos mismos u otros prestadores» «No obstante lo anterior, el viajero podrá dirigir las
    reclamaciones por el incumplimiento o cumplimiento defectuoso de los servicios que integran el viaje combinado indistintamente ante organizadores o minoristas» «La falta de gestión de la reclamación por parte del minorista supondrá que deberá responder de forma solidaria con el organizador» -/
def answers (who fieldOf : Seller) (handledComplaintProved : Bool) : Bool := decide (who = fieldOf) || !handledComplaintProved

/-- A retailer who lets the complaint lie answers for the organizer too. -/
theorem idle_retailer_answers : answers .retailer .organizer false = true ∧ answers .retailer .organizer true = false := by decide

/-- Whether he may put a defect right himself and ask for the cost. [RDLEG:2007:1 art. 161] «si el organizador o el minorista no subsanan la falta de conformidad en un plazo razonable establecido por el viajero, el propio viajero podrá hacerlo y solicitar el reembolso de los gastos necesarios. No será preciso que el viajero especifique un plazo límite si el organizador o, en su caso, el
    minorista se niegan a subsanar la falta de conformidad o si se requiere una solución inmediata.» Not where the seller need not put it right: «salvo que resulte imposible o si ello entraña un coste desproporcionado» -/
def selfHelp (impossibleOrDisproportionate termPassed refused urgent : Bool) : Bool := !impossibleOrDisproportionate && (termPassed || refused || urgent)

/-- Whether he may end the contract during the trip. [RDLEG:2007:1 art. 161] «Cuando una falta de conformidad afecte sustancialmente a la ejecución del viaje y el organizador o, en su caso, el minorista no la hayan subsanado en un plazo razonable establecido por el viajero, este podrá poner fin al contrato sin pagar ninguna penalización» Carriage home is then
    owed if transport was part of the package. -/
def mayEndDuringTrip (substantial : Finding) (termPassed : Bool) : Option Bool := if termPassed then substantial.decide true false else some false

/-- Nights of lodging paid when the return is impossible; `none`: no limit.
    [RDLEG:2007:1 art. 161] «por un período no superior a tres noches por viajero» «La limitación de costes a que se refiere el apartado anterior no se aplicará a las personas con discapacidad o movilidad reducida» «ni a sus acompañantes, mujeres embarazadas y menores no acompañados, así como a las personas con necesidad de asistencia médica específica, si sus necesidades particulares han sido participadas al organizador o, en su caso, al minorista al menos cuarenta y ocho horas antes del inicio del viaje»
    Reading adopted: the condition of notice belongs to the last group only. -/
def nightsLimit (disabledOrCompanion pregnant unaccompaniedMinor needsMedicalCareNotified : Bool) : Option Nat :=
  if disabledOrCompanion || pregnant || unaccompaniedMinor || needsMedicalCareNotified then none else some 3

/-! ## Price reduction and damages -/

/-- Causes of a defect as the seller proves them. -/
inductive Cause where
  | seller | traveller
  /-- A third person not involved in the services, and unforeseeable or unavoidable. -/
  | outsider
  | unavoidableCircumstances
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 162] «El viajero tendrá derecho a una reducción del precio adecuada por cualquier periodo durante el cual haya habido falta de conformidad, a menos que el organizador o el minorista demuestren que la falta de conformidad es imputable al viajero.» -/
def Cause.reduction : Cause → Bool
  | .traveller => false
  | _ => true

/-- [RDLEG:2007:1 art. 162] «El viajero no tendrá derecho a una indemnización por daños y perjuicios si el organizador o, en su caso, el minorista demuestran que la falta de conformidad es» -/
def Cause.damages : Cause → Bool
  | .seller => true
  | _ => false

/-- A storm closes the beach hotel: no damages, but less to pay. -/
theorem storm_reduces_price : Cause.reduction .unavoidableCircumstances = true ∧ Cause.damages .unavoidableCircumstances = false := by decide

/-- What a clause limiting the damages leaves. [RDLEG:2007:1 art. 162] «el contrato podrá limitar la indemnización que debe pagar el organizador o el minorista siempre que esa limitación no se aplique a los daños corporales o perjuicios causados de forma intencionada o por negligencia y que su importe no sea inferior al triple del precio total del viaje»
    A lower limit is not valid at all. -/
def damagesOwed (damage price : NatCents) (limit : Option NatCents) (bodilyOrFault : Bool) : NatCents :=
  match limit with
  | some l => if bodilyOrFault = false ∧ 3 * price ≤ l then min damage l else damage
  | none => damage

/-- A limit hardly ever bites. It does not hold for damage by negligence, and without attribution to the seller there are no damages at all; what is left are faultless defects of the seller with damage over three times the price. -/
theorem limit_needs_three_prices (damage price l : NatCents) (h : damage ≤ 3 * price) (b : Bool) : damagesOwed damage price (some l) b = damage := by
  simp only [damagesOwed]; split
  · rename_i g; exact Nat.min_eq_left (Nat.le_trans h g.2)
  · rfl

/-- Sums under this law and under the European regulations are set against each other. [RDLEG:2007:1 art. 162] «se deducirán la una de la otra para evitar el exceso de indemnización» -/
def afterPassengerRights (owed paidUnderRegulation : NatCents) : NatCents := owed - paidUnderRegulation

/-! ## Linked arrangements, limitation -/

/-- Whether the rights of a package hold for a linked arrangement (transfer, withdrawal, liability for the trip). [RDLEG:2007:1 art. 168] «Si el empresario que facilite servicios de viaje vinculados no ha cumplido con los requisitos establecidos en el artículo 167 y en el apartado 1 de este artículo, se aplicarán los derechos y obligaciones establecidos en los artículos 157 y 160 y en el
    capítulo IV del título II de este libro» [RDLEG:2007:1 art. 167] «deberán constituir una garantía para el reembolso de todos los pagos que reciban de los viajeros» -/
def packageRights (k : Kind) (security informed : Bool) : Bool :=
  match k with
  | .package => true
  | .linked => !(security && informed)
  | .separate => false

/-- [RDLEG:2007:1 art. 169] «El plazo de prescripción para presentar reclamaciones con arreglo a este libro será de dos años.» The article does not say from when they run: the day is an input. -/
def claimUntil (start : Date) : Date := civilExpiry start (.years 2)

/-- Where a seller of packages is established. -/
inductive Seat where
  | spain | otherMemberState | outsideUnion
  deriving DecidableEq, Repr

/-- Security against insolvency is owed by organizers and retailers alike; one from another member state brings that of his home. [RDLEG:2007:1 art. 164] «Los organizadores y los minoristas de viajes combinados establecidos en España tendrán la obligación de constituir una garantía» «no establecidos en un Estado miembro de la Unión Europea que vendan u ofrezcan
    viajes combinados en España, o que por cualquier medio dirijan dichas actividades a España, estarán también obligados a prestar dicha garantía» The other security, for the performance of the contract: [RDLEG:2007:1 art. 165] «los viajeros podrán reclamar esta garantía directamente al sistema de cobertura constituido» -/
def securityOwed (_ : Seller) (seat : Seat) (sellsInOrDirectsToSpain : Bool) : Bool :=
  match seat with
  | .spain => true
  | .outsideUnion => sellsInOrDirectsToSpain
  | .otherMemberState => false

end SpanishLaw.Business.PackageTravel
