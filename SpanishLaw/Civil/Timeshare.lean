import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Timeshare and holiday products (*aprovechamiento por turno de bienes de uso turístico*)

Which contracts the act covers, withdrawal, ban on advance payments, instalments, linked contracts; for timeshare in buildings the scheme, its length, what is void,
unpaid fees, votes; old schemes and the five years for actions on old contracts.

COVERS L:2012:4 1-34
LEFT OUT L:2012:4 7, 18, 19, 20, 21, 22: advertising, offices that inform, codes of conduct, arbitration, actions for an injunction, fines
LEFT OUT L:2012:4 10: warning about the withdrawal before the contract
LEFT OUT L:2012:4 23: publicity in the register of schemes under foreign law, free disposal by the owner of the building
LEFT OUT L:2012:4 9, 11: languages of the information and of the contract, changes to the information
LEFT OUT L:2012:4 17: law of a State outside the European Economic Area
LEFT OUT L:2012:4 25, 26, 27, 28: licences, guarantees, contents and registration of the deed of the scheme, insurance
LEFT OUT L:2012:4 30: contents of the contract
LEFT OUT L:2012:4 35-37: taxes
LEFT OUT L:2012:4 33, 34: registration for a seller who had not registered; failure of the services
-/

namespace SpanishLaw.Civil.Timeshare

open SpanishLaw.Core

/-! ## Scope -/

/-- The contracts of the act. [L:2012:4 art. 2] «aquel de duración superior a un año en virtud del cual un consumidor adquiere, a título oneroso, el
    derecho a utilizar uno o varios alojamientos para pernoctar durante más de un período de ocupación»
    [L:2012:4 art. 3] «esencialmente el derecho a obtener descuentos u otras ventajas respecto de su alojamiento, de forma aislada o en combinación
    con viajes u otros servicios»
    [L:2012:4 art. 5] «un empresario, a título oneroso, asiste a un consumidor en la compra o venta de derechos de aprovechamiento por turno de bienes
    de uso turístico o de un producto vacacional de larga duración»
    [L:2012:4 art. 6] «un consumidor se afilia, a título oneroso, a un sistema de intercambio» -/
inductive Contract where
  | timeshare
  | holidayProduct
  | resale
  | exchange
  deriving DecidableEq, Repr

/-- `months`: length agreed; `tacitRenewal`: the contract can be renewed or goes on by silence. Entry into force on 8 July 2012; older contracts keep
    their law unless adapted.
    [L:2012:4 art. 1] «se rigen por lo dispuesto en esta Ley cuando se celebren entre un empresario y un consumidor»
    [L:2012:4 art. 4] «Para calcular la duración de los contratos definidos en los artículos 2 y 3 se tendrá en consideración cualquier disposición
    del contrato que permita la renovación o prórroga tácita.»
    [L:2012:4 art. dt-unica] «La presente Ley no se aplicará a los contratos entre empresarios y consumidores, cualquiera que sea su denominación,
    referidos en los artículos 1 y 23, celebrados con anterioridad y vigentes al tiempo de entrada en vigor de la misma, salvo que las partes
    contractuales acuerden adaptarlos a alguna de las modalidades reconocidas por la presente Ley.» -/
structure Deal where
  contract : Contract
  signed : Date
  months : Nat
  tacitRenewal : Bool
  businessToConsumer : Bool
  paid : Bool
  adapted : Bool
  deriving DecidableEq, Repr

def Deal.longEnough (d : Deal) : Bool :=
  match d.contract with
  | .timeshare | .holidayProduct => decide (12 < d.months) || d.tacitRenewal
  | .resale | .exchange => true

def Deal.covered (d : Deal) : Bool := d.businessToConsumer && d.paid && d.longEnough && (decide ((⟨2012, 7, 8⟩ : Date) ≤ d.signed) || d.adapted)

/-- One year sharp is outside, but one year that renews itself by silence is inside. -/
theorem one_year_edge :
    let d : Deal := ⟨.timeshare, ⟨2026, 3, 1⟩, 12, false, true, true, false⟩
    d.covered = false ∧ { d with tacitRenewal := true }.covered = true ∧ { d with months := 13 }.covered = true := by decide

/-! ## Withdrawal -/

/-- Papers handed over. -/
structure Papers where
  /-- Contract, or binding preliminary contract. -/
  concluded : Date
  /-- Day on which the consumer got the contract document. -/
  documentReceived : Date
  /-- Day on which the filled-in withdrawal form was handed over. -/
  form : Option Date
  /-- Day on which the information before the contract, with its forms, was given. -/
  information : Option Date
  deriving DecidableEq, Repr

/-- From here the fourteen days run, if all papers are in order.
    [L:2012:4 art. 12] «A contar desde la fecha de celebración del contrato o de cualquier contrato preliminar vinculante, si en ese momento el
    consumidor recibió el documento contractual o, en otro caso, desde la recepción posterior de dicho documento.» -/
def Papers.base (p : Papers) : Date := Date.max p.concluded p.documentReceived

/-- End of a time that starts when a missing paper is handed over and has a cap counted from the base. -/
def lateEnd (base cap : Date) (handed : Option Date) : Date :=
  match handed with
  | some h => Date.min (Date.max base h |>.addDays 14) cap
  | none => cap

/-- Last day for the consumer to withdraw. If both papers are missing the longer time counts (reading adopted).
    [L:2012:4 art. 12] «El plazo para su ejercicio es de catorce días naturales» «el plazo empezará a contar desde que se entregue al consumidor el
    formulario de desistimiento debidamente cumplimentado y vencerá, en cualquier caso, transcurrido un año y catorce días naturales a contar desde el
    de la celebración del contrato» «el plazo empezará a contar desde que se facilite dicha información y vencerá transcurridos tres meses y catorce
    días naturales a contar desde el de la celebración del contrato» -/
def Papers.withdrawalEnds (p : Papers) : Date :=
  Date.max (lateEnd p.base ((p.base.addYears 1).addDays 14) p.form) (lateEnd p.base ((p.base.addMonths 3).addDays 14) p.information)

/-- All in order: two weeks. No withdrawal form: a year and two weeks. No information: three months and two weeks. Form after a month: two weeks from
    then. -/
theorem withdrawal_examples :
    let p : Papers := ⟨⟨2026, 3, 1⟩, ⟨2026, 3, 1⟩, some ⟨2026, 3, 1⟩, some ⟨2026, 2, 20⟩⟩
    p.withdrawalEnds = ⟨2026, 3, 15⟩ ∧ { p with form := none }.withdrawalEnds = ⟨2027, 3, 15⟩ ∧ { p with information := none }.withdrawalEnds = ⟨2026, 6, 15⟩ ∧
    { p with form := some ⟨2026, 4, 1⟩ }.withdrawalEnds = ⟨2026, 4, 15⟩ := by decide

/-- FINDING: a missing form weighs more than missing information. The consumer who never was told what he bought has three and a half months, the one
    who only lacks the blank form for withdrawal has more than a year. -/
theorem form_outweighs_information (d : Date) (h : Real d) (hm : Modern d) :
    let p : Papers := ⟨d, d, some d, none⟩
    let q : Papers := ⟨d, d, none, some d⟩
    p.withdrawalEnds ≤ q.withdrawalEnds := by
  intro p q
  have base : p.base = d := by simp only [Papers.base, p, Date.max]; split <;> rfl
  have base' : q.base = d := by simp only [Papers.base, q, Date.max]; split <;> rfl
  have g0 := addMonths_ge d h 3
  have r3 := real_addMonths d h 3
  have r12 := real_addMonths d h 12
  have m3 : (d.addMonths 3).toEpochDays ≤ (d.addMonths 12).toEpochDays := addMonths_mono d h (by decide)
  have x3 := toEpochDays_addDays (d.addMonths 3) 14 (by unfold Modern at hm; omega)
  have x12 := toEpochDays_addDays (d.addMonths 12) 14 (by unfold Modern at hm; omega)
  have key : (d.addMonths 3).addDays 14 ≤ (d.addYears 1).addDays 14 := by
    show ((d.addMonths 3).addDays 14).toEpochDays ≤ ((d.addMonths (12 * 1)).addDays 14).toEpochDays
    show ((d.addMonths 3).addDays 14).toEpochDays ≤ ((d.addMonths 12).addDays 14).toEpochDays
    omega
  have qe : (d.addYears 1).addDays 14 ≤ q.withdrawalEnds := by
    unfold Papers.withdrawalEnds; rw [base']; exact Date.le_max_left _ _
  unfold Papers.withdrawalEnds; rw [base]
  exact Date.max_le (Date.le_trans (Date.min_le_right _ _) qe) (Date.le_trans key qe)

/-- Sent in time is enough. [L:2012:4 art. 12] «La expedición o envío de la notificación deberá hacerse dentro del plazo legal y será eficaz
    cualquiera que sea la fecha de recepción por el empresario.» «El consumidor que ejerza el derecho de desistimiento no soportará coste alguno ni
    tendrá que pagar ninguna contraprestación» In what the act does not say the general law on consumers applies: «En defecto de lo dispuesto en la
    presente Ley, el derecho de desistimiento se regirá por el texto refundido». -/
def withdrawnInTime (p : Papers) (sent : Date) : Bool := decide (sent ≤ p.withdrawalEnds)

/-- Exchange offered together with the timeshare has one single time. [L:2012:4 art. 12] «se aplicará a ambos contratos un único plazo de
    desistimiento» -/
def exchangeEndsWith (offeredTogether : Bool) (timeshare exchange : Papers) : Date := if offeredTogether then timeshare.withdrawalEnds else exchange.withdrawalEnds

/-- A clause by which the consumer gives rights up is void. [L:2012:4 art. 16] «La renuncia a los derechos reconocidos por esta Ley a los consumidores
    es nula» -/
def waiverValid : Bool := false

/-- Missing or insufficient information or no durable medium also lets the consumer end the contract at any time by a notice; the business must prove
    that it was given.
    [L:2012:4 art. 8] «facultará al consumidor para resolver la relación contractual, bastando para ello notificación fehaciente al empresario, en la
    que se ponga de manifiesto la falta de información que el consumidor considere no proporcionada o suficiente, recayendo la carga de la prueba de
    la verdadera existencia y suficiencia de la misma en el empresario y, todo ello, sin perjuicio del derecho de desistimiento» -/
def mayEndForMissingInformation (sufficientInformation : Finding) : Bool := !sufficientInformation.isEstablished

/-- Doubt goes against the business. -/
theorem doubt_helps_consumer : mayEndForMissingInformation .unassessed = true := rfl

/-! ## Advance payments -/

/-- Until when the consumer may not pay. `saleDone`: for resale, the day on which the sale took place or the contract ended otherwise.
    [L:2012:4 art. 13] «se prohíbe el pago de anticipos, la constitución de garantías, la reserva de dinero en cuentas, el reconocimiento expreso de
    deuda o cualquier contraprestación a favor del empresario o de un tercero y a cargo del consumidor, antes de que concluya el plazo de
    desistimiento» «respecto a los contratos de reventa, antes de que la venta haya tenido efectivamente lugar o se haya dado por terminado el
    contrato por otras vías» Unlawful payments: «son nulos de pleno derecho y el consumidor podrá reclamar el duplo de las cantidades entregadas o
    garantizadas por tales conceptos». -/
def advanceBanned (c : Contract) (p : Papers) (saleDone : Option Date) (paidOn : Date) : Bool :=
  match c with
  | .resale => match saleDone with | some s => decide (paidOn < s) | none => true
  | _ => decide (paidOn ≤ p.withdrawalEnds)

/-- What the consumer can claim back for one payment under the ban. -/
def claimForAdvance (banned : Bool) (amount : NatCents) : NatCents := if banned then 2 * amount else 0

/-- Without the withdrawal form a payment is unlawful even eleven months later, and the double can be claimed. -/
theorem late_payment_still_banned :
    let p : Papers := ⟨⟨2026, 3, 1⟩, ⟨2026, 3, 1⟩, none, some ⟨2026, 2, 20⟩⟩
    advanceBanned .timeshare p none ⟨2027, 2, 1⟩ = true ∧ claimForAdvance (advanceBanned .timeshare p none ⟨2027, 2, 1⟩) (euros 9000) = euros 18000 ∧
    advanceBanned .timeshare { p with form := some ⟨2026, 3, 1⟩ } none ⟨2026, 3, 16⟩ = false := by decide

/-! ## Long-term holiday products -/

/-- Instalments must be yearly and equal. [L:2012:4 art. 14] «Los pagos, incluidas las eventuales cuotas de afiliación, se dividirán en plazos
    anuales, todos ellos de igual cuantía.» «Queda prohibido que el precio especificado en el contrato se pague por anticipado o de cualquier otra
    manera que no sea conforme al plan de pago escalonado.» -/
def planLawful (instalments : List NatCents) : Bool := match instalments with
  | [] => false
  | a :: rest => rest.all (· == a)

/-- Way out at each instalment from the second on, without penalty. `request`: day on which the request for payment came.
    [L:2012:4 art. 14] «A partir del segundo plazo, el consumidor podrá rescindir el contrato, sin incurrir en penalización alguna, notificándolo al
    empresario en un plazo de catorce días naturales a partir de la recepción de la solicitud de pago correspondiente a cada plazo.» The request must
    come «como mínimo catorce días naturales antes de cada vencimiento». Other ways to end the contract stay: «se entiende sin perjuicio de los demás
    derechos que la Ley establece para poner fin al contrato». -/
def mayQuit (instalment : Nat) (request notice : Date) : Bool := decide (2 ≤ instalment) && decide (request ≤ notice) && decide (notice ≤ request.addDays 14)

theorem quit_examples : mayQuit 1 ⟨2026, 5, 1⟩ ⟨2026, 5, 10⟩ = false ∧ mayQuit 2 ⟨2026, 5, 1⟩ ⟨2026, 5, 15⟩ = true ∧ mayQuit 2 ⟨2026, 5, 1⟩ ⟨2026, 5, 16⟩ = false ∧
    planLawful [euros 900, euros 900, euros 900] = true ∧ planLawful [euros 2000, euros 350] = false := by decide

/-! ## Linked contracts -/

/-- Contracts that fall with the withdrawal. [L:2012:4 art. 15] «los contratos accesorios quedarán automáticamente sin eficacia, incluidos los de
    intercambio o de reventa, sin coste alguno para aquél» «En caso de que el precio haya sido total o parcialmente cubierto mediante un préstamo
    concedido al consumidor por el empresario o por un tercero, según lo convenido entre el tercero y el empresario, el contrato de préstamo quedará
    sin efecto, sin coste alguno para el consumidor» The loan falls with any of the four contracts, the other linked contracts only with timeshare or
    a holiday product. -/
inductive Linked where
  | service (byBusinessOrUnderDealWithIt : Bool)
  | loan (byBusinessOrUnderDealWithIt : Bool)
  deriving DecidableEq, Repr

def Linked.falls (l : Linked) (withdrawnFrom : Contract) : Bool :=
  match l with
  | .service deal => deal && (withdrawnFrom == .timeshare || withdrawnFrom == .holidayProduct)
  | .loan deal => deal

/-- A bank loan found by the consumer alone stays. -/
theorem own_loan_stays (c : Contract) : (Linked.loan false).falls c = false := rfl

/-- Time for the action to annul a linked contract. [L:2012:4 art. 15] «El plazo para ejercitar la acción de anulación es de dos años a contar desde
    la fecha del ejercicio del derecho de desistimiento» -/
def linkedActionEnds (withdrawn : Date) : Date := withdrawn.addYears 2

/-! ## Scheme over a building -/

/-- A scheme of timeshare. [L:2012:4 art. 23] «sólo podrá recaer sobre un edificio, conjunto inmobiliario o sector de ellos arquitectónicamente
    diferenciado. Todos los alojamientos independientes que lo integren, con la necesaria excepción de los locales, deben estar sometidos a dicho
    régimen. Será necesario que el conjunto tenga, al menos, diez alojamientos. Se permite, no obstante, que un mismo conjunto inmobiliario esté
    sujeto, al tiempo, a un régimen de derechos de aprovechamiento por turno y a otro tipo de explotación turística, siempre que los derechos de
    aprovechamiento por turno recaigan sobre alojamientos concretos y para períodos determinados.» «El período anual de aprovechamiento no podrá ser
    nunca inferior a siete días seguidos» «quedar reservado para reparaciones, limpieza u otros fines comunes un período de tiempo que no podrá ser
    inferior a siete días por cada uno de los alojamientos»
    [L:2012:4 art. 24] «La duración del régimen será superior a un año y no excederá de cincuenta años, a contar desde la inscripción del mismo o
    desde la inscripción de la terminación de la obra cuando el régimen se haya constituido sobre un inmueble en construcción.»
    [L:2012:4 art. 25] «El régimen de aprovechamiento por turno de un inmueble se constituirá mediante su formalización en escritura pública, y se
    inscribirá en el Registro de la Propiedad.» «deberá ser constituido por el propietario registral del inmueble» -/
structure Scheme where
  lodgings : Nat
  /-- All lodgings are in the scheme, or the rest is let to tourists otherwise and the turns are on fixed lodgings and periods. -/
  wholeOrMixedWithFixedTurns : Bool
  shortestTurnDays : Nat
  reservedDays : Nat
  /-- By the owner of the building according to the register, who also met the conditions of art. 25 (works, licences, services, insurance). -/
  byRegisteredOwner : Bool
  publicDeedAndRegistered : Bool
  /-- Day of the registration of the scheme; for a building under construction, that of the registration of the end of the works. -/
  registered : Date
  ends : Date
  deriving DecidableEq, Repr

def Scheme.valid (s : Scheme) : Bool :=
  decide (10 ≤ s.lodgings) && s.wholeOrMixedWithFixedTurns && decide (7 ≤ s.shortestTurnDays) && decide (7 ≤ s.reservedDays) && s.byRegisteredOwner &&
    s.publicDeedAndRegistered &&
    decide (s.registered.addYears 1 < s.ends) && decide (s.ends ≤ s.registered.addYears 50)

theorem scheme_examples :
    let s : Scheme := ⟨10, true, 7, 7, true, true, ⟨2026, 1, 1⟩, ⟨2076, 1, 1⟩⟩
    s.valid = true ∧ { s with lodgings := 9 }.valid = false ∧ { s with ends := ⟨2076, 1, 2⟩ }.valid = false ∧ { s with shortestTurnDays := 6 }.valid = false := by decide

/-- One lodging carries at most fifty-one turns: a week each and a week for repairs. -/
theorem at_most_51_turns (turns reserved year : Nat) (hy : year ≤ 366) (hr : 7 ≤ reserved) (h : 7 * turns + reserved ≤ year) : turns ≤ 51 := by omega

/-- Names. [L:2012:4 art. 29] «está prohibida la transmisión de derechos de aprovechamiento por turno con la denominación de multipropiedad o
    cualquier otra que contenga la palabra propiedad» A right by contract only may not be called a right on the thing either: [L:2012:4 art. 23] «En
    este caso no podrán denominarse multipropiedad ni derecho real», «debiendo expresarse que se ha contratado una modalidad de alcance meramente
    obligacional». -/
def nameAllowed (containsWordProperty realRight calledRealRight : Bool) : Bool := !containsWordProperty && (realRight || !calledRealRight)

/-- Whether the right may be tied to a share in the ownership. [L:2012:4 art. 23] «El derecho real de aprovechamiento por turno no podrá en ningún caso
    vincularse a una cuota indivisa de la propiedad» For a right by contract the article does not say it: `none`. -/
def mayBeTiedToOwnershipShare (realRight : Bool) : Option Bool := if realRight then some false else none

/-- Rights by contract may be on a lodging not yet fixed, if it can be determined; before 3 April 2025 the text on such contracts did not say so.
    [L:2012:4 art. 23] «Podrán tener por objeto la utilización de un alojamiento aún no determinado pero siempre que sea determinable en cuanto a sus
    características y períodos de utilización a través de procedimientos de reserva u otros claramente indicados en el contrato.» Reading adopted for
    rights on the thing: only fixed ones. This part of the act protects every buyer, not only consumers: [L:2012:4 art. 23] «Se entiende por
    adquirente la persona física o jurídica a la que, actuando en los contratos comprendidos en el ámbito de este Título, se transfiera el derecho
    objeto del contrato» -/
def floatingAllowed (realRight determinable : Bool) (signed : Date) : Option Bool :=
  if signed < ⟨2025, 4, 3⟩ then none else some (!realRight && determinable)

/-- What a contract outside the title is worth. `associativeUnderUnionLaw`: a personal or associative scheme set up under Union law or treaties.
    [L:2012:4 art. 23] «El contrato por virtud del cual se constituya o transmita cualquier otro derecho, real o personal, por tiempo superior a un
    año y relativo a la utilización de uno o más inmuebles durante un período determinado o determinable al año, al margen del presente Título, y con
    la sola excepción de lo dispuesto en el apartado siguiente, será nulo de pleno derecho, debiéndole ser devueltas al adquirente o cesionario
    cualesquiera rentas o contraprestaciones satisfechas, así como indemnizados los daños y perjuicios sufridos.» «no es obstáculo para la validez de
    cualquier otra modalidad contractual de constitución de derecho de naturaleza personal o de tipo asociativo, que tenga por objeto la utilización
    de uno o varios alojamientos para pernoctar durante más de un periodo de ocupación, constituidas al amparo y en los términos contenidos en las
    normas de la Unión Europea»
    [L:2012:4 art. 25] «A los contratos por virtud de los cuales se constituyan o transmitan derechos de aprovechamiento por turno antes de estar
    válidamente constituido el régimen, se les aplicará lo dispuesto en el artículo 23.7.» -/
def contractVoid (moreThanAYear schemeValidAtSigning associativeUnderUnionLaw : Bool) : Bool := moreThanAYear && !schemeValidAtSigning && !associativeUnderUnionLaw

/-- Sale off plan of the scheme before the deed is registered is void, and everything paid goes back. -/
theorem sold_before_the_scheme : contractVoid true false false = true := rfl

/-! ## Unpaid fees and votes -/

/-- The owner may end the right of a holder who does not pay. `demanded`: day of the formal demand with the warning; `askedByServiceCompany`: the owner acts
    [L:2012:4 art. 32] «a instancia de la empresa de servicios, previo requerimiento fehaciente de pago al deudor». Who runs the services as owner needs
    nobody to ask (reading adopted).
    [L:2012:4 art. 32] «Salvo pacto en contrario, el propietario tendrá una facultad resolutoria en el caso de que el adquirente titular del derecho
    de aprovechamiento por turno, una vez requerido, no atienda al pago de las cuotas debidas por razón de los servicios prestados durante, al menos,
    un año.» «bajo apercibimiento de proceder a la resolución del mismo si en el plazo de treinta días naturales no se satisfacen íntegramente las
    cantidades reclamadas» The owner then owes the fees to the service company, «salvo pacto en contrario con ésta». -/
def mayTerminateForFees (agreedOtherwise askedByServiceCompany paidInFullInTime : Bool) (monthsUnpaid : Nat) (demanded today : Date) : Bool :=
  !agreedOtherwise && askedByServiceCompany && !paidInFullInTime && decide (12 ≤ monthsUnpaid) && decide (demanded.addDays 30 < today)

/-- Price to deposit for the holder, for the time left, rounded down; `penalty`: part forfeited by a clause, which the courts can moderate.
    [L:2012:4 art. 32] «el propietario deberá consignar, a favor del titular del derecho, la parte proporcional del precio correspondiente al tiempo
    que le reste hasta su extinción. No obstante, mediante cláusula penal podrá pactarse la pérdida en todo o en parte» «Todo ello sin perjuicio de la
    facultad moderadora de los Tribunales» -/
def refund (price : NatCents) (daysLeft daysTotal : Nat) (penalty : NatCents) : NatCents := price * daysLeft / daysTotal - penalty

theorem fee_examples :
    mayTerminateForFees false true false 12 ⟨2026, 3, 1⟩ ⟨2026, 4, 1⟩ = true ∧ mayTerminateForFees false true false 12 ⟨2026, 3, 1⟩ ⟨2026, 3, 31⟩ = false ∧
    mayTerminateForFees false false false 12 ⟨2026, 3, 1⟩ ⟨2026, 4, 1⟩ = false ∧ mayTerminateForFees false true false 11 ⟨2026, 3, 1⟩ ⟨2026, 4, 1⟩ = false := by decide

theorem refund_example : refund (euros 10000) 3650 18250 0 = euros 2000 ∧ refund (euros 10000) 3650 18250 (euros 2000) = 0 := by decide

theorem refund_no_more_than_price (p l t pen : Nat) (h : l ≤ t) : refund p l t pen ≤ p := by
  unfold refund
  apply Nat.le_trans (Nat.sub_le _ _)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm t p]; exact Nat.mul_le_mul_left p h)

/-- Votes in the community of holders; one vote for each right held.
    [L:2012:4 art. 33] «Los acuerdos que tiendan a modificar el régimen constituido deberán ser tomados por la mayoría de dos tercios de los
    titulares.» «Los demás acuerdos requerirán únicamente la mayoría simple de los titulares del derecho de aprovechamiento por turno.» «Cada persona
    tendrá tantos votos como derechos de los que es titular.» Reading adopted: two thirds of all rights, simple majority of the votes cast.
    Against a resolution, or without a majority, the court can step in: «Si no resultare mayoría, o el acuerdo de éste fuere gravemente perjudicial para
    los interesados, el Juez proveerá a instancia de parte lo que corresponda.» -/
def votePasses (changesScheme : Bool) (allRights favour against : Nat) : Bool := if changesScheme then decide (2 * allRights ≤ 3 * favour) else decide (against < favour)

/-- The promoter with unsold weeks decides: with two thirds of the rights one person changes the scheme alone. -/
theorem promoter_with_two_thirds : votePasses true 510 340 170 = true ∧ votePasses true 510 339 171 = false := by decide

/-- FINDING: the act sends twice to a law that does not exist under that number. The act on condominium is Ley 49/1960 of 21 July; here it is called
    Ley 46/1960 of the same day.
    [L:2012:4 art. 33] «Las normas de la Ley 46/1960, de 21 de julio, sobre Propiedad Horizontal reguladoras del funcionamiento de las comunidades de
    propietarios se aplicarán supletoria y subsidiariamente a las presentes.»
    [L:2012:4 art. 31] «cualquiera de los procedimientos ejecutivos que la Ley 46/1960, de 21 de julio, sobre Propiedad Horizontal permite utilizar a
    la comunidad de propietarios» -/
def condominiumActCited : Nat × Nat := (46, 1960)

theorem wrong_number_of_the_condominium_act : condominiumActCited ≠ (49, 1960) := by decide

/-- The right answers for the last two fees, as a charge on it. [L:2012:4 art. 31] «queda gravado con carácter real para responder de las dos últimas
    cuotas, a contar desde el momento de la reclamación por vía judicial o notarial, por todo el tiempo de vida del régimen» Registration is open
    «siempre que el contrato se haya celebrado o formalizado mediante escritura pública», «quedando siempre a salvo lo dispuesto en la Ley
    Hipotecaria». `unpaidFees`: those due before the claim, the latest first. -/
def feesSecured (unpaidFees : List NatCents) : NatCents := (unpaidFees.take 2).sum

/-! ## Old schemes and old contracts -/

/-- End of a scheme that existed before 8 July 2012. `started`: its beginning; `declared`: the deed of adaptation declared that it goes on for ever,
    or its shorter or fixed end.
    [L:2012:4 art. dt-unica] «Todos los regímenes preexistentes tendrán una duración máxima de 50 años, que en el caso de los celebrados antes de la
    entrada en vigor de la Ley 42/1998, de 15 de diciembre, se computará desde esta fecha, salvo que sean de duración inferior o que hubieran hecho en
    la escritura de adaptación, declaración expresa de continuidad por tiempo indefinido o por plazo cierto.» The act of 1998 is taken as in force on
    5 January 1999, the day named in the title of the second additional provision. -/
inductive Declared where
  | nothing
  | forEver
  | fixedEnd (d : Date)
  | shorter (d : Date)
  deriving DecidableEq, Repr

def oldSchemeEnds (started : Date) : Declared → Option Date
  | .forEver => none
  | .fixedEnd d => some d
  | .shorter d => some d
  | .nothing => some ((Date.max started ⟨1999, 1, 5⟩).addYears 50)

theorem old_scheme_examples : oldSchemeEnds ⟨1985, 6, 1⟩ .nothing = some ⟨2049, 1, 5⟩ ∧ oldSchemeEnds ⟨2005, 6, 1⟩ .nothing = some ⟨2055, 6, 1⟩ ∧
    oldSchemeEnds ⟨1985, 6, 1⟩ .forEver = none := by decide

/-- Last day for actions against the validity of contracts from 5 January 1999 on under the act of 1998; afterwards the contracts are good.
    [L:2012:4 art. da-2] «El plazo de prescripción para el ejercicio de cualesquiera acciones dirigidas a la declaración de invalidez de los contratos
    suscritos desde el 5 de enero de 1999 mediante los que se hayan transmitido o comercializado derechos regidos con arreglo a regímenes jurídicos
    preexistentes a la Ley 42/1998, de 15 de diciembre, cuando dichas acciones estén fundadas en la contravención de normas imperativas contenidas en
    dicha norma, será de cinco años a contar desde la entrada en vigor de esta disposición.» «cuando dichas acciones estén fundadas en el carácter
    determinable o flotante de los derechos adquiridos» «Transcurrido el plazo de ejercicio de las acciones, se entenderán convalidados los contratos
    a los que se refiere la presente disposición» -/
def oldActionsEnd : Date := (⟨2025, 4, 3⟩ : Date).addYears 5

theorem old_actions_until_2030 : oldActionsEnd = ⟨2030, 4, 3⟩ := by decide

/-- What goes back for an old contract: the price and damages only as far as they exceed the value of the use made.
    [L:2012:4 art. da-2] «en la medida en que estas cantidades excedan del coste asociado a cualquier uso que hubiera efectuado de los derechos y de
    las prestaciones de las que hubiera podido disfrutar en virtud del contrato, calculado atendiendo al valor de mercado en que se estime dicho uso»
    -/
def oldContractRefund (price damages valueOfUse : NatCents) : NatCents := price + damages - valueOfUse

/-- What goes back for a contract void under art. 23. -/
def newContractRefund (price damages : NatCents) : NatCents := price + damages

/-- FINDING: the same defect costs the seller less if it is old. Under art. 23 everything paid goes back; for the contracts of the act of 1998 the use
    is taken off, even the use that the buyer could have had and did not make. After many years nothing is left. -/
theorem use_eats_the_refund (p d u : Nat) (h : p + d ≤ u) : oldContractRefund p d u = 0 ∧ newContractRefund p d = p + d := ⟨Nat.sub_eq_zero_of_le h, rfl⟩

/-- Contracts on rights of old schemes that were adapted and registered are valid whatever their length. [L:2012:4 art. da-1] «se entenderán válidos
    sea cual fuere la duración declarada conforme a la inscripción o publicación de dicho régimen en el Registro de la Propiedad o conforme a su
    título constitutivo» Without the adaptation in the register the provision says nothing. -/
def resaleOfOldRightValid (adaptationRegistered : Bool) : Option Bool := if adaptationRegistered then some true else none

end SpanishLaw.Civil.Timeshare
