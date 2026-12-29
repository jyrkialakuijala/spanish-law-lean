import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Vehicles: registration, transfer, temporary permits, technical inspection, end of life, electronic tolls

General regulation of vehicles (Real Decreto 2822/1998), technical inspection (Real Decreto 920/2017), historic vehicles (Real Decreto 892/2024), vehicles at the end of their life (Real Decreto 265/2021), electronic tolls (Real Decreto 183/2022).
The rules of the road and the fines are in `Public/RoadTraffic.lean`, liability and compulsory insurance in `Civil/MotorLiability.lean`.
Terms given in days by the regulation of vehicles are taken as working days, since they run before the administration ([L:2015:39 art. 30] «se entiende que éstos son hábiles»); the regulation itself does not say so.

COVERS RD:1998:2822 1, 2, 22-bis, 25, 26, 30, 32, 33, 35, 36, 38, 43, 44, 46, 48, 48-bis, 51
COVERS RD:2017:920 6, 9, 11, 17
COVERS RD:2024:892 2-4
COVERS RD:2021:265 2-7, 9, da-3
COVERS RD:2022:183 8, 15
LEFT OUT L:2015:39 30: only the general rule on days
LEFT OUT RD:1998:2822 1, 2: exceptions of the industry ministry; content and publicity of the register
LEFT OUT RD:1998:2822 7, 10: reforms and inspection, by reference to other decrees
LEFT OUT RD:1998:2822 3-6, 8, 9, 11-24, 49, 50: technical conditions, plates, foreign vehicles
LEFT OUT RD:1998:2822 27, 28: new plates for reasons of province or safety, vehicles of the State, farm machinery, tourist trains
LEFT OUT RD:1998:2822 31, 34: a new permit for each new holder, loss of force on removal
LEFT OUT RD:1998:2822 33: details of the entry of the dealer as possessor
LEFT OUT RD:1998:2822 36: removal after theft and at the end of a lease
LEFT OUT RD:1998:2822 37: papers and notices; mortgage and reservation of title when a vehicle leaves the country
LEFT OUT RD:1998:2822 39-42, 45, 47: diplomatic and tourist plates, trip sheets, special tests
LEFT OUT RD:1998:2822 46: what tests may load, lorries on lorries, who may sit in
LEFT OUT RD:1998:2822 51: remedies, written for the act of 1992
LEFT OUT RD:2017:920 4, 5: general duty, list of the kinds of inspection
LEFT OUT RD:2017:920 6: escort to the station, joint inspection of lorry and trailer
LEFT OUT RD:2017:920 7, 8, 10, 12-16, 18-25: stations, reports, fees
LEFT OUT RD:2024:892 2: the other definitions
LEFT OUT RD:2024:892 5-25, dt-1, dt-2, dt-3: papers, technical services, driving with historic vehicles
LEFT OUT RD:2021:265 3, 4: definitions of the plants, design duties of producers
LEFT OUT RD:2021:265 7: details of dismantling, tyres
LEFT OUT RD:2021:265 8, 10-12, da-1, da-2, dt-1, dt-2: targets, reports, sanctions, loans for training
LEFT OUT RD:2022:183 1-7, 9-14, 16-37: technical and administrative rules of the European toll service
-/

namespace SpanishLaw.Public.VehicleRules

open SpanishLaw.Core

/-! ## Registration -/

inductive Kind where
  | motorVehicle
  | moped
  | trailer (maxMassKg : Nat)
  /-- Scooter and the like (*vehículo de movilidad personal*). -/
  | personalMobility
  deriving DecidableEq, Repr

/-- Papers that a vehicle needs before it may go on the road.
    [RD:1998:2822 art. 25] «Para poner en circulación vehículos de motor, así como remolques y semirremolques de masa máxima autorizada superior a 750 kilogramos, será preciso matricularlos y que lleven las placas de matrícula con los caracteres que se les asigne» «No obstante lo dispuesto en los apartados anteriores, podrá autorizarse la puesta en circulación de determinados vehículos sin que sea preciso matricularlos, en los supuestos y condiciones contemplados en el capítulo VI de este Título.»
    [RD:1998:2822 art. 22-bis] «Los vehículos de movilidad personal quedan exceptuados de obtener la autorización administrativa» «Disponer del certificado de circulación» «Inscribirse en el Registro Nacional de Vehículos, en su sección de Registro de Vehículos Personales Ligeros» -/
inductive Papers where
  /-- Registration, plates and permit (or licence, for a moped). -/
  | registration
  | none
  /-- Certificate, entry in the section of light personal vehicles, label. -/
  | certificateAndEntry
  deriving DecidableEq, Repr

def Kind.papers : Kind → Papers
  | .motorVehicle | .moped => .registration
  | .trailer m => if 750 < m then .registration else .none
  | .personalMobility => .certificateAndEntry

/-- [RD:1998:2822 art. 1] «Se prohíbe la circulación de vehículos que no estén dotados de la citada autorización.» «dará lugar a la inmovilización del mismo hasta que se disponga de dicha autorización» -/
def immobilised (k : Kind) (permitInForce temporaryPermit : Bool) : Bool :=
  k.papers = .registration && !permitInForce && !temporaryPermit

theorem light_trailer_needs_nothing : (Kind.trailer 750).papers = .none ∧ (Kind.trailer 751).papers = .registration := by decide

/-- A change of the data in the register is told within fifteen days. [RD:1998:2822 art. 30] «dispondrá de un plazo de 15 días desde que se produjera para comunicarla» -/
def dataChangeBy (p : Place) (changed : Date) : Date := adminDaysExpiry p changed 15

/-! ## Transfer -/

/-- Day by which the seller tells the traffic office. The same ten days run when the vehicle is handed to a dealer.
    [RD:1998:2822 art. 32] «aun cuando lo haga con reserva de dominio o de cualquier otro derecho sobre el vehículo, deberá notificarlo a la Jefatura de Tráfico» «en el plazo de diez días desde la transmisión»
    [RD:1998:2822 art. 33] «deberá solicitar, en el plazo de diez días desde la entrega, la baja temporal del mismo» -/
def sellerNoticeBy (p : Place) (sold : Date) : Date := adminDaysExpiry p sold 10

/-- Day by which the buyer asks for the new permit. [RD:1998:2822 art. 32] «dentro del plazo de treinta días desde la adquisición, la renovación del permiso o licencia de circulación» -/
def buyerRenewalBy (p : Place) (bought : Date) : Date := adminDaysExpiry p bought 30

/-- Whether the seller is still held for the vehicle under the traffic laws. [RD:1998:2822 art. 32] «Si el transmitente incumpliera la obligación de notificación señalada anteriormente, sin perjuicio de que se instruya el correspondiente procedimiento sancionador, seguirá siendo considerado titular del vehículo transmitido a los efectos de la legislación sobre tráfico, circulación de vehículos a motor y seguridad vial, en tanto no se inscriba el mismo a nombre de otra persona» -/
def sellerStillHolder (sellerNotified registeredToAnother : Bool) : Bool := !sellerNotified && !registeredToAnother

/-- The rule touches only the traffic laws; ownership is a matter of private law. [RD:1998:2822 art. 2] «no prejuzgarán las cuestiones de propiedad, cumplimientos de contratos y, en general, cuantas de naturaleza civil o mercantil» -/
def registerProvesOwnership : Bool := false

/-- What stands in the register against a vehicle. -/
inductive Entry where
  | mortgage
  /-- Also an agreed ban on disposal, entered in the register of sales by instalments. -/
  | reservationOfTitle
  /-- Lease with an option to buy, or long lease. -/
  | lease
  | unpaidTransportFines
  | attachment
  /-- Vehicle sealed by an authority. -/
  | sealed
  /-- Total loss declared by the insurer, with harm that may touch a safety part. -/
  | totalLoss
  | inspectionOverdue
  deriving DecidableEq, Repr

/-- New holder entered, and new permit issued. `cleared`: cancelled, consent of the person favoured, fine paid, inspection passed (after the total loss).
    [RD:1998:2822 art. 32] «solamente se practicará el cambio de titularidad en el Registro de Vehículos cuando se acredite la cancelación de la inscripción en los Registros mencionados» «o conste el consentimiento del acreedor o de la persona favorecida por tal inscripción» «tan sólo se practicará el cambio de titularidad en el Registro de Vehículos cuando conste el consentimiento del arrendador» «Constituye un impedimento para el cambio de titularidad el impago de las sanciones impuestas por infracciones a la Ley 16/1987» «anotará el cambio de titularidad del vehículo en el Registro, pero no renovará el permiso o licencia de circulación hasta tanto se acredite la revisión favorable» «efectuará el cambio de titularidad y renovará el permiso o licencia de circulación, debiendo notificar la existencia del embargo al adquirente» «efectuará el cambio de titularidad, sin expedir un nuevo permiso o licencia de circulación» «solamente se practicará el cambio de titularidad si se acredita haber superado favorablemente una inspección ITV con fecha posterior a la declaración de siniestro total» -/
def Entry.effect (cleared : Bool) : Entry → Bool × Bool
  | .attachment => (true, true)
  | .sealed | .inspectionOverdue => (true, cleared)
  | _ => (cleared, cleared)

def transferResult (entries : List (Entry × Bool)) : Bool × Bool :=
  (entries.all (fun e => (e.1.effect e.2).1), entries.all (fun e => (e.1.effect e.2).2))

/-- No entry gives a permit without the change of holder. -/
theorem permit_needs_new_holder (e : Entry) (c : Bool) (h : (e.effect c).2 = true) : (e.effect c).1 = true := by
  cases e <;> cases c <;> simp_all [Entry.effect]

/-- An attachment does not stop the sale (the buyer takes it over with notice); a reservation of title does. -/
theorem attachment_travels_with_vehicle : transferResult [(.attachment, false)] = (true, true) ∧ transferResult [(.reservationOfTitle, false)] = (false, false) := by decide

/-- Whether the buyer may drive on a given day. [RD:1998:2822 art. 32] «El vehículo no podrá circular salvo que disponga del nuevo permiso o licencia de circulación.» «se ordenará la inmovilización del vehículo y se iniciará el correspondiente procedimiento sancionador, sin perjuicio de las responsabilidades que le correspondan como titular del vehículo» [RD:1998:2822 art. 26] «El permiso de circulación podrá ser sustituido por una autorización provisional expedida por la Jefatura de Tráfico, que surtirá los mismos efectos.» -/
def buyerMayDrive (newPermit provisionalAuthorisation : Bool) : Bool := newPermit || provisionalAuthorisation

/-- FINDING: the buyer has thirty days to ask for the permit in his name, yet the vehicle may not go on the road from the first day until he has it. The term saves him from the immobilisation ordered at its end and from the proceedings, not from the ban: a buyer who drives home the same day without a provisional authorisation breaks the rule although every term is still running. -/
theorem buyer_term_gives_no_driving : buyerMayDrive false false = false ∧ (⟨2026, 9, 1⟩ : Date) < buyerRenewalBy .plain ⟨2026, 9, 1⟩ := by decide

/-- Vehicle of a dead person: who keeps it tells the office before ninety days have passed; the heir who gets it has ninety days from the document. Working days here too, by the same reading.
    [RD:1998:2822 art. 32] «deberá notificarlo a la Jefatura de Tráfico de su domicilio legal antes de transcurrir los noventa días siguientes a la defunción del causante» «quedará obligado a solicitar, en el plazo de noventa días» -/
def heirNoticeBy (p : Place) (event : Date) : Date := adminDaysExpiry p event 90

/-- Dealer who has not sold after more than a year since the temporary removal must take the vehicle in his own name. [RD:1998:2822 art. 33] «cuando haya transcurrido más de un año desde que se haya producido la baja temporal del vehículo sin haberse transmitido a un tercero» -/
def dealerMustRegister (removed today : Date) (sold : Bool) : Bool := !sold && decide (removed.addMonths 12 < today)

/-! ## Removal from the register -/

inductive Removal where
  /-- For good, by the holder; it goes through an authorised treatment centre. -/
  | permanentByHolder
  | takenAbroad (removed : Date)
  | exOfficioDanger
  | abandoned
  /-- No inspection and no compulsory insurance; years without them. -/
  | presumedGone (yearsWithoutInspection yearsWithoutInsurance : Nat)
  deriving DecidableEq, Repr

/-- Whether the office may presume that the vehicle is gone: both the inspection and the insurance missing for ten years.
    [RD:1998:2822 art. 35] «por existir la presunción de que el vehículo no existe o no circula al no haberse cumplido las exigencias en materia de inspección ITV obligatoria y de seguro de responsabilidad civil de suscripción obligatoria en los últimos diez años» «no impide que si el vehículo cumple a posteriori las condiciones para poder volver a obtener la autorización administrativa para circular, pueda ser rehabilitado» -/
def presumedGone (yearsWithoutInspection yearsWithoutInsurance : Nat) : Bool := decide (10 ≤ min yearsWithoutInspection yearsWithoutInsurance)

/-- One paid insurance year in the last ten keeps an old car in the register. -/
theorem insured_not_presumed_gone (y i : Nat) (h : i < 10) : presumedGone y i = false := by
  have : min y i ≤ i := Nat.min_le_right _ _
  simp only [presumedGone, decide_eq_false_iff_not]; omega

/-- Vehicle removed for export: it must have left within three months; if it is known to go on driving in Spain after that, it is put back ex officio. [RD:1998:2822 art. 35] «el traslado efectivo del vehículo deberá llevarse a cabo en los siguientes 3 meses» «En caso de que, pasados 3 meses, exista constancia de que el vehículo continúa circulando en España, se procederá de oficio a la rehabilitación del vehículo» -/
def exportBy (removed : Date) : Date := removed.addMonths 3

/-- Voluntary temporary removal ends by itself after a year if no extension is asked for; farm vehicles without term.
    [RD:1998:2822 art. 36] «tendrán una duración máxima de un año desde la fecha de solicitud de baja temporal, excepto en los vehículos agrícolas» «Pasado ese plazo sin que previamente la persona interesada solicite la prórroga de la situación de baja temporal, finalizará la baja temporal y el vehículo volverá a estar en situación activa.» «como máximo dos meses antes de la fecha de finalización de la baja temporal» -/
def temporaryRemovalEnds (asked : Date) (farmVehicle : Bool) : Option Date := if farmVehicle then none else some (asked.addMonths 12)

/-- Whether a request for an extension comes in its window: the last two months of the removal. -/
def extensionInTime (asked request : Date) : Bool :=
  decide (asked.addMonths 10 ≤ request) && decide (request ≤ asked.addMonths 12)

/-- Removed on request of 10 March 2026: extension between 10 January and 10 March 2027; after that the vehicle is active again, with its duties of insurance and inspection. -/
theorem removal_window :
    temporaryRemovalEnds ⟨2026, 3, 10⟩ false = some ⟨2027, 3, 10⟩ ∧ extensionInTime ⟨2026, 3, 10⟩ ⟨2027, 1, 9⟩ = false ∧ extensionInTime ⟨2026, 3, 10⟩ ⟨2027, 1, 10⟩ = true ∧ extensionInTime ⟨2026, 3, 10⟩ ⟨2027, 3, 11⟩ = false := by decide

/-- A vehicle removed for good may come back if found fit, but one for which a treatment centre has issued its certificate only as a historic vehicle, if its special historic interest or singularity is shown and the original frame with the chassis number is kept.
    [RD:1998:2822 art. 38] «podrá obtener de nuevo el permiso o licencia de circulación» «siempre que el vehículo sea declarado apto para circular»
    [RD:2021:265 art. 7] «En ningún caso se podrá preparar para la reutilización un vehículo completo dado de baja definitiva en la Dirección General de Tráfico, ni entero ni por piezas o partes, que puedan ser posteriormente soldadas o ensambladas para formar un vehículo completo.»
    [RD:2021:265 art. da-3] «Se podrá solicitar la rehabilitación de los vehículos dados de baja definitiva y con certificado de destrucción o de tratamiento medioambiental emitido por un CAT, siempre que se acredite que tienen un especial interés histórico o singularidad.» «Estos vehículos deberán conservar sin fundir, al menos, el bastidor original con el número de chasis indeleble grabado en él.» «el informe del Servicio Técnico de Vehículos Históricos dictaminando la concurrencia en el vehículo de los requisitos necesarios para su clasificación como ''histórico''» -/
def mayComeBack (declaredFit destructionCertificate historicInterestShown originalFrameKept : Bool) : Bool :=
  declaredFit && (!destructionCertificate || (historicInterestShown && originalFrameKept))

/-- A certificate of destruction is final for an ordinary car, not for one of historic interest whose frame survives. -/
theorem certificate_final_unless_historic (frame : Bool) :
    mayComeBack true true false frame = false ∧ mayComeBack true true true true = true := by cases frame <;> decide

/-- Loss of force of a permit whose conditions are gone: the holder first gets a term of at most two months to show them; its length is chosen by the office. [RD:1998:2822 art. 51] «concediéndole un plazo máximo de dos meses para acreditar su existencia» «Sin perjuicio de los recursos que contra la misma puedan interponerse» -/
def mayDeclareForceLost (noticed deadlineGiven today : Date) (shown : Bool) : Bool :=
  !shown && decide (noticed < deadlineGiven) && decide (deadlineGiven ≤ noticed.addMonths 2) && decide (deadlineGiven < today)

/-! ## Temporary permits -/

inductive TemporaryUse where
  /-- Bought in another province than the one of registration. -/
  | otherProvince
  /-- Waiting for registration: bought abroad without plates, at an auction, without body, or with foreign plates. -/
  | awaitingRegistration
  /-- Bought in Spain to be registered abroad. -/
  | export
  /-- Makers, importers, dealers (green or red plates), laboratories, museums of historic vehicles: moves, tests, shows. -/
  | business
  deriving DecidableEq, Repr

/-- Last day of a temporary permit. For firms one year, from date to date, from the first day of the month after the issue, without extension.
    [RD:1998:2822 art. 43] «De diez días de duración cuando lo hayan adquirido en provincia distinta a aquella donde pretendan matricularlo» «De sesenta días de duración» «Para su traslado al extranjero a efectos de su matriculación definitiva» «podrán solicitarse y concederse sucesivas prórrogas de la validez de estos permisos por plazos de sesenta días, cuando se pidan antes de expirar su período de vigencia y se justifique que el vehículo no se ha matriculado por causas no imputables al titular» «salvo en el supuesto contemplado en el apartado 1.2.2 anterior»
    [RD:1998:2822 art. 44] «Estos permisos se concederán por un plazo improrrogable de un año, contado desde el día primero del mes siguiente a la fecha de su expedición.»
    [RD:1998:2822 art. 48] «Estos permisos se concederán por el plazo improrrogable de un año» [RD:1998:2822 art. 48-bis] «titulares de museos o de colecciones museográficas de vehículos históricos»
    Reading adopted: the days of a permit are its duration, not a term to act in, so calendar days, the day of issue not counted. -/
def TemporaryUse.lastDay (u : TemporaryUse) (issued : Date) : Date :=
  match u with
  | .otherProvince => issued.addDays 10
  | .awaitingRegistration | .export => issued.addDays 60
  | .business => civilExpiry ((⟨issued.year, issued.month, 1⟩ : Date).addMonths 1) (.years 1)

/-- Only the permit of one who waits for registration may be extended. -/
def TemporaryUse.extendable (u : TemporaryUse) (askedBeforeExpiry notHisFault : Bool) : Bool := u = .awaitingRegistration && askedBeforeExpiry && notHisFault

/-- A business permit issued on 2 March 2026 and one issued on the 30th end on the same day, 1 April 2027. -/
theorem business_permit_month : TemporaryUse.business.lastDay ⟨2026, 3, 2⟩ = ⟨2027, 4, 1⟩ ∧ TemporaryUse.business.lastDay ⟨2026, 3, 30⟩ = ⟨2027, 4, 1⟩ := by decide

/-- What a dealer's permit may not be used for. [RD:1998:2822 art. 46] «Los vehículos entregados a las personas naturales o jurídicas que los hubieran adquirido para su uso no deberán circular al amparo de permisos, boletines y placas temporales de empresa.» «quedando prohibido llevar en ellos carga útil» «El vehículo podrá ser conducido por el posible comprador o por su representante, siempre que vaya a su lado el titular del correspondiente permiso temporal de empresa o un conductor a su servicio.» «no rebasen el número de tres» -/
def dealerPlateUseLawful (alreadyDelivered carriesGoods buyerDrivesAlone : Bool) (occupants : Nat) : Bool :=
  !alreadyDelivered && !carriesGoods && !buyerDrivesAlone && decide (occupants ≤ 3)

/-! ## Technical inspection (*ITV*) -/

inductive Category where
  | moped
  | motorcycle
  /-- The rest of category L: three-wheelers, quads. -/
  | threeWheelerOrQuad
  | car
  /-- Car used as taxi, ambulance or for the transport of school children and minors. -/
  | carForHire
  /-- Car, motorcycle or moped of a driving school. -/
  | drivingSchool
  /-- More than eight seats besides the driver. -/
  | bus
  /-- Goods up to 3.5 tonnes. -/
  | van
  /-- Goods above 3.5 tonnes, and trailers for goods. -/
  | lorry
  | caravanTrailer
  /-- Farm tractor above 40 km/h by construction. -/
  | fastTractor
  | otherFarm
  /-- Special vehicle for works and services that reaches 25 km/h by construction (slower ones are free). -/
  | worksVehicle
  /-- Mobile transformer station, vehicle adapted for circus or fair machinery. -/
  | circusVehicle
  deriving DecidableEq, Repr

/-- Months for which a favourable inspection holds, by the age in months begun since first registration (`monthsBegun`: four years and a day are 49); `none`: still free of inspection.
    [RD:2017:920 art. 6] «Hasta 3 años: Exento.» «Hasta 4 años: Exento.» «De más de 4 años: Bienal. De más de 10 años: Anual.» «Hasta 5 años: Anual.» «De más de 5 años: Semestral.» «Hasta 2 años: Exento.» «De 2 a 6 años: Bienal. De 6 a 10 años: Anual. De más de 10 años: Semestral.» «Hasta 10 años: Anual.» «Hasta seis años: Exento.» «De más de 6 años: Bienal.» «De 4 a 16 años: Bienal. De más de 16 años: Anual.» «Hasta 8 años: Exento.» «Entre 8 y 16 años: Bienal. De más de 16 años: Anual.» «Hasta dos años: Exento.» «De dos a cinco años: Anual.» «De más de cinco años: Semestral.» «Hasta cinco años: Anual.» «Únicamente aquellos cuya velocidad por construcción sea igual o superior a 25 Km/h.» «De 4 a 10 años: Bienal. De más de 10 años: Anual.» «De 4 a 6 años: Bienal. De más de 6 años: Anual.» «Los vehículos quad se equipararán a los de la categoría L» «la antigüedad del vehículo deberá ser computada a partir de la fecha de primera matriculación o puesta en servicio»
    A mixed vehicle follows its goods category. -/
def Category.interval (c : Category) (ageMonths : Nat) : Option Nat :=
  match c with
  | .moped => if ageMonths ≤ 36 then none else some 24
  | .motorcycle | .threeWheelerOrQuad => if ageMonths ≤ 48 then none else some 24
  | .car | .worksVehicle => if ageMonths ≤ 48 then none else if ageMonths ≤ 120 then some 24 else some 12
  | .carForHire | .bus => if ageMonths ≤ 60 then some 12 else some 6
  | .drivingSchool => if ageMonths ≤ 24 then none else if ageMonths ≤ 60 then some 12 else some 6
  | .van => if ageMonths ≤ 24 then none else if ageMonths ≤ 72 then some 24 else if ageMonths ≤ 120 then some 12 else some 6
  | .lorry => if ageMonths ≤ 120 then some 12 else some 6
  | .caravanTrailer => if ageMonths ≤ 72 then none else some 24
  | .fastTractor => if ageMonths ≤ 48 then none else if ageMonths ≤ 192 then some 24 else some 12
  | .otherFarm => if ageMonths ≤ 96 then none else if ageMonths ≤ 192 then some 24 else some 12
  | .circusVehicle => if ageMonths ≤ 48 then none else if ageMonths ≤ 72 then some 24 else some 12

/-- Months begun since first registration: an age of more than four years is reached the day after the anniversary, not a month later. [RD:2017:920 art. 6] «De más de 4 años: Bienal.» -/
def monthsBegun (first day : Date) : Nat :=
  let m := (12 * (day.year - first.year) + (day.month : Int) - (first.month : Int)).toNat
  if first.addMonths m < day then m + 1 else m

/-- A car registered on 10 March 2022 is free of inspection up to 10 March 2026 and not on the 11th. -/
theorem first_inspection_day :
    Category.car.interval (monthsBegun ⟨2022, 3, 10⟩ ⟨2026, 3, 10⟩) = none ∧ Category.car.interval (monthsBegun ⟨2022, 3, 10⟩ ⟨2026, 3, 11⟩) = some 24 := by decide

/-- The older the vehicle, the shorter the interval, in every category. -/
theorem interval_shrinks (c : Category) (a b x y : Nat) (h : a ≤ b) (hx : c.interval a = some x) (hy : c.interval b = some y) : y ≤ x := by
  cases c <;> simp only [Category.interval] at hx hy <;> grind

/-- A car turned into a taxi is at once under a stricter rhythm. -/
theorem taxi_stricter (a x : Nat) (h : Category.car.interval a = some x) : ∃ y, Category.carForHire.interval a = some y ∧ y ≤ x := by
  simp only [Category.interval] at *
  by_cases h1 : a ≤ 60 <;> simp only [h1, ite_true, ite_false]
  · exact ⟨12, rfl, by grind⟩
  · exact ⟨6, rfl, by grind⟩

/-- Last day of validity after a favourable result: from the day of the inspection, but from the old expiry if the inspection was in the thirty calendar days before it.
    [RD:2017:920 art. 6] «se obtendrá adicionando a la fecha en la que el resultado de la inspección haya sido favorable la frecuencia indicada en este artículo. No obstante, si dicha fecha está comprendida en los 30 días naturales precedentes a la expiración del plazo de validez de la inspección anterior, el plazo de validez se obtendrá adicionando la frecuencia correspondiente a la citada fecha de expiración.» -/
def validUntil (favourable : Date) (previousExpiry : Option Date) (months : Nat) : Date :=
  match previousExpiry with
  | some e => if e.addDays (-30) ≤ favourable && favourable ≤ e then e.addMonths months else favourable.addMonths months
  | none => favourable.addMonths months

/-- Expiry on 15 June 2026: the car inspected on 16 May gains to 15 June 2028; one day earlier it only gets to 15 May 2028. -/
theorem thirty_day_window :
    validUntil ⟨2026, 5, 16⟩ (some ⟨2026, 6, 15⟩) 24 = ⟨2028, 6, 15⟩ ∧ validUntil ⟨2026, 5, 15⟩ (some ⟨2026, 6, 15⟩) 24 = ⟨2028, 5, 15⟩ := by decide

inductive Defect where | minor | serious | verySerious deriving DecidableEq, Repr
inductive InspectionResult where | favourable | unfavourable | negative deriving DecidableEq, Repr

/-- [RD:2017:920 art. 9] «Cuando en una inspección técnica no se detecten defectos o sólo se detecten defectos clasificados leves, el resultado de la inspección técnica será favorable.» «Si en una inspección técnica se detectase algún defecto clasificado como muy grave, el resultado de la inspección técnica será negativo.» -/
def inspectionResult (defects : List Defect) : InspectionResult :=
  if defects.contains .verySerious then .negative else if defects.contains .serious then .unfavourable else .favourable

/-- How the vehicle may leave the station.
    [RD:2017:920 art. 11] «No exigen una nueva inspección para comprobar que han sido subsanados, salvo que el vehículo tenga que volver a ser inspeccionado» «inhabilitan al vehículo para circular por las vías públicas excepto para su traslado al taller o, en su caso, para la regularización de su situación y vuelta a una Estación ITV» «se realizará por medios ajenos al propio vehículo» -/
inductive Movement where
  | free
  /-- Only to the workshop and back to a station. -/
  | toWorkshopOnly
  /-- Carried by other means. -/
  | towedOnly
  deriving DecidableEq, Repr

def InspectionResult.movement : InspectionResult → Movement
  | .favourable => .free
  | .unfavourable => .toWorkshopOnly
  | .negative => .towedOnly

/-- Second inspection within two months of the first: only the faulty parts; later the whole vehicle, whatever the sanctions. The station is free to choose.
    [RD:2017:920 art. 11] «en un plazo no superior a dos meses, contados desde la primera inspección técnica desfavorable» «deberá realizarse una inspección técnica completa del vehículo, sin perjuicio de las posibles sanciones que pudieran imponerse» [RD:2017:920 art. 17] «elegirá libremente la estación ITV del territorio nacional» -/
def wholeInspectionAgain (first second : Date) : Bool := decide (first.addMonths 2 < second)

theorem one_very_serious_defect_tows (ds : List Defect) (h : Defect.verySerious ∈ ds) : (inspectionResult ds).movement = .towedOnly := by
  simp [inspectionResult, h, InspectionResult.movement]

/-- A vehicle caught without inspection gets ten days; then the office starts removing it. [RD:2017:920 art. 6] «sin perjuicio de la denuncia que habrán de formular por las infracciones correspondientes» «concederán al titular o arrendatario a largo plazo del vehículo un plazo de 10 días para someter al mismo a inspección técnica» -/
def inspectionAfterStopBy (p : Place) (stopped : Date) : Date := adminDaysExpiry p stopped 10

/-- An inspection before time is due after an accident with serious harm to steering, suspension, transmission, brakes or frame, after changes, on well-founded suspicion, or on a change of use to a stricter rhythm (without technical change and before the first term: only a note on the card).
    [RD:2017:920 art. 6] «deberá ser presentado a inspección antes de su nueva puesta en circulación» «tenga fundada sospecha» «se viera obligado a una frecuencia de inspección más severa o se produjera alguna modificación técnica del vehículo, deberá realizarse una inspección» «sólo se realizará la anotación pertinente en la tarjeta ITV» -/
def earlyInspection (harmToSafetyPart altered foundedSuspicion stricterUse beforeFirstTerm : Bool) : Bool :=
  harmToSafetyPart || altered || foundedSuspicion || (stricterUse && !beforeFirstTerm)

/-! ## Historic vehicles -/

/-- Whether a vehicle may be classed as historic: thirty years, type no longer made, original state; or heritage or a famous past, with no age.
    [RD:2024:892 art. 3] «Haber sido fabricados o matriculados por primera vez hace treinta años como mínimo.» «Haber dejado de producirse sus tipos específicos.» «Estar en su estado original» «con las excepciones que se determinan en el capítulo III de este reglamento» «los que revistan un interés especial por haber pertenecido a alguna personalidad relevante o intervenido en algún acontecimiento con trascendencia histórica» -/
def mayBeHistoric (ageYears : Nat) (typeDiscontinued : Bool) (original : Finding) (heritageOrFamous : Bool) : Finding :=
  if heritageOrFamous then .established else if decide (30 ≤ ageYears) && typeDiscontinued then original else .denied

/-- Months between inspections of a vehicle already classed as historic, on a day, from its making or first registration; `none`: free. Mopeds are always free, motorcycles always go every four years (other vehicles of category L do not share this), a historic vehicle younger than thirty years follows its category. Thirty, forty and forty-five years are reached on the anniversary, more than sixty only the day after.
    [RD:2017:920 art. 6] «Igual o superior a treinta años e inferior a cuarenta años» «Igual o superior a cuarenta años e inferior a cuarenta y cinco años» «Igual o superior a cuarenta y cinco años» «No obstante lo establecido en el párrafo anterior, aquellos vehículos clasificados como históricos con antigüedad superior a sesenta años desde su fabricación o primera matriculación, así como los ciclomotores clasificados como históricos con independencia de su antigüedad, quedarán exentos de someterse a la inspección técnica de vehículos, sin perjuicio de que las personas titulares de estos vehículos puedan someterlos a ITV voluntarias.» -/
def historicInterval (c : Category) (first day : Date) : Option Nat :=
  if c = .moped || first.addYears 60 < day then none
  else if c = .motorcycle then some 48
  else if day < first.addYears 30 then c.interval (monthsBegun first day)
  else if day < first.addYears 40 then some 24 else if day < first.addYears 45 then some 36 else some 48

/-- Classing a car of 35 years as historic doubles its interval; the day after its sixtieth birthday it is free, while the same car not classed goes every year. -/
theorem historic_cars :
    historicInterval .car ⟨1991, 5, 4⟩ ⟨2026, 6, 1⟩ = some 24 ∧ Category.car.interval (35 * 12) = some 12 ∧
    historicInterval .car ⟨1966, 6, 1⟩ ⟨2026, 6, 1⟩ = some 48 ∧ historicInterval .car ⟨1966, 6, 1⟩ ⟨2026, 6, 2⟩ = none ∧ Category.car.interval (61 * 12) = some 12 := by decide

/-- A quad of 35 years does not have the four years of a motorcycle. -/
theorem historic_quad : historicInterval .motorcycle ⟨1991, 5, 4⟩ ⟨2026, 6, 1⟩ = some 48 ∧ historicInterval .threeWheelerOrQuad ⟨1991, 5, 4⟩ ⟨2026, 6, 1⟩ = some 24 := by decide

/-- A holder who declares occasional use may drive at most 96 days in the year. [RD:2024:892 art. 2] «la circulación del vehículo histórico que no exceda de noventa y seis días al año» Group A keeps its ordinary plate if the inspection is in force: [RD:2024:892 art. 4] «dispongan de una matrícula ordinaria en España y tengan la inspección técnica de vehículos en vigor». A vehicle with ordinary Spanish registration may go back to ordinary service, and then «no serán de aplicación para el vehículo ninguna de las condiciones específicas». -/
def occasionalUse (daysDriven : Nat) : Bool := decide (daysDriven ≤ 96)

/-! ## End of life -/

/-- When a vehicle is waste. Two conditions together, or else abandoned, taken apart or shredded in the wrong place, or brought to the centre by the authority after its removal from the road (then already at the handover). Historic vehicles are outside.
    [RD:2021:265 art. 3] «a partir del momento en que se cumplan las dos condiciones siguientes: Que un CAT haya emitido el certificado de destrucción o el certificado de tratamiento medioambiental del vehículo, y que el vehículo se halle en el recinto del CAT» «Tendrán asimismo la consideración de residuo los vehículos abandonados, así como los sometidos a operaciones de descontaminación, separación de componentes, partes o piezas de los mismos en lugares distintos a los CAT o las sometidas a operaciones de fragmentación o cizallamiento en lugares distintos de las instalaciones de fragmentación»
    [RD:2021:265 art. 5] «Los vehículos trasladados a un CAT para su posterior descontaminación y destrucción, de conformidad con el artículo 106 del texto refundido de la Ley sobre Tráfico, Circulación de Vehículos a Motor y Seguridad Vial, aprobado por el Real Decreto Legislativo 6/2015, de 30 de octubre, se considerarán residuos en el momento de la entrega al CAT.»
    [RD:2021:265 art. 2] «Quedan excluidos del ámbito de aplicación de este real decreto los vehículos de época, es decir, los históricos o con valor de colección o destinados a museos» -/
def isWaste (historic certificate atCentre abandoned dismantledElsewhere broughtByAuthority : Bool) : Bool :=
  !historic && ((certificate && atCentre) || abandoned || dismantledElsewhere || (broughtByAuthority && atCentre))

/-- Whether the last holder of a car hands it over free of charge: worth nothing or less, with body and engine, nothing foreign in it, nothing taken off.
    [RD:2021:265 art. 5] «sin perjuicio del cumplimiento de la normativa sobre tráfico, circulación de vehículos a motor y seguridad vial» «dicha entrega no supondrá coste alguno para su titular cuando el automóvil al final de su vida útil carezca de valor de mercado o este sea negativo, siempre que contenga, al menos, la carrocería y el grupo motopropulsor, y que no incluya otros elementos no pertenecientes al mismo ni se le haya realizado ningún tipo de operación previa de desmontaje de componentes, partes o piezas»
    [RD:2021:265 art. 9] «Cuando el automóvil al final de su vida útil tenga un valor negativo de mercado, el productor del automóvil sufragará dicho coste o se hará cargo directamente del tratamiento del automóvil.» -/
def freeHandover (marketValueCents : Int) (bodyAndEngine foreignItems partsTaken : Bool) : Bool :=
  decide (marketValueCents ≤ 0) && bodyAndEngine && !foreignItems && !partsTaken

/-- Selling one door first makes the owner lose the free handover. -/
theorem taking_parts_loses_free_handover (v : Int) (b f : Bool) : freeHandover v b f true = false := by simp [freeHandover]

/-- FINDING: a car that still has a small value is not within the promise of a free handover: the words cover only cars without market value or with a negative one, and the decree gives the holder of the others neither a price nor a right against costs. In practice a price can be agreed; the text leaves it open. -/
theorem small_value_no_promise : freeHandover 5000 true false false = false ∧ freeHandover 0 true false false = true := by decide

/-- Terms after the handover: ten calendar days for the reception point to bring the vehicle to the centre and give the certificate, thirty calendar days for the centre to decontaminate it.
    [RD:2021:265 art. 6] «dispondrá de un plazo de diez días naturales para la entrega del vehículo recepcionado al CAT» «da lugar a la obligación de descontaminación del vehículo al final de su vida útil en el plazo de treinta días naturales» -/
def toCentreBy (received : Date) : Date := received.addDays 10
def decontaminatedBy (certificateIssued : Date) : Date := certificateIssued.addDays 30

/-- Used complete vehicles may be sold only while not removed for good; parts for reuse may be taken out only in a treatment centre, after decontamination and with the certificate issued.
    [RD:2021:265 art. 4] «Podrán ser objeto de compraventa los vehículos completos, usados o de segunda mano, que no hayan causado baja definitiva para retirarlos de la circulación» [RD:2021:265 art. 7] «únicamente podrá realizarse en un CAT y siempre de vehículos que previamente hayan sido descontaminados y se haya emitido el correspondiente certificado de destrucción o de tratamiento medioambiental» «Los CAT no podrán vender vehículos enteros sin descontaminar, ni como residuo ni como producto.» -/
def saleOfWholeVehicle (removedForGood : Bool) : Bool := !removedForGood
def saleOfParts (extractedAtCentre decontaminated certificate : Bool) : Bool := extractedAtCentre && decontaminated && certificate

/-! ## Electronic tolls -/

/-- Class that decides the toll when the provider and the toll charger differ: that of the charger, unless an error is shown.
    [RD:2022:183 art. 8] «prevalecerá la de este último, salvo que pueda demostrarse la existencia de un error» -/
def tollClass {α : Type} (byProvider byCharger : α) (chargerErrorShown : Bool) : α := if chargerErrorShown then byProvider else byCharger

/-- Tolls run up with a device after the provider has put it on the list of invalid ones are not owed by the provider.
    [RD:2022:183 art. 8] «dicho proveedor no será responsable de cualquier futuro peaje devengado a través del uso de dichos EIB» -/
def providerOwes (justifiedNotice : Bool) (listedInvalid : Option Date) (used : Date) : Bool :=
  justifiedNotice && match listedInvalid with
    | some d => decide (used ≤ d)
    | none => true

/-- The user who has paid his provider owes the toll charger nothing more, even if the provider keeps the money. [RD:2022:183 art. 15] «Con el pago de un peaje por parte de un usuario del SET a su proveedor del SET se considerará que quedan cumplidas las obligaciones de pago de dicho usuario respecto al perceptor de peaje en cuestión.» -/
def userStillOwes (paidProvider : Bool) : Bool := !paidProvider

theorem listing_cuts_debt (d u : Date) (j : Bool) (h : d < u) : providerOwes j (some d) u = false := by
  have : ¬ u ≤ d := by
    intro hh
    have h1 : d.toEpochDays < u.toEpochDays := h
    have h2 : u.toEpochDays ≤ d.toEpochDays := hh
    omega
  simp [providerOwes, this]

end SpanishLaw.Public.VehicleRules
