import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Road traffic: speed, alcohol, protection, points, fines

*Ley sobre Tráfico* (Real Decreto Legislativo 6/2015) and *Reglamento General de Circulación* (Real Decreto 1428/2003) as in force after Real Decreto 518/2026, which changed
helmets, gloves and personal mobility vehicles from 1 October 2026. The limit of alcohol for ordinary drivers is still 0,5 g/l. The annexes of the act, with the points and
fines for each excess of speed, are not in the sources: there the points and the fine are an input.

COVERS RDLEG:2015:6 11, 13-14, 21, 47, 63-65, 71, 75-77, 80-82, 89, 93-95, 111-112
COVERS RD:2003:1428 20, 48-50, 117-118
LEFT OUT RDLEG:2015:6 11-bis: automated driving; only a notice to the register
LEFT OUT RDLEG:2015:6 13: police, army and hands-free devices in helmets
LEFT OUT LO:1995:10 379: speeding, driving under the influence below the fixed level, and the penalties (`Criminal/Offences.lean`)
LEFT OUT RDLEG:2015:6 14: medical examination in place of the test
LEFT OUT RDLEG:2015:6 63: bonus points
LEFT OUT RDLEG:2015:6 76, 77: only the infringements of drivers and owners that turn up in contracts and house rules
LEFT OUT RDLEG:2015:6 80: road works, training centres and inspection, fined from 3000 to 20 000 euros
LEFT OUT RDLEG:2015:6 81: criteria of graduation
LEFT OUT RDLEG:2015:6 82: owners of workshops, defects of the vehicle, parking and tolls
LEFT OUT RDLEG:2015:6 95: evidence and proposal of decision
LEFT OUT RD:2003:1428 20: the article of the same number in the annex on cycling events
LEFT OUT RD:2003:1428 38: vehicles that are kept from motorways, except personal mobility vehicles
LEFT OUT RD:2003:1428 48: agricultural and special vehicles, tests, unpaved roads
LEFT OUT RD:2003:1428 49: hazard lights and escort vehicles
LEFT OUT RD:2003:1428 50: urban motorways
LEFT OUT RD:2003:1428 52: lower limits of single drivers and vehicles
LEFT OUT RD:2003:1428 117: vehicles of more than nine seats
LEFT OUT RD:2003:1428 155: hand signals and skates
-/

namespace SpanishLaw.Public.RoadTraffic

open SpanishLaw.Core

/-! ## Alcohol and drugs -/

/-- Who drives. -/
structure Driver where
  age : Nat
  /-- Less than two years since the first permit or licence. -/
  novice : Bool
  /-- Goods vehicle over 3500 kg, more than nine seats, public service, school transport, dangerous goods, emergency or special transport. -/
  professionalVehicle : Bool
  deriving DecidableEq, Repr

/-- Highest alcohol level in blood, in hundredths of a gram for each litre.
    [RD:2003:1428 art. 20] «No podrán circular por las vías […] los conductores de vehículos ni los conductores de bicicletas con una tasa de alcohol en sangre superior a 0,5 gramos por litro, o de
    alcohol en aire espirado superior a 0,25 miligramos por litro.» «no podrán hacerlo con una tasa de alcohol en sangre superior a 0,3 gramos por litro» «durante los dos años siguientes a la obtención
    del permiso o licencia que les habilita para conducir»
    [RDLEG:2015:6 art. 14] «En ningún caso el conductor menor de edad podrá circular por las vías con una tasa de alcohol en sangre superior a 0 gramos por litro» -/
def Driver.bloodLimit (d : Driver) : Nat := if d.age < 18 then 0 else if d.novice || d.professionalVehicle then 30 else 50

/-- The same in breath, in hundredths of a milligram for each litre. [RD:2003:1428 art. 20] «o de alcohol en aire espirado superior a 0,15 miligramos por litro» -/
def Driver.breathLimit (d : Driver) : Nat := if d.age < 18 then 0 else if d.novice || d.professionalVehicle then 15 else 25

/-- The two scales agree: the value in blood is twice the one in breath, for every driver. -/
theorem scales_agree (d : Driver) : d.bloodLimit = 2 * d.breathLimit := by
  unfold Driver.bloodLimit Driver.breathLimit; repeat' split
  all_goals rfl

/-- Nobody has a wider limit than the ordinary driver. -/
theorem ordinary_limit_is_widest (d : Driver) : d.breathLimit ≤ 25 := by
  unfold Driver.breathLimit; repeat' split
  all_goals omega

/-- Fine for alcohol, in cents. [RDLEG:2015:6 art. 80] «Las infracciones previstas en el artículo 77. c) y d) serán sancionadas con multa de 1.000 euros. En el supuesto de conducción con tasas de
    alcohol superiores a las que reglamentariamente se establezcan, esta sanción únicamente se impondrá al conductor que ya hubiera sido sancionado en el año inmediatamente anterior por exceder la tasa de
    alcohol permitida, así como al que circule con una tasa que supere el doble de la permitida.» «las muy graves, con multa de 500 euros»
    [RDLEG:2015:6 art. 77] «Conducir con tasas de alcohol superiores a las que reglamentariamente se establezcan, o con presencia en el organismo de drogas.»
    `none`: a crime and no infringement, «cuando no sean constitutivas de delito»; with a motor vehicle it always is one above 0,60 in breath, and can be below, if the driver is under the influence.
    [LO:1995:10 art. 379] «En todo caso será condenado con dichas penas el que condujere con una tasa de alcohol en aire espirado superior a 0,60 miligramos por litro»
    `breath`: hundredths of a milligram for each litre. -/
def alcoholFine (d : Driver) (motorVehicle : Bool) (breath : Nat) (sanctionedLastYear : Bool) : Option NatCents :=
  if breath ≤ d.breathLimit then some 0
  else if motorVehicle && decide (60 < breath) then none
  else if sanctionedLastYear || decide (2 * d.breathLimit < breath) then some (euros 1000)
  else some (euros 500)

/-- The lower fine never reaches a driver under eighteen: the permitted level is zero, so that any alcohol at all is more than twice the permitted one. -/
theorem minors_always_pay_double (d : Driver) (m : Bool) (b : Nat) (r : Bool) (h : d.age < 18) (k : 0 < b) (c : b ≤ 60) :
    alcoholFine d m b r = some (euros 1000) := by
  have e : d.breathLimit = 0 := by simp [Driver.breathLimit, h]
  have : ¬ b ≤ 0 := by omega
  have n : ¬ 60 < b := by omega
  simp [alcoholFine, e, k, this, n]

theorem fifty_is_not_yet_double :
    alcoholFine ⟨40, false, false⟩ true 25 false = some 0 ∧ alcoholFine ⟨40, false, false⟩ true 50 false = some (euros 500) ∧
    alcoholFine ⟨40, false, false⟩ true 51 false = some (euros 1000) ∧ alcoholFine ⟨40, false, false⟩ true 61 false = none ∧
    alcoholFine ⟨40, false, true⟩ true 25 false = some (euros 500) ∧ alcoholFine ⟨40, true, false⟩ true 31 false = some (euros 1000) := by decide

/-- Drugs: any presence, unless prescribed. [RDLEG:2015:6 art. 14] «con presencia de drogas en el organismo, de las que se excluyen aquellas sustancias que se utilicen bajo prescripción facultativa y con una
    finalidad terapéutica, siempre que se esté en condiciones de utilizar el vehículo conforme a la obligación de diligencia» -/
def drugsForbid (present prescribedAndTherapeutic fitToDrive : Bool) : Bool := present && !(prescribedAndTherapeutic && fitToDrive)

/-- Who must take the test. [RDLEG:2015:6 art. 14] «El conductor de un vehículo está obligado a someterse a las pruebas para la detección de alcohol o de la presencia de drogas en el organismo» «Igualmente
    quedan obligados los demás usuarios de la vía cuando se hallen implicados en un accidente de tráfico o hayan cometido una infracción» «cuando existan razones justificadas que impidan realizar estas pruebas»
    «Cuando la prueba de contraste arroje un resultado positivo será abonada por el interesado.» «consistirán preferentemente en análisis de sangre, salvo causas excepcionales debidamente justificadas» -/
def mustTakeTest (driving accidentOrInfringement : Bool) : Bool := driving || accidentOrInfringement

/-! ## Speed -/

inductive Vehicle where
  /-- Car, motorcycle, camper up to 3500 kg, pick-up. -/
  | carOrMotorcycle
  /-- Lorry, van, heavy camper, articulated vehicle, car with trailer, and all others that are not named. -/
  | lorryOrVan
  /-- Bus, vehicle derived from a car, mixed adaptable vehicle. -/
  | bus
  deriving DecidableEq, Repr

inductive Road where
  | motorway
  | conventional
  /-- In town: single platform for carriageway and pavement. -/
  | sharedPlatform
  | oneLaneEachWay
  | twoOrMoreLanesEachWay
  /-- Stretch of a main road through a town. -/
  | throughTown
  deriving DecidableEq, Repr

/-- General maximum speed in kilometres an hour, where no sign says otherwise.
    [RD:2003:1428 art. 48] «Las velocidades máximas que no deberán ser rebasadas, salvo en los supuestos previstos en el artículo 51, son las siguientes» «Autopista y autovía | 120 | 90 | 100»
    «Convencional | 90 | 80 | 90»
    [RD:2003:1428 art. 50] «20 km/h en vías que dispongan de plataforma única de calzada y acera.» «30 km/h en vías de un único carril por sentido de circulación.» «50 km/h en vías de dos o más carriles por
    sentido de circulación.» «El límite genérico de velocidad en travesías es de 50 km/h para todo tipo de vehículos.»
    [RDLEG:2015:6 art. 21] «En defecto de señalización específica se cumplirá la genérica establecida para cada vía.» -/
def generalLimit (v : Vehicle) : Road → Nat
  | .motorway => match v with
    | .carOrMotorcycle => 120
    | .lorryOrVan => 90
    | .bus => 100
  | .conventional => match v with
    | .lorryOrVan => 80
    | _ => 90
  | .sharedPlatform => 20
  | .oneLaneEachWay => 30
  | .twoOrMoreLanesEachWay | .throughTown => 50

/-- What is carried. -/
inductive Load where
  | ordinary
  | schoolOrMinors
  | dangerousGoods
  /-- A bus with passengers who stand, or without belts. -/
  | standingOrNoBelts
  deriving DecidableEq, Repr

def Road.outsideTown : Road → Bool
  | .motorway | .conventional => true
  | _ => false

/-- Limit of a vehicle by its kind and load, before any sign (for buses with standing passengers: in the wording from 1 October 2026).
    [RD:2003:1428 art. 48] «la velocidad máxima, cualquiera que sea el tipo de vía fuera de poblado, será de 80 kilómetros por hora»
    [RD:2003:1428 art. 50] «los vehículos que transporten mercancías peligrosas circularán como máximo a 40 km/h» -/
def ownLimit (v : Vehicle) (r : Road) (l : Load) : Nat :=
  let g := generalLimit v r
  match l with
  | .ordinary => g
  | .schoolOrMinors => if r.outsideTown then g - 10 else g
  | .dangerousGoods => if r.outsideTown then g - 10 else min g 40
  | .standingOrNoBelts => if r.outsideTown then min g 80 else g

/-- The limit that counts: the sign, then the one of the vehicle, ten less outside towns for schools and dangerous goods.
    [RD:2003:1428 art. 48] «Para los vehículos que realicen transporte escolar y de menores o que transporten mercancías peligrosas, se reducirá en 10 kilómetros por hora la velocidad máxima fijada en el párrafo
    a)» [RD:2003:1428 art. 52] «Sobre las velocidades máximas indicadas en los artículos anteriores prevalecerán las que se fijen» «A través de las correspondientes señales.»
    Reading adopted: a sign that is higher than the general limit raises it only for ordinary cars and motorcycles, and in towns for all but dangerous goods; it does not free lorries and buses
    from the limit of their kind. [RD:2003:1428 art. 48] «el titular de la vía podrá fijar un límite máximo de 100 km/h para turismos, motocicletas y autocaravanas»
    [RD:2003:1428 art. 50] «podrá aumentar la velocidad en vías de un único carril por sentido hasta una velocidad máxima de 50 km/h, previa señalización específica» -/
def limit (v : Vehicle) (r : Road) (sign : Option Nat) (l : Load) : Nat :=
  match sign with
  | none => ownLimit v r l
  | some s => if (v == .carOrMotorcycle && l == .ordinary) || (!r.outsideTown && l != .dangerousGoods) then s else min s (ownLimit v r l)

theorem lorry_under_a_sign_for_cars :
    limit .carOrMotorcycle .conventional (some 100) .ordinary = 100 ∧ limit .lorryOrVan .conventional (some 100) .ordinary = 80 ∧
    limit .bus .motorway none .standingOrNoBelts = 80 ∧ limit .lorryOrVan .throughTown none .dangerousGoods = 40 := by decide

/-- No load makes a vehicle faster. -/
theorem loads_only_slow_down (v : Vehicle) (r : Road) (l : Load) : ownLimit v r l ≤ ownLimit v r .ordinary := by
  cases v <;> cases r <;> cases l <;> decide

/-- Hiring a lorry never lets one drive faster than a car. -/
theorem cars_are_never_slower (v : Vehicle) (r : Road) : generalLimit v r ≤ generalLimit .carOrMotorcycle r := by cases v <;> cases r <;> decide

/-- FINDING: art. 48 still allows higher speeds [RD:2003:1428 art. 48] «en los supuestos previstos en el artículo 51», but art. 51, on overtaking, was repealed from 21 March 2022: the exception is empty. `extra`: kilometres an hour that were allowed
    above the limit when overtaking. -/
def overtakingExtra (day : Date) (extra : Nat) : Nat := if day < ⟨2022, 3, 21⟩ then extra else 0

theorem no_extra_for_overtaking (d : Date) (e : Nat) (h : ¬ d < ⟨2022, 3, 21⟩) : overtakingExtra d e = 0 := by simp [overtakingExtra, h]

/-- Lowest speed on a motorway. [RD:2003:1428 art. 49] «se prohíbe la circulación en autopistas y autovías de vehículos a motor a una velocidad inferior a 60 kilómetros por hora, y en las restantes vías, a una velocidad inferior a
    la mitad de la genérica señalada para cada categoría de vehículos» -/
def lowestSpeed (v : Vehicle) (r : Road) : Nat := if r = .motorway then 60 else generalLimit v r / 2

theorem speed_window_is_open (v : Vehicle) (r : Road) : lowestSpeed v r < generalLimit v r := by cases v <;> cases r <;> decide

/-! ## Belts, helmets, devices -/

inductive Rider where
  /-- Motorcycle, moped, three-wheeler, quad; `cage`: with a protective structure and belts, so noted in its papers. -/
  | motorcycle (professional cage : Bool)
  | bicycle (professional : Bool)
  | personalMobility (professional : Bool)
  deriving DecidableEq, Repr

/-- Whether the rider must wear a helmet, on days from 1 October 2026.
    [RD:2003:1428 art. 118] «Cascos de protección homologados conforme al Reglamento UNECE R22, adecuadamente abrochados, cuando circulen en todo tipo de vías.» «en las vías interurbanas, siendo obligatorio su uso por los menores de
    dieciséis años en todo tipo de vías» «Los conductores que desarrollen su actividad profesional circulando en bicicletas y demás ciclos, están obligados a utilizar adecuadamente abrochado casco de protección homologado o certificado en
    vías urbanas y travesías.» «quedarán exentos de utilizar el casco de protección, los guantes de protección y el calzado cerrado, viniendo obligados a usar el referido cinturón de seguridad» «Los conductores de vehículos de movilidad personal están obligados a utilizar adecuadamente abrochado casco de protección homologado o certificado.»
    [RDLEG:2015:6 art. 47] «El conductor de un vehículo de movilidad personal estará obligado a utilizar casco de protección en los términos que reglamentariamente se determine.» -/
def helmet (r : Rider) (age : Nat) (outsideTown : Bool) : Bool :=
  match r with
  | .motorcycle _ cage => !cage
  | .personalMobility _ => true
  | .bicycle professional => outsideTown || decide (age < 16) || professional

/-- A courier on a bicycle needs a helmet in town, the customer beside him does not. -/
theorem courier_needs_helmet : helmet (.bicycle true) 30 false = true ∧ helmet (.bicycle false) 30 false = false := by decide

/-- Reflecting vest for those who ride for a living, on every road, motorcycles included. [RD:2003:1428 art. 118] «Los conductores que desarrollen su actividad profesional circulando en los vehículos mencionados en los apartados 1, 2 y 3, deberán utilizar un
    chaleco reflectante de alta visibilidad» -/
def vestWhileRiding : Rider → Bool
  | .motorcycle professional _ | .bicycle professional | .personalMobility professional => professional

/-- Every courier on two wheels wears the vest, also when a structure frees him from the helmet. -/
theorem couriers_wear_the_vest (c : Bool) :
    vestWhileRiding (.motorcycle true c) = true ∧ vestWhileRiding (.bicycle true) = true ∧ vestWhileRiding (.personalMobility true) = true := by cases c <;> decide

/-- Gloves are for roads outside towns only. [RD:2003:1428 art. 118] «Guantes de protección cuando circulen por vías interurbanas.» «Calzado cerrado, que cubra todo el pie, cuando circulen en todo tipo de vías.» -/
def glovesNeeded (r : Rider) (outsideTown : Bool) : Bool :=
  match r with
  | .motorcycle _ cage => !cage && outsideTown
  | _ => false

/-- Personal mobility vehicles (scooters). [RD:2003:1428 art. 155] «No podrán conducir vehículos de movilidad personal los menores de quince años.» «la Autoridad municipal regulará las vías y las zonas por donde podrán circular»
    «Los vehículos de movilidad personal deberán llevar siempre encendido el alumbrado.» -/
def mayRideScooter (age : Nat) : Bool := decide (15 ≤ age)

/-- Where they are forbidden. [RD:2003:1428 art. 38] «Se prohíbe circular con vehículos de movilidad personal» «Por autopistas y autovías.» «Por travesías.» «Por vías interurbanas y por túneles urbanos, salvo que se trate de vías ciclistas» «y vías en las que esté prohibida la circulación de vehículos de motor, siempre que no esté prohibido por la señalización» -/
inductive ScooterPlace where
  | motorway | throughTown | outsideTown | urbanTunnel
  /-- Cycle way or road closed to motor vehicles, with no sign against it. -/
  | cycleWay
  /-- Only where the municipality admits it. -/
  | urbanStreet (municipalityAdmits : Bool)
  deriving DecidableEq, Repr

def scooterAllowed : ScooterPlace → Bool
  | .cycleWay => true
  | .urbanStreet a => a
  | _ => false

/-- Children in cars of up to nine seats. [RD:2003:1428 art. 117] «los menores de edad de estatura igual o inferior a 135 centímetros deberán utilizar sistemas de retención infantil» «Dichos ocupantes deberán situarse en los asientos traseros.
    Excepcionalmente podrán ocupar el asiento delantero» «Cuando el vehículo no disponga de asientos traseros.» «Cuando todos los asientos traseros estén ya ocupados por los menores» «Cuando no sea posible instalar en dichos asientos todos
    los sistemas de retención infantil.» Height in centimetres. -/
def childSeatNeeded (age height : Nat) : Bool := decide (age < 18) && decide (height ≤ 135)

def childMaySitInFront (age height : Nat) (noRearSeats rearFullOfChildren noRoomForSeat : Bool) : Bool :=
  !childSeatNeeded age height || noRearSeats || rearFullOfChildren || noRoomForSeat

/-- Children on motorcycles. [RDLEG:2015:6 art. 13] «Queda prohibido circular con menores de doce años como pasajeros de ciclomotores o motocicletas, con o sin sidecar, por cualquier clase de vía. Excepcionalmente, se permite esta circulación a
    partir de los siete años, siempre que los conductores sean el padre, la madre, el tutor o una persona mayor de edad autorizada por ellos, utilicen casco homologado» -/
def childOnMotorcycle (age : Nat) (parentOrAuthorisedAdult approvedHelmet : Bool) : Bool := (decide (12 ≤ age) || (decide (7 ≤ age) && parentOrAuthorisedAdult)) && approvedHelmet

/-- Telephones. [RDLEG:2015:6 art. 13] «Se prohíbe la utilización durante la conducción de dispositivos de telefonía móvil, navegadores o cualquier otro medio o sistema de comunicación, excepto cuando el desarrollo de la comunicación tenga lugar sin
    emplear las manos ni usar cascos, auriculares o instrumentos similares.» -/
def telephoneAllowed (byHand withEarphones : Bool) : Bool := !byHand && !withEarphones

/-- Detectors and jammers. [RDLEG:2015:6 art. 13] «Asimismo se prohíbe llevar en el vehículo mecanismos de detección de radares o cinemómetros. Quedan excluidos de esta prohibición los mecanismos de aviso que informan de la posición de los sistemas de
    vigilancia del tráfico.» -/
inductive RadarDevice where
  | warnsOfKnownPositions | detector | jammer
  deriving DecidableEq, Repr

def RadarDevice.allowed : RadarDevice → Bool
  | .warnsOfKnownPositions => true
  | _ => false

/-! ## Fines -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Ordinary fine, the highest one for minor infringements; speeding has its own table.
    [RDLEG:2015:6 art. 80] «Las infracciones leves serán sancionadas con multa de hasta 100 euros; las graves, con multa de 200 euros, y las muy graves, con multa de 500 euros. No obstante, las infracciones consistentes en no respetar los límites de velocidad se
    sancionarán en la cuantía prevista en el anexo IV.» -/
def Gravity.fine : Gravity → NatCents
  | .minor => euros 100
  | .serious => euros 200
  | .verySerious => euros 500

/-- [RDLEG:2015:6 art. 75] «Incumplir las normas contenidas en esta Ley que no se califiquen expresamente como infracciones graves o muy graves en los artículos siguientes»
    [RDLEG:2015:6 art. 76] «Utilizar, sujetándolo con la mano, o manteniéndolo ajustado entre el casco y la cabeza del usuario, dispositivos de telefonía móvil mientras se conduce» «No hacer uso, o no hacerlo de forma adecuada, del cinturón de seguridad»
    «No respetar la luz roja de un semáforo.» «Incumplir la obligación de impedir que el vehículo sea conducido por quien nunca haya obtenido el permiso» «No respetar las restricciones de circulación derivadas de la aplicación de los protocolos ante
    episodios de contaminación y de las zonas de bajas emisiones.»
    [RDLEG:2015:6 art. 77] «Conducir un vehículo careciendo del permiso o licencia de conducción correspondiente.» «Aumentar en más del 50 por ciento los tiempos de conducción o minorar en más del 50 por ciento los tiempos de descanso»
    «Conducir vehículos que tengan instalados inhibidores de radares o cinemómetros» -/
inductive Infringement where
  | telephoneInHand | noBeltOrHelmet | redLight | lettingUnlicensedDrive | lowEmissionZone
  | drivingWithoutPermit | drivingTimesByHalf | jammerInstalled
  | tollUnpaid
  deriving DecidableEq, Repr

def Infringement.gravity : Infringement → Gravity
  | .tollUnpaid => .minor
  | .telephoneInHand | .noBeltOrHelmet | .redLight | .lettingUnlicensedDrive | .lowEmissionZone => .serious
  | .drivingWithoutPermit | .drivingTimesByHalf | .jammerInstalled => .verySerious

/-- [RDLEG:2015:6 art. 80] «La infracción recogida en el artículo 77. h) se sancionará con multa de 6.000 euros.» -/
def Infringement.fine (i : Infringement) : NatCents := if i = .jammerInstalled then euros 6000 else i.gravity.fine

/-- Highest fine with aggravation; not for the fixed ones of 1000 and 6000 euros and of the owner's silence.
    [RDLEG:2015:6 art. 81] «La cuantía de las multas establecidas en el artículo 80.1 y en el anexo IV» «podrá incrementarse en un 30 por ciento» -/
def aggravated (fine : NatCents) : NatCents := fine * 130 / 100

/-- The owner does not say who drove. [RDLEG:2015:6 art. 80] «será el doble de la prevista para la infracción originaria que la motivó, si es infracción leve, y el triple, si es infracción grave o muy grave»
    [RDLEG:2015:6 art. 77] «Incumplir el titular o el arrendatario del vehículo con el que se haya cometido la infracción la obligación de identificar verazmente al conductor responsable de dicha infracción, cuando sean debidamente requeridos para ello en el plazo
    establecido.» -/
def silenceOfOwner (original : Gravity) (originalFine : Nat) : Nat := originalFine * if original = .minor then 2 else 3

/-- A company that pays rather than names its driver always pays more. -/
theorem silence_costs_more (g : Gravity) (f : Nat) (h : 0 < f) : f < silenceOfOwner g f := by
  cases g <;> simp [silenceOfOwner] <;> omega

/-- Whether the reduction for payment within twenty days exists for the infringement.
    [RDLEG:2015:6 art. 93] «dispondrá de un plazo de veinte días naturales para realizar el pago voluntario con reducción de la sanción de multa, o para formular las alegaciones» «El procedimiento sancionador abreviado no será de aplicación a las infracciones previstas
    en el artículo 77.h), j), n), ñ), o), p), q), r), s) y t).» -/
def reductionExists (excludedParagraph : Bool) : Bool := !excludedParagraph

/-- Last day for the payment with reduction, in days of the calendar. [RDLEG:2015:6 art. 94] «dentro del plazo de veinte días naturales contados desde el día siguiente al de su notificación»
    Reading adopted: the last day moves to the next working day by the rule of the act on administrative procedure. -/
def reducedPaymentBy (p : Place) (notified : Date) : Date := adminExpiry p notified (.days 20)

/-- What is paid. [RDLEG:2015:6 art. 94] «La reducción del 50 por ciento del importe de la sanción.» «La renuncia a formular alegaciones. En el caso de que se formulen se tendrán por no presentadas.»
    So objections made besides do not take the reduction away; the payment takes them away. Only the courts remain: «siendo recurrible únicamente ante el orden jurisdiccional contencioso-administrativo» -/
def payable (p : Place) (fine : Nat) (notified paid : Date) (excludedParagraph : Bool) : Nat :=
  if reductionExists excludedParagraph && decide (paid ≤ reducedPaymentBy p notified) then fine / 2 else fine

theorem half_or_whole (p : Place) (f : Nat) (n d : Date) (e : Bool) : payable p f n d e ≤ f := by
  unfold payable; split <;> omega

/-- A fine of 200 euros notified on 2 March 2026: 100 euros until Monday 23 March. -/
theorem reduction_example :
    payable .plain (euros 200) ⟨2026, 3, 2⟩ ⟨2026, 3, 23⟩ false = euros 100 ∧ payable .plain (euros 200) ⟨2026, 3, 2⟩ ⟨2026, 3, 24⟩ false = euros 200 := by decide

/-- Silence of the person reported: neither objections nor payment within the twenty days. [RDLEG:2015:6 art. 95] «ésta surtirá el efecto de acto resolutorio del procedimiento sancionador en los siguientes casos» «Infracciones leves en todos los casos.» «Infracciones graves que no supongan la detracción de puntos cuya notificación no se haya
    podido efectuar en el acto de la denuncia.» «Infracciones graves y muy graves cuya notificación se efectuase en el acto de la denuncia, supongan o no la detracción de puntos.» «la sanción podrá ejecutarse transcurridos treinta días naturales desde la notificación de la denuncia» -/
def reportBecomesDecision (g : Gravity) (points notifiedOnTheSpot : Bool) : Bool :=
  match g with
  | .minor => true
  | .serious => notifiedOnTheSpot || !points
  | .verySerious => notifiedOnTheSpot

/-- When notice can wait. [RDLEG:2015:6 art. 89] «Las denuncias se notificarán en el acto al denunciado.» «No obstante, la notificación podrá efectuarse en un momento posterior siempre que se dé alguna de las siguientes circunstancias» «Que se haya tenido conocimiento de la
    infracción a través de medios de captación y reproducción de imágenes que permitan la identificación del vehículo.» -/
def laterNoticeAllowed (stoppingDangerous parkedAndAbsent byCamera agentCannotFollow : Bool) : Bool := stoppingDangerous || parkedAndAbsent || byCamera || agentCannotFollow

/-! ## Limitation -/

/-- Last day before the infringement is time-barred, if nothing interrupts. The day of the facts counts: three months from 10 March end on 9 June.
    [RDLEG:2015:6 art. 112] «será de tres meses para las infracciones leves y de seis meses para las infracciones graves y muy graves. El plazo de prescripción comenzará a contar a partir del mismo día en que los hechos se hubieran cometido.» «La prescripción se interrumpe por cualquier actuación administrativa de la que tenga conocimiento el denunciado o esté encaminada a averiguar su
    identidad o domicilio» -/
def barredAfter (g : Gravity) (facts : Date) : Date := (facts.addMonths (if g = .minor then 3 else 6)).addDays (-1)

/-- Months after which a proceeding without decision lapses. [RDLEG:2015:6 art. 112] «Si no se hubiera producido la resolución sancionadora transcurrido un año desde la iniciación del procedimiento, se producirá su caducidad» -/
def lapseMonths : Nat := 12

/-- Years after which the sanction can no longer be carried out. [RDLEG:2015:6 art. 112] «El plazo de prescripción de las sanciones consistentes en multa será de cuatro años y el de la suspensión prevista en el artículo 80 será de un año» -/
def sanctionLimitationYears (isFine : Bool) : Nat := if isFine then 4 else 1

/-! ## Who answers -/

/-- The person who answers for a fine when the vehicle was not stopped. -/
inductive Answers where
  | driver | habitualDriver | identifiedByOwner | shortTermHirer
  deriving DecidableEq, Repr

/-- [RDLEG:2015:6 art. 82] «La responsabilidad por las infracciones a lo dispuesto en esta ley recaerá directamente en el autor del hecho en que consista la infracción. No obstante» «En los supuestos en que no tenga lugar la detención del vehículo y éste tuviese designado un conductor habitual, la
    responsabilidad recaerá en éste, salvo que acredite que era otro el conductor o la sustracción del vehículo.» «será responsable el conductor identificado por el titular o el arrendatario a largo plazo» «En las empresas de arrendamiento de vehículos a corto plazo será responsable el
    arrendatario del vehículo. En caso de que éste manifestara no ser el conductor, o fuese persona jurídica, le corresponderán las obligaciones que para el titular establece el artículo 11.»
    [RDLEG:2015:6 art. 11] «El titular del vehículo puede comunicar al Registro de Vehículos del organismo autónomo Jefatura Central de Tráfico la identidad del conductor habitual del mismo.» -/
def answers (stopped shortTermHire habitualDriverRegistered provedOther : Bool) : Answers :=
  if stopped || provedOther then .driver
  else if shortTermHire then .shortTermHirer
  else if habitualDriverRegistered then .habitualDriver
  else .identifiedByOwner

/-- Whether the driver answers for his passengers: helmet and age on a motorcycle, child seat in a car, except the professional driver who serves the public.
    [RDLEG:2015:6 art. 82] «será responsable por la no utilización del casco de protección por el pasajero, así como por transportar pasajeros que no cuenten con la edad mínima exigida. Asimismo, el conductor del vehículo será responsable por la no utilización de los sistemas de retención infantil, con la excepción prevista en el artículo 13.4
    cuando se trate de conductores profesionales.» -/
def driverAnswersForPassenger (childSeat professionalPublicService : Bool) : Bool := !(childSeat && professionalPublicService)

/-- What the registered owner or long-term hirer answers for himself. [RDLEG:2015:6 art. 82] «será en todo caso responsable de las infracciones relativas a la documentación del vehículo, a los reconocimientos periódicos y a su estado de conservación, cuando las deficiencias afecten a las condiciones de seguridad del vehículo» «será responsable de las
    infracciones por estacionamiento o por impago de los peajes de las vías que lo tengan regulado, salvo en los supuestos en que el vehículo tuviese designado un conductor habitual o se indique un conductor responsable del hecho» -/
inductive OwnerMatter where
  | papersInspectionCondition | parkingOrToll
  deriving DecidableEq, Repr

def OwnerMatter.ownerAnswers (m : OwnerMatter) (habitualDriver driverNamed : Bool) : Bool :=
  match m with
  | .papersInspectionCondition => true
  | .parkingOrToll => !habitualDriver && !driverNamed

/-- Fines of minors: parents, guardians and carers answer jointly, in this order.
    [RDLEG:2015:6 art. 82] «Cuando la autoría de los hechos cometidos corresponda a un menor de dieciocho años, responderán solidariamente con él de la multa impuesta sus padres, tutores, acogedores y guardadores legales o de hecho, por este orden» -/
def parentsAnswer (age : Nat) : Bool := decide (age < 18)

/-- Whether the owner pays if the driver does not, with recourse for all of it.
    [RDLEG:2015:6 art. 111] «serán responsables subsidiarios en caso de impago de la multa impuesta al conductor, salvo en los siguientes supuestos» «Robo, hurto o cualquier otro uso en el que quede acreditado que el vehículo fue utilizado en contra de su voluntad.» «Cuando el titular sea
    una empresa de alquiler sin conductor.» «Cuando el vehículo tenga designado un arrendatario a largo plazo» «Cuando el vehículo tenga designado un conductor habitual» «tiene derecho de reembolso contra el infractor por la totalidad de lo que haya satisfecho» -/
def ownerPaysInTheEnd (againstWill hireCompany longTermHirer habitualDriver : Bool) : Bool := !(againstWill || hireCompany || longTermHirer || habitualDriver)

/-- An employer who registers the habitual driver of a company car does not answer for the unpaid fines. -/
theorem register_the_driver (a b c : Bool) : ownerPaysInTheEnd a b c true = false := by simp [ownerPaysInTheEnd]

/-! ## Points -/

/-- Points at the start. [RDLEG:2015:6 art. 63] «se le asignará un crédito inicial de doce puntos» «Excepcionalmente se asignará un crédito inicial de ocho puntos» «con una antigüedad no superior a tres años, salvo que ya fuera titular de otro permiso de conducción con aquella antigüedad»
    «que, tras perder su asignación total de puntos, ha obtenido nuevamente el permiso o la licencia de conducción» -/
def initialPoints (firstThreeYears afterTotalLoss : Bool) : Nat := if firstThreeYears || afterTotalLoss then 8 else 12

/-- Points lost for the infringements of one day; `grave`: one of those of art. 77 that lift the cap.
    [RDLEG:2015:6 art. 64] «Los conductores no perderán más de ocho puntos por acumulación de infracciones en un solo día, salvo que concurra alguna de las infracciones muy graves a que se refieren los párrafos a), c), d), e), f), g), h) e i) del artículo 77» -/
def lostInADay (points : List Nat) (grave : Bool) : Nat :=
  let sum := points.foldl (· + ·) 0
  if grave then sum else min sum 8

/-- The cap protects the experienced driver but not the novice: eight points are all that a permit of the first three years has. -/
theorem cap_takes_everything_from_novices : initialPoints true false - lostInADay [4, 4, 3] false = 0 ∧ initialPoints false false - lostInADay [4, 4, 3] false = 4 := by decide

/-- Points are taken only for driving a vehicle for which a permit is needed: a scooter or a bicycle costs none.
    [RDLEG:2015:6 art. 65] «únicamente se producirá cuando el hecho del que se deriva la detracción de puntos se produzca con ocasión de la conducción de un vehículo para el que se exija permiso o licencia de conducción» -/
def takesPoints (permitNeeded : Bool) (listed : Bool) : Bool := permitNeeded && listed

/-- The whole credit is back after two years without a final sanction that costs points; a course gives back six at most.
    [RDLEG:2015:6 art. 65] «Transcurridos dos años sin haber sido sancionados en firme en vía administrativa por la comisión de infracciones que lleven aparejada la pérdida de puntos» «hasta un máximo de seis puntos, por una sola vez cada dos años, realizando y superando con aprovechamiento un curso
    de sensibilización y reeducación vial, con la excepción de los conductores profesionales que podrán realizar el citado curso con frecuencia anual» -/
def pointsAfter (now : Nat) (twoCleanYears courseTaken : Bool) : Nat := if twoCleanYears then max now 12 else if courseTaken then min 12 (now + 6) else now

/-- Months without permit after all points are lost. [RDLEG:2015:6 art. 71] «no podrá obtener un nuevo permiso o una nueva licencia de conducción hasta transcurridos seis meses desde la notificación del acuerdo. Este plazo se reducirá a tres meses en el caso de conductores profesionales.» «hasta
    transcurridos doce meses desde la notificación del acuerdo. Este plazo se reducirá a seis meses en el caso de conductores profesionales» -/
def monthsWithoutPermit (professional againWithinThreeYears : Bool) : Nat := (if againWithinThreeYears then 12 else 6) / if professional then 2 else 1

theorem professional_waits_half (a : Bool) : 2 * monthsWithoutPermit true a = monthsWithoutPermit false a := by cases a <;> decide

end SpanishLaw.Public.RoadTraffic
