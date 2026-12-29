import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Land transport: authorisations, taxis and hired cars with driver, loading by drivers, fines

*Ley de Ordenación de los Transportes Terrestres* (Ley 16/1987) and its regulation (Real Decreto 1211/1990). Regional and municipal rules on taxis and hired cars are outside; the driving and resting times are
in regulations of the Union and only their sanctions are here. The contract of carriage of goods and the luggage of passengers are in `Civil/Carriage.lean`.

COVERS L:1987:16 22, 38, 42-43, 48, 54, 91, 99, 101-102, 133, 138, 140-143, 145-146, da-13
COVERS RD:1990:1211 123, 180-182
COVERS RDL:2018:13 da-1, dt-unica
LEFT OUT RDL:2018:13 dt-unica: habitual use in the own territory and how to ask for a longer time
LEFT OUT RDL:2018:13 da-1: what exactly each community changed
LEFT OUT L:1987:16 102: carriage of the staff of a firm, papers on board
LEFT OUT L:1987:16 133: shared vehicles
LEFT OUT L:1987:16 22: regular lines, travel agencies, cooperatives

LEFT OUT L:1987:16 42: place of the authorisation
LEFT OUT L:1987:16 43: temporary continuation without a requirement
LEFT OUT L:1987:16 48: regional limits on numbers of taxis, less strict proportions
LEFT OUT L:1987:16 54: cooperation between carriers, trailers
LEFT OUT L:1987:16 99: parcels, sale of single seats, regional criteria of traffic and emissions for new hired-car authorisations
LEFT OUT L:1987:16 138: several infringements in one journey, disobedient drivers
LEFT OUT L:1987:16 140: dangerous goods, tachographs, public lines, falsification
LEFT OUT L:1987:16 141, 142: most of the serious and minor infringements
LEFT OUT L:1987:16 143: immobilisation and loss of good repute
LEFT OUT L:1987:16 146: notices, payment on the road, offenders who do not live in Spain
LEFT OUT L:1987:16 da-13: protection of animals in transport
LEFT OUT RD:1990:1211 123: loss of the municipal licence
LEFT OUT RD:1990:1211 182: distinctive signs of the communities
LEFT OUT RD:1990:1211 181: age and power of the vehicles
-/

namespace SpanishLaw.Public.Transport

open SpanishLaw.Core

/-! ## Who needs an authorisation -/

/-- What the journey is. -/
structure Journey where
  /-- For others and for pay, not for the needs of one's own firm or household. -/
  forOthers : Bool
  /-- Personal or household needs of the owner of the vehicle and those close to him, with no pay but travel allowances. -/
  household : Bool
  /-- Highest authorised speed of the vehicle in kilometres an hour. -/
  topSpeed : Nat
  /-- The vehicle is nothing but a machine fixed on it. -/
  onlyMachine : Bool
  /-- A regulation exempts this kind of transport (small vehicles, short distances). -/
  exemptByRegulation : Bool
  deriving DecidableEq, Repr

/-- [L:1987:16 art. 42] «La realización de transporte público de viajeros y mercancías estará supeditada a la posesión de una autorización que habilite para ello» «Transporte de viajeros o mercancías realizado en vehículos cuya velocidad máxima autorizada no supere los 40 kilómetros por hora, salvo que
    reglamentariamente se fije un umbral menor.» «Transporte realizado en vehículos que lleven unido de forma permanente máquinas o instrumentos» «podrá exonerarse reglamentariamente de la obligación de contar con autorización»
    [L:1987:16 art. 101] «En ningún caso, salvo el supuesto de percepción de dietas o gastos de desplazamiento para su titular, el transporte particular puede dar lugar a remuneraciones dinerarias directas o indirectas.» «Los transportes privados particulares no están sujetos a autorización
    administrativa» -/
def Journey.needsPublicAuthorisation (j : Journey) : Bool := j.forOthers && !j.household && decide (40 < j.topSpeed) && !j.onlyMachine && !j.exemptByRegulation

/-- A shop that carries its own goods: private transport that complements the main activity, if all five conditions hold.
    [L:1987:16 art. 102] «éstas deberán pertenecer a la empresa o haber sido vendidas, compradas, dadas o tomadas en alquiler, producidas, extraídas, transformadas o reparadas por ella» «El origen o el destino del transporte deberá ser uno de los lugares en que la empresa desarrolle trabajos relacionados
    con su actividad principal.» «El transporte no podrá ser contratado ni facturado de forma independiente.» «Cuando no se cumplan las condiciones señaladas en el punto anterior, el transporte quedará sujeto al régimen jurídico del transporte público.» -/
structure OwnTransport where
  goodsOfTheFirm : Bool
  startsOrEndsAtTheFirm : Bool
  vehicleOwnedOrLeased : Bool
  ownDrivers : Bool
  invoicedSeparately : Bool
  deriving DecidableEq, Repr

def OwnTransport.isPrivate (t : OwnTransport) : Bool := t.goodsOfTheFirm && t.startsOrEndsAtTheFirm && t.vehicleOwnedOrLeased && t.ownDrivers && !t.invoicedSeparately

/-- A separate invoice for delivery turns the shop into a public carrier. -/
theorem separate_invoice_ends_private_transport (t : OwnTransport) (h : t.invoicedSeparately = true) : t.isPrivate = false := by simp [OwnTransport.isPrivate, h]

/-- What kind of person can hold a public authorisation; besides, the nationality of a member state or the permits for foreigners, a domicile in Spain, a vehicle and no debts to the treasury.
    [L:1987:16 art. 43] «Tener nacionalidad española o la de algún otro Estado miembro de la Unión Europea o, en caso contrario, contar con las autorizaciones exigidas por la legislación reguladora del régimen general de extranjería» «En ningún supuesto podrán otorgarse autorizaciones de forma conjunta a más de una persona ni a comunidades de bienes. Tampoco se otorgarán autorizaciones a personas jurídicas sin ánimo de lucro.» «la realización de transporte público debe formar parte de su
    objeto social de forma expresa» «Contar con un domicilio situado en España» «Cumplir las obligaciones de carácter fiscal, laboral y social» -/
inductive Applicant where
  | naturalPerson
  | company (transportInObjects : Bool)
  | nonProfit | severalTogether | communityOfGoods
  deriving DecidableEq, Repr

def Applicant.admitted : Applicant → Bool
  | .naturalPerson => true
  | .company o => o
  | _ => false

/-- Who may contract to carry goods and issue the invoice. [L:1987:16 art. 22] «Únicamente podrá contratar la realización de servicios de transporte terrestre de mercancías en concepto de porteador, y emitir facturas en nombre propio por su prestación, quien previamente sea titular de una licencia o
    autorización que habilite para realizar transportes de esta clase o, en otro caso, de una autorización de operador de transporte de mercancías.» -/
def mayContractAsCarrier (carrierLicence operatorLicence exemptTransport : Bool) : Bool := carrierLicence || operatorLicence || exemptTransport

/-- Whether a leased vehicle and the staff are those of the carrier. [L:1987:16 art. 54] «Quienes contraten una operación de transporte como porteadores deberán llevarla a cabo a través de su propia organización empresarial.» «cuando disponga de ellos en propiedad, arrendamiento financiero o arrendamiento
    ordinario» [L:1987:16 art. 133] «los titulares de autorizaciones de transporte únicamente podrán desarrollar su actividad mediante vehículos cedidos o arrendados por otros, cuando dichos vehículos se encuentren exclusivamente dedicados al arrendamiento sin conductor por su titular» -/
def vehicleUsable (ownedOrFinanceLeased rented lessorOnlyRentsWithoutDriver : Bool) : Bool := ownedOrFinanceLeased || (rented && lessorOnlyRentsWithoutDriver)

/-! ## Taxis and hired cars with driver -/

/-- Hire of a car with its driver. [L:1987:16 art. 99] «únicamente podrán arrendarse con conductor los vehículos de turismo» -/
structure HiredCar where
  /-- Contracted before the service begins. -/
  contractedBefore : Bool
  /-- The car waits or circulates to catch customers. -/
  seekingCustomers : Bool
  /-- The passengers are picked up in the community of the authorisation. -/
  startsInOwnCommunity : Bool
  /-- Pick-up at a port or airport of another community, contracted before, with destination in the own community. -/
  portOrAirportToHome : Bool
  /-- The competent body of the other community has opened its territory for a peak of demand. -/
  temporarilyAdmitted : Bool
  /-- The journey leaves the municipality or the joint area of urban transport. -/
  interurban : Bool
  /-- The authorisation existed on 30 September 2018 and its time of transition still runs, see `transitionEnds`. -/
  inTransition : Bool
  deriving DecidableEq, Repr

/-- Last day on which an authorisation that existed on 30 September 2018 still covered rides within a town and starts in other communities. `extraYears`: longer time granted as compensation.
    [RDL:2018:13 art. dt-unica] «se sujetarán, durante los cuatro años siguientes a esa fecha, al siguiente régimen» «sus titulares podrán continuar prestando a su amparo servicios de ámbito urbano» «seguirán habilitando para realizar servicios sin limitación por razón de su origen» «Sólo excepcionalmente la ampliación podrá ser superior a dos años» -/
def transitionEnds (extraYears : Nat) : Date := civilExpiry ⟨2018, 9, 30⟩ (.years (4 + extraYears))

theorem transition_example : transitionEnds 0 = ⟨2022, 9, 30⟩ ∧ transitionEnds 2 = ⟨2024, 9, 30⟩ := by decide

/-- Whether the state authorisation covers the service. For journeys inside one town see the rules of the community and the municipality.
    [L:1987:16 art. 91] «las de arrendamiento de vehículos con conductor, que habilitarán exclusivamente para realizar transporte interurbano de viajeros» «cuando su recorrido rebase el territorio de un único término municipal o zona de prestación conjunta de servicios de transporte público urbano» «Los servicios de
    arrendamiento de vehículos con conductor deberán iniciarse en el territorio de la comunidad autónoma en que se encuentre domiciliada la correspondiente autorización.» «Para los servicios de recogida de viajeros en puertos y aeropuertos que hayan sido previa y expresamente contratados» «siempre que el destino de tales
    servicios se encuentre en el territorio de la comunidad autónoma en que esté domiciliada la autorización»
    [RD:1990:1211 art. 182] «únicamente podrán circular si se justifica que están prestando un servicio previamente contratado» «no podrán, en ningún caso, circular por las vías públicas en busca de clientes»
    A community can ask for more within its territory, such as a time between contract and ride: [RDL:2018:13 art. da-1] «el establecimiento de un intervalo de tiempo mínimo entre la contratación o la designación del vehículo y la prestación del servicio» -/
def HiredCar.covered (h : HiredCar) : Bool :=
  h.contractedBefore && !h.seekingCustomers &&
    (h.inTransition || (h.interurban && (h.startsInOwnCommunity || h.portOrAirportToHome || h.temporarilyAdmitted)))

/-- After the transition the state licence covers no ride within one town. -/
theorem no_urban_rides (h : HiredCar) (u : h.interurban = false) (t : h.inTransition = false) : h.covered = false := by simp [HiredCar.covered, u, t]

/-- One hired car for thirty taxis: above that proportion new authorisations are refused. [L:1987:16 art. 48] «sea superior a una de aquéllas por cada treinta de éstas» -/
def newAuthorisationRefused (hiredCars taxis : Nat) : Bool := decide (taxis < 30 * hiredCars)

/-- Refusal for the air of the community, unless the car has no emissions; a community can set other criteria of its own.
    [L:1987:16 art. 99] «La autorización será denegada si, en el momento del otorgamiento, se supera el valor límite anual de NO2 o PM2,5 o el valor objetivo o valor objetivo a largo plazo del O3» «Estos requisitos no se aplicarán en los supuestos en los que el vehículo sea eléctrico cero emisiones de batería (BEV), de célula de combustible (FCEV) o de combustión de hidrógeno (HICEV)» -/
def refusedForAir (limitsExceeded zeroEmission : Bool) : Bool := limitsExceeded && !zeroEmission

/-- Months to put things right when no vehicle belongs to the authorisation; then it is lost for good. [L:1987:16 art. 99] «un plazo de dos meses para subsanarlo transcurrido el cual la autorización perderá definitivamente su validez» -/
def monthsToFindVehicle : Nat := 2

/-- Vehicles a firm of hired cars must have: one, from 30 June 2023 also on a long lease. The regulation (article 181) still prints a minimum of seven, but the Supreme Court annulled that paragraph on 4 June 2018: it is not law.
    [L:1987:16 art. 99] «las empresas dedicadas a la actividad de arrendamiento con conductor habrán de disponer en todo momento de un vehículo matriculado en España adscrito a la autorización en propiedad, arrendamiento financiero o arrendamiento a largo plazo» -/
def vehiclesNeeded : Nat := 1

/-- A single car is enough. -/
theorem one_car_enough : vehiclesNeeded = 1 := rfl

/-- No tariff for hired cars, and no signs that look like a taxi. [RD:1990:1211 art. 182] «los precios de la actividad de arrendamiento de vehículos con conductor no estarán sujetos a tarifa administrativa» «no podrán llevar signos externos de identificación que induzcan a confusión con la actividad de los taxis»
    A car for hire needs an authorisation for each vehicle. [RD:1990:1211 art. 180] «será precisa la obtención, para cada vehículo que se pretenda dedicar a la misma, de la correspondiente autorización administrativa»
    An interurban taxi needs first the licence of its town. [RD:1990:1211 art. 123] «estará condicionado a que el solicitante sea previamente titular de la licencia municipal que habilite para la prestación de la misma clase de servicios en el ámbito urbano» -/
def interurbanTaxi (municipalLicence interurbanAuthorisation : Bool) : Bool := municipalLicence && interurbanAuthorisation


/-! ## Loading by the driver -/

inductive Load where
  | removals | tanker | aggregatesOrOwnCrane | carTransporter | liveAnimalsAtControlPost
  /-- Few packages that one person can handle, collected or delivered. Groupage between a distribution centre and a shop: `driverMayHandleGroupage`. -/
  | parcels
  | full
  deriving DecidableEq, Repr

/-- Whether the driver may take part in loading or unloading. Further exceptions can be in regulations and in the rules on certain kinds of transport.
    [L:1987:16 art. da-13] «Los conductores de vehículos de transporte de mercancías de más de 7,5 toneladas de masa máxima autorizada no podrán participar en las operaciones de carga o descarga de las mercancías ni de sus soportes, envases, contenedores o jaulas, salvo en los siguientes supuestos» «Transporte de mudanzas y
    guardamuebles.» «Transporte en vehículos cisterna.» «Transporte de carga fraccionada entre el centro de distribución y el punto de venta, servicios de paquetería y cualesquiera otros similares» «Los supuestos que reglamentariamente se establezcan» «serán de aplicación a todas las operaciones de carga y descarga que se
    efectúen en territorio español» `mass` in kilograms. -/
def driverMayLoad (mass : Nat) (l : Load) : Bool := decide (mass ≤ 7500) || l ≠ .full

/-- Groupage between distribution centre and shop, vehicles over 7.5 tonnes: unloading at the shop within the day of work, or without touching the daily rest, if he can get back to the base or home; loading, and anything on the way back from the shop, needs a contract of a year besides. [L:1987:16 art. da-13] «siempre que dicha actividad no afecte a su periodo de descanso diario o, en su caso, siempre que se lleve a cabo dentro de su jornada laboral diaria y siempre que ello le permita regresar al centro operativo habitual de trabajo o a su lugar de
    residencia» «No obstante, podrá participar en la carga y descarga de los transportes de carga fraccionada entre un centro de distribución y el punto de venta, o entre el punto de venta y un centro de distribución siempre que, además de la condición anterior, dicha actividad se efectúe en el marco de un contrato de duración igual o superior a un año entre el
    cargador y el porteador.» -/
def driverMayHandleGroupage (loading fromShopToCentre withinDayOrRestUntouched canGetBack contractOfAYear : Bool) : Bool :=
  withinDayOrRestUntouched && canGetBack && ((!loading && !fromShopToCentre) || contractOfAYear)

/-- Agreement does not help: the ban has no exception for consent, and both sides are presumed responsible.
    [L:1987:16 art. 140] «La realización de las operaciones de carga o descarga por el propio conductor del vehículo contraviniendo las limitaciones que resulten de aplicación» «Se presume que la responsabilidad por dicha infracción corresponde tanto a la empresa bajo cuya dirección actúe el conductor del vehículo, como al cargador,
    expedidor, intermediario y destinatario que hubieran intervenido en el transporte.» -/
theorem full_lorry_not_by_driver (mass : Nat) (h : 7500 < mass) : driverMayLoad mass .full = false := by
  have : ¬ mass ≤ 7500 := by omega
  simp [driverMayLoad, this]

/-! ## Fines -/

/-- Infringements that turn up in contracts.
    [L:1987:16 art. 140] «La realización de transportes públicos careciendo del título habilitante» «La contratación como porteador o la facturación en nombre propio de servicios de transporte sin ser previamente titular de autorización» «El arrendamiento de un vehículo cuando vaya acompañado por la prestación de servicios de conducción»
    «La cesión, expresa o tácita, de títulos habilitantes» «La contratación de servicios de transporte por parte de transportistas, agencias de transporte, transitarios, almacenistas-distribuidores, operadores logísticos o cualquier otro profesional del transporte con transportistas u operadores de transporte no autorizados.»
    «En los contratos referidos a un único envío, el pago al transportista efectivo de un precio inferior al total de costes efectivos individuales incurridos o asumidos por él» «siempre que exista una asimetría entre las partes en el contrato de transporte»
    [L:1987:16 art. 141] «La no formalización de la carta de porte o del contrato de transporte continuado por escrito, en los supuestos en los que fuera obligatorio» «La no inclusión del precio en la carta de porte u otros documentos contractuales en los supuestos en los que fuera obligatorio» -/
inductive Infringement where
  | withoutAuthorisation | carrierWithoutLicence | vehicleWithDriverRented | licenceLent | driverLoads
  | professionalHiresUnlicensed | belowCost
  | hiredCarOutsideRules
  | noConsignmentNote
  | priceNotInConsignmentNote
  deriving DecidableEq, Repr

/-- Lowest and highest fine for a first offender, in cents.
    [L:1987:16 art. 143] «Se sancionarán con multa de 601 a 800 euros» «Se sancionarán con multa de 801 a 1.000 euros» «Se sancionarán con multa de 1.001 a 2.000 euros» «Se sancionarán con multa de 2.001 a 4.000 euros» «Se sancionarán con multa de 4.001 a 6.000 euros» -/
def Infringement.range : Infringement → NatCents × NatCents
  | .withoutAuthorisation | .carrierWithoutLicence | .vehicleWithDriverRented | .licenceLent | .driverLoads => (euros 4001, euros 6000)
  | .professionalHiresUnlicensed | .belowCost => (euros 2001, euros 4000)
  | .hiredCarOutsideRules => (euros 1001, euros 2000)
  | .noConsignmentNote => (euros 801, euros 1000)
  | .priceNotInConsignmentNote => (euros 601, euros 800)

/-- The highest fine after another very serious sanction within twelve months. [L:1987:16 art. 143] «Se sancionarán con multa de 6.001 a 18.000 euros las infracciones reseñadas en el apartado i)» «con multa de 2.001 a 6.000 euros las infracciones del apartado g) reseñadas en el artículo 140.39» -/
def Infringement.highestForRepeater (i : Infringement) : NatCents :=
  match i with
  | .withoutAuthorisation | .carrierWithoutLicence | .vehicleWithDriverRented | .licenceLent | .driverLoads => euros 18000
  | .hiredCarOutsideRules => euros 6000
  | _ => i.range.2

theorem repeater_never_cheaper (i : Infringement) : i.range.2 ≤ i.highestForRepeater := by cases i <;> decide

/-- Lowest fine for paying carriage by road too late, by the price of the transport in cents; the quotations are at `latePaymentFine`. -/
def lateFineFloor (price : Nat) : Option Nat :=
  if price < 100000 then some 40100
  else if price ≤ 150000 then some 60100
  else if price < 150100 then none
  else if price ≤ 300000 then some 80100
  else if price < 300100 then none
  else if price ≤ 400000 then some 100100
  else if price < 400100 then none
  else if price ≤ 600000 then some 200100
  else some 400100

/-- Range of the fine for paying carriage by road later than the legal maximum, by the price of the transport in cents; `none` where no band of the act fits. Only if the debtor is no consumer.
    [L:1987:16 art. 140] «El incumplimiento del límite máximo legal de pago no dispositivo previsto en el artículo 4 de la Ley 3/2004» «cuando el obligado al pago no sea un consumidor y el precio del transporte sea superior a 3.000 euros»
    [L:1987:16 art. 141] «cuando el obligado al pago no sea un consumidor y el precio del transporte sea igual o inferior a 3.000 euros»
    [L:1987:16 art. 143] «cuando el precio del transporte sea inferior a 1.000 euros» «cuando el precio del transporte esté comprendido entre 1.000 y 1.500 euros» «cuando el precio del transporte esté comprendido entre 1.501 a 3.000 euros» «cuando el precio del transporte esté comprendido entre 3.001 a 4.000 euros» «cuando el
    precio del transporte esté comprendido entre 4.001 a 6.000 euros» «cuando el precio del transporte sea superior a 6.000 euros» -/
def latePaymentFine (price : Nat) : Option (Nat × Nat) :=
  match lateFineFloor price with
  | none => none
  | some 40100 => some (40100, 60000)
  | some 60100 => some (60100, 80000)
  | some 80100 => some (80100, 100000)
  | some 100100 => some (100100, 200000)
  | some 200100 => some (200100, 400000)
  | some _ => some (400100, 600000)

/-- FINDING: the bands for late payment leave gaps between whole euros: a carriage that costs 3000.50 euros is a very serious infringement (more than 3000), but its fine starts at 3001; the same holds between 1500 and 1501 and between 4000 and 4001. -/
theorem gaps_between_bands : latePaymentFine 150050 = none ∧ latePaymentFine 300050 = none ∧ latePaymentFine 400050 = none ∧ latePaymentFine 300000 = some (80100, 100000) := by decide

/-- Outside the gaps a dearer transport is never punished more mildly. -/
theorem late_fine_monotone (p q x y : Nat) (h : p ≤ q) (hx : lateFineFloor p = some x) (hy : lateFineFloor q = some y) : x ≤ y := by
  unfold lateFineFloor at *
  (repeat' split at hx) <;> (repeat' split at hy) <;> simp only [Option.some.injEq, reduceCtorEq] at hx hy <;> omega

/-- Highest fine of all: late payment by a repeater when solvency suffers or the payment is more than 120 days late. `price` in cents.
    Reading adopted: only above 6000 euros, because the sentence raises the fine of repeaters, and for late payment it has one only in paragraph i. [L:1987:16 art. 143] «las infracciones reseñadas en el apartado i)» «pudiendo ascender a 30.000 euros el importe de la multa» «o se haya superado en más de 120 días el plazo máximo legal de pago» -/
def worstLatePayment (price : Nat) (repeater solvencyHarmed : Bool) (daysLate : Nat) : Bool := decide (600000 < price) && repeater && (solvencyHarmed || decide (120 < daysLate))

/-- Thirty per cent less for payment before thirty days have passed. [L:1987:16 art. 146] «antes de que transcurran los 30 días siguientes a la notificación del expediente sancionador, la cuantía pecuniaria de la sanción inicialmente propuesta se reducirá en un 30 por ciento» -/
def reducedFine (fine : Nat) : Nat := fine * 70 / 100

/-- Months within which the decision must be notified, and within which the infringement can be prosecuted. [L:1987:16 art. 146] «será de un año, contado desde la fecha del acuerdo de incoación del procedimiento» [L:1987:16 art. 145] «en el plazo de un año» -/
def decisionMonths : Nat := 12
def infringementLimitationMonths : Nat := 12

inductive Responsible where
  | holderOfAuthorisation
  /-- Owner or hirer of the vehicle, or who runs the activity. -/
  | ownerHirerOrOrganiser
  deriving DecidableEq, Repr

/-- Who answers for infringements in carriage; what an employee did counts as done by the firm, which can turn to him. Shippers and consignees answer for the rules addressed to them.
    [L:1987:16 art. 138] «a la persona física o jurídica titular de la concesión o de la autorización» «a la persona física o jurídica propietaria o arrendataria del vehículo o titular de la actividad» «independientemente de que las acciones u omisiones de las que dicha responsabilidad derive hayan sido materialmente realizadas por ellas o por el personal de su empresa»
    Driving times. [L:1987:16 art. 140] «El exceso igual o superior al 50 por ciento en los tiempos máximos de conducción diaria, así como la disminución de los descansos diarios por debajo de cuatro horas y media.»
    (In article 142 the Constitutional Court annulled words of an older wording, since replaced.) -/
def responsible (withAuthorisation : Bool) : Responsible := if withAuthorisation then .holderOfAuthorisation else .ownerHirerOrOrganiser

/-- Transport without the licence is only a minor infringement for the one who met all requirements and asks for it in time.
    [L:1987:16 art. 142] «siempre que se acredite que en el momento de realizarlos o contratarlos, se cumplían todos los requisitos exigidos para su obtención y que ésta se ha solicitado dentro de los 15 días siguientes a la notificación del inicio del expediente sancionador» -/
def missingLicenceIsMinor (requirementsMet askedWithin15Days : Bool) : Bool := requirementsMet && askedWithin15Days

/-- Whether the authorisation of a hired car can be revoked: three sanctions in two years for breaches of the rules on hired cars under the same authorisation.
    [L:1987:16 art. 143] «La imposición de tres sanciones en el periodo de dos años, mediante resolución firme en vía administrativa, por la comisión de las infracciones tipificadas en el artículo 140.39» «podrá dar lugar a la revocación de ésta» -/
def mayRevokeHiredCar (finalSanctionsInTwoYears : Nat) : Bool := decide (3 ≤ finalSanctionsInTwoYears)

/-! ## Arbitration -/

/-- Whether the parties are taken to have agreed to the transport arbitration boards. `amount` in cents. The Constitutional Court annulled parts of an older wording (judgment 174/1995); this one is of 2013: either side alone may object beforehand.
    [L:1987:16 art. 38] «siempre que la cuantía de la controversia no exceda de 15.000 euros y ninguna de las partes intervinientes en el contrato hubiera manifestado expresamente a la otra su voluntad en contra antes del momento en que se inicie o debiera haberse iniciado la realización del transporte» -/
def arbitrationPresumed (amount : Nat) (objectedBeforeTransport : Bool) : Bool := decide (amount ≤ 1500000) && !objectedBeforeTransport

theorem objection_after_departure_is_late : arbitrationPresumed 1500000 false = true ∧ arbitrationPresumed 1500001 false = false := by decide

end SpanishLaw.Public.Transport
