import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Accidents of motor vehicles

Who answers for damage in traffic, what counts as a motor vehicle, the duty to insure, the limits of the cover, what the insurer can hold against the victim, the claim
and its times, and when the public compensation fund (*Consorcio*) pays.

COVERS RDLEG:2004:8 1-12
COVERS RDLEG:2004:8 1-bis, 14
COVERS L:2025:5 da-1, dt-unica
LEFT OUT RDLEG:2004:8 1: that the sums for personal injury follow title IV and the annex; the tables are not modelled, a computed sum is an input
LEFT OUT RDLEG:2004:8 1-bis: races and closed areas of ports and airports, which need a security of their own
LEFT OUT RDLEG:2004:8 2: data sent to the fund, customs control, records of accidents; plates that do not belong to the vehicle; vehicles as goods, which need a security of their own
LEFT OUT RDLEG:2004:8 3: competence and procedure for the fine
LEFT OUT RDLEG:2004:8 4: adjustment of the sums to those of the Union
LEFT OUT RDLEG:2004:8 7: police reports, medical examination by the forensic institute, security in criminal cases, road trains
LEFT OUT RDLEG:2004:8 8: agreements among insurers
LEFT OUT RDLEG:2004:8 9: review by the court of an offer for injuries that last, and a second deposit after a criminal case
LEFT OUT RDLEG:2004:8 11: insolvent insurers, payments between the funds of the member states, imported vehicles, races and ports
LEFT OUT RDLEG:2004:8 12, 14: procedure; other means of settling the dispute are open and not compulsory here
LEFT OUT L:2025:5 df-9: days of effect of other parts of that act
LEFT OUT L:2025:5 da-1: registration, machines, users who altered the vehicle, later rules by regulation

The act counts speed in kilometres per hour and mass in kilograms; the figures are whole numbers here as in the text.
-/

namespace SpanishLaw.Civil.MotorLiability

open SpanishLaw.Core

/-! ## Vehicles -/

structure Vehicle where
  /-- Driven only by mechanical force, on the ground, not on rails. -/
  poweredOnGround : Bool
  onRails : Bool
  trailer : Bool
  /-- Made only for persons with reduced mobility and not a motor vehicle adapted for them. -/
  mobilityAid : Bool
  /-- Greatest speed by design, km/h. -/
  speed : Nat
  /-- Greatest net mass, kg. -/
  mass : Nat
  /-- One seat place, electric, on wheels, and with a saddle only if it balances itself. -/
  electricSinglePerson : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2004:8 art. 1-bis] «a) Todo vehículo automóvil accionado exclusivamente mediante una fuerza mecánica que circula por el suelo y que no
    utiliza una vía férrea, con: i. una velocidad máxima de fabricación superior a 25 km/h, o ii. un peso neto máximo superior a 25 kg y una
    velocidad máxima de fabricación superior a 14 km/h. b) Todo remolque y semirremolque destinado a ser utilizado con uno de los vehículos a que
    se refiere la letra a), tanto enganchado como no enganchado.» «2. No son vehículos a motor: a) Los ferrocarriles, tranvías y otros vehículos
    que circulen por vías que les sean propias. b) Las sillas de ruedas y otros vehículos motorizados específicos de apoyo a la movilidad de
    personas con movilidad reducida, que son destinados exclusivamente a tales personas.» -/
def Vehicle.isMotor (v : Vehicle) : Bool :=
  !v.onRails && !v.mobilityAid && (v.trailer || (v.poweredOnGround && (decide (25 < v.speed) || (decide (25 < v.mass) && decide (14 < v.speed)))))

/-- Light personal vehicles, such as scooters, with an insurance of their own. Assisted bicycles are out. The act names further exclusions, such as
    vehicles of the armed forces, which are not modelled.
    [L:2025:5 art. da-1] «los vehículos que circulan por suelo mediante una o más ruedas, dotados de una única plaza y propulsados exclusivamente
    por motores eléctricos que pueden proporcionar al vehículo una velocidad máxima de fabricación entre 6 y 25 km/h, si su peso es inferior a 25
    kg, o una velocidad máxima de fabricación entre 6 y 14 km por hora, si su peso es superior a 25 kg.» -/
def Vehicle.isLightPersonal (v : Vehicle) : Bool :=
  v.electricSinglePerson && v.poweredOnGround && !v.trailer && !v.onRails && !v.mobilityAid && decide (6 ≤ v.speed) &&
    ((decide (v.mass < 25) && decide (v.speed ≤ 25)) || (decide (25 < v.mass) && decide (v.speed ≤ 14)))

/-- FINDING: a scooter of exactly 25 kilograms falls between the two insurances. It is no motor vehicle, for which its mass must be above 25 kg,
    and no light personal vehicle, for which it must be below or above. [L:2025:5 art. da-1] «si su peso es inferior a 25 kg» -/
theorem exactly_25_kg (v : Vehicle) (m : v.mass = 25) (s : v.speed ≤ 25) (t : v.trailer = false) : v.isMotor = false ∧ v.isLightPersonal = false := by
  have a : ¬ 25 < v.speed := by omega
  simp [Vehicle.isMotor, Vehicle.isLightPersonal, m, t, a]

/-- Nothing is both: the two definitions do not overlap. -/
theorem no_overlap (v : Vehicle) : (v.isMotor && v.isLightPersonal) = false := by
  cases v with
  | mk p r t m s k e =>
      simp only [Vehicle.isMotor, Vehicle.isLightPersonal]
      cases p <;> cases r <;> cases t <;> cases m <;> cases e <;> simp <;> omega

/-- Whether an event is one of traffic.
    [RDLEG:2004:8 art. 1-bis] «se entiende por hecho de la circulación toda utilización de un vehículo a motor que sea conforme con la función
    del vehículo como medio de transporte en el momento del accidente, con independencia de las características de este, del terreno en el que se
    utilice el vehículo y de si está parado o en movimiento.» «b) La utilización de un vehículo a motor como medio para causar deliberadamente
    daños a las personas o en los bienes, sin perjuicio de la obligación del Consorcio de Compensación de Seguros de indemnización en los
    términos establecidos en el artículo 11.1.g).» -/
def isTraffic (usedAsTransport deliberateWeapon authorisedRaceOrClosedArea : Bool) (_moving _onPublicRoad : Bool) : Bool :=
  usedAsTransport && !deliberateWeapon && !authorisedRaceOrClosedArea

/-! ## Liability of the driver -/

inductive Harm where
  | death
  /-- Lasting or temporary injury. -/
  | injury
  deriving DecidableEq, Repr

structure Victim where
  age : Nat
  /-- No capacity for fault in civil law, by a condition or by age; the act does not say from what age a child has it. -/
  noCapacityForFault : Bool
  drivesMotorVehicle : Bool
  /-- The victim, a parent, a guardian or another who answers for him contributed with intent. -/
  intent : Bool
  deriving DecidableEq, Repr

/-- What the victim's side did. -/
inductive Contribution where
  | none
  /-- Share of the victim's fault in per cent, by assessment; missing belt or helmet that made the damage worse, and failure to mitigate it,
      count here. -/
  | partial_ (percent : Nat)
  | exclusiveFault
  /-- An outside force; a defect of the vehicle is none. -/
  | outsideForceMajeure
  deriving DecidableEq, Repr

/-- A victim whose own fault does not count.
    [RDLEG:2004:8 art. 1] «En los supuestos de secuelas y lesiones temporales, la culpa exclusiva o concurrente de víctimas no conductoras de
    vehículos a motor que sean menores de catorce años o que sufran un menoscabo físico, intelectual, sensorial u orgánico que les prive de
    capacidad de culpa civil, no suprime ni reduce la indemnización y se excluye la acción de repetición contra los padres, tutores y demás
    personas físicas que, en su caso, deban responder por ellas legalmente. Tales reglas no procederán si el menor o alguna de las personas
    mencionadas han contribuido dolosamente a la producción del daño.» -/
def Victim.sheltered (v : Victim) (h : Harm) : Bool :=
  h == .injury && !v.drivesMotorVehicle && (decide (v.age < 14) || v.noCapacityForFault) && !v.intent

/-- Per cent of the damage to persons that the driver bears.
    [RDLEG:2004:8 art. 1] «El conductor de vehículos a motor es responsable, en virtud del riesgo creado por los hechos de la circulación de
    tales vehículos, de los daños causados a las personas o en los bienes como consecuencia de esos hechos. En el caso de daños a las personas,
    de esta responsabilidad solo quedará exonerado cuando pruebe que los daños fueron debidos a la culpa exclusiva del perjudicado o a fuerza
    mayor extraña a la conducción o al funcionamiento del vehículo; no se considerarán casos de fuerza mayor los defectos del vehículo ni la
    rotura o fallo de alguna de sus piezas o mecanismos.» «cuando la víctima capaz de culpa civil sólo contribuya a la producción del daño se
    reducirán todas las indemnizaciones, incluidas las relativas a los gastos en que se haya incurrido en los supuestos de muerte, secuelas y
    lesiones temporales, en atención a la culpa concurrente hasta un máximo del setenta y cinco por ciento.» -/
def personalShare (v : Victim) (h : Harm) : Contribution → Nat
  | .none => 100
  | .outsideForceMajeure => 0
  | .exclusiveFault => if v.sheltered h then 100 else 0
  | .partial_ p => if v.sheltered h || v.noCapacityForFault then 100 else 100 - min p 75

/-- Whoever only contributed keeps at least a quarter. -/
theorem at_least_a_quarter (v : Victim) (h : Harm) (p : Nat) : 25 ≤ personalShare v h (.partial_ p) := by
  simp only [personalShare]; split <;> omega

/-- FINDING: a child of thirteen whose fault is the only cause of the accident and who is hurt gets everything; if it dies, the family gets nothing. The rule that shelters
    children names lasting and temporary injury and not death. [RDLEG:2004:8 art. 1] «En los supuestos de secuelas y lesiones temporales» -/
theorem death_of_a_child_is_not_sheltered :
    personalShare ⟨13, false, false, false⟩ .injury .exclusiveFault = 100 ∧ personalShare ⟨13, false, false, false⟩ .death .exclusiveFault = 0 := by decide

/-- Damage to things: only by fault, as in the Civil Code.
    [RDLEG:2004:8 art. 1] «En el caso de daños en los bienes, el conductor responderá frente a terceros cuando resulte civilmente responsable
    según lo establecido en los artículos 1.902 y siguientes del Código Civil, artículos 109 y siguientes del Código Penal, y según lo dispuesto
    en esta ley.» -/
def propertyLiability (fault : Finding) : Option Bool := fault.decide true false

/-- The owner who did not drive. `tie`: one of the relations of art. 1903 of the Civil Code or 120.5 of the Penal Code.
    [RDLEG:2004:8 art. 1] «Esta responsabilidad cesará cuando el mencionado propietario pruebe que empleó toda la diligencia de un buen padre de
    familia para prevenir el daño. El propietario no conductor de un vehículo sin el seguro de suscripción obligatoria responderá civilmente con
    el conductor del mismo de los daños a las personas y en los bienes ocasionados por éste, salvo que pruebe que el vehículo le hubiera sido
    sustraído.» -/
def ownerLiable (tie provedDiligence insured provedTaken : Bool) : Bool := (tie && !provedDiligence) || (!insured && !provedTaken)

/-- The owner of an uninsured car cannot free himself by his care. -/
theorem uninsured_owner_pays (tie d : Bool) : ownerLiable tie d false false = true := by simp [ownerLiable]

/-! ## Duty to insure and limits -/

/-- Whether the owner must insure under the act on motor vehicles. `pedalAssistAbove25`: pedal cycle with a motor that helps above 25 km/h, or
    another cycle that the same paragraph names by reference to Regulation (EU) 168/2013.
    [RDLEG:2004:8 art. 2] «Todo propietario de vehículos a motor que tenga su estacionamiento habitual en España estará obligado a suscribir y
    mantener en vigor un contrato de seguro por cada vehículo de que sea titular» «a) Ciclos de motor diseñados para funcionar a pedal que
    cuentan con propulsión auxiliar de velocidad máxima superior a 25 km/hora.» «No obstante, el propietario quedará relevado de tal obligación
    cuando el seguro sea concertado por cualquier persona que tenga interés en el aseguramiento, quien deberá expresar el concepto en que
    contrata.» «8. Se exceptúan de la obligación de aseguramiento: a) Los vehículos que requieran autorización administrativa para circular pero
    que no se usen como medio de transporte, y que hayan sido dados de baja de forma temporal o definitiva del registro de vehículos de la
    Dirección General de Tráfico. b) Los remolques y semirremolques que no excedan de 750 kilogramos de masa máxima autorizada. c) Los vehículos
    a motor durante su fabricación y transporte como mercancía.» -/
def ownerMustInsure (v : Vehicle) (basedInSpain pedalAssistAbove25 insuredByAnother deregisteredAndUnused asGoods : Bool) (authorisedMass : Nat) : Bool :=
  basedInSpain && (v.isMotor || pedalAssistAbove25) && !insuredByAnother && !deregisteredAndUnused && !asGoods && !(v.trailer && decide (authorisedMass ≤ 750))

/-- First day of the duty for light personal vehicles. [L:2025:5 art. df-9] «Lo establecido en la disposición adicional primera entrará en vigor
    el 2 de enero de 2026, salvo que la norma reglamentaria del Consejo de Ministros que la desarrolle entre en vigor antes, en cuyo caso se
    tomará esta última fecha.» -/
def lightVehiclesFrom : Date := ⟨2026, 1, 2⟩

/-- Last day for vehicles that became motor vehicles with the act of 2025. Reading adopted: the day after the publication (25 July 2025) is the
    first of the six months. [L:2025:5 art. dt-unica] «dispondrán del plazo de seis meses, contados
    a partir del día siguiente al de su publicación en el “Boletín Oficial del Estado”, para suscribir el seguro obligatorio» Until then they
    count as uninsured for the fund. -/
def newMotorVehiclesUntil : Date := civilExpiry ⟨2025, 7, 25⟩ (.months 6)

/-- Fine for the lack of insurance, lowest and highest. [RDLEG:2004:8 art. 3] «c) Una sanción pecuniaria de 601 a 3.005 euros de multa» For light
    personal vehicles: [L:2025:5 art. da-1] «serán un tercio de las establecidas en el artículo 3.1.c).» -/
def fineRange (light : Bool) : NatCents × NatCents := if light then (euros 601 / 3, euros 3005 / 3) else (euros 601, euros 3005)

/-- How long the vehicle is taken off the road, in months. [RDLEG:2004:8 art. 3] «por el tiempo de un mes, que en caso de reincidencia será de
    tres meses y en el supuesto de quebrantamiento del depósito o precinto será de un año» -/
def immobilisedMonths (repeated brokeSeal : Bool) : Nat := if brokeSeal then 12 else if repeated then 3 else 1

/-- Cover for one accident, persons and things.
    [RDLEG:2004:8 art. 4] «a) en los daños a las personas, 70 millones de euros por siniestro, cualquiera que sea el número de víctimas. b) en
    los daños en los bienes, 15 millones de euros por siniestro.»
    [L:2025:5 art. da-1] «i. en los daños a las personas, 6.450.000 euros por siniestro, cualquiera que sea el número de víctimas; ii. en los
    daños a los bienes, 1.300.000 euros por siniestro.» -/
def coverPersons (light : Bool) : NatCents := if light then euros 6450000 else euros 70000000
def coverThings (light : Bool) : NatCents := if light then euros 1300000 else euros 15000000

/-- Cover for an accident abroad in the area of the green card. `there`: limit of the state where it happened. Light vehicles are covered in
    Spain only.
    [RDLEG:2004:8 art. 4] «se aplicarán los límites de cobertura fijados por el Estado miembro en el que tenga lugar el siniestro. No obstante,
    si el siniestro se produce en un Estado miembro del Espacio Económico Europeo, se aplicarán los límites de cobertura previstos en el apartado
    2, siempre que estos sean superiores a los establecidos en el Estado donde se haya producido el siniestro.» -/
def coverAbroad (inEconomicArea : Bool) (there spanish : NatCents) : NatCents := if inEconomicArea then max there spanish else there

/-- What the compulsory insurance pays, and what stays with a voluntary policy or the person liable. [RDLEG:2004:8 art. 4] «se satisfará, con
    cargo a éste, dicho importe máximo, y el resto hasta el montante total de la indemnización quedará a cargo del seguro voluntario o del
    responsable del siniestro, según proceda.» -/
def split (due cover : NatCents) : NatCents × NatCents := (min due cover, due - cover)

theorem split_is_complete (d c : Nat) : (split d c).1 + (split d c).2 = d := by
  show min d c + (d - c) = d
  omega

/-! ## What the insurer can hold against the victim -/

inductive Loss where
  /-- Injury or death of the driver of the vehicle that caused the accident. -/
  | driverInjury
  | otherInjury
  /-- Damage to the insured vehicle or to what it carried. -/
  | vehicleOrCargo
  /-- Things of policyholder, insured, owner or driver, or of a spouse or relative to the third degree of one of them. -/
  | thingsOfTheirCircle
  | otherThings
  deriving DecidableEq, Repr

inductive Defence where
  | noLicence | unsafeVehicle | unlawfulUseWithoutRobbery | driverWasDrunkAndPassengerKnew | deductible | noFriendlyReport
  | robbedVehicle
  | contractClause
  deriving DecidableEq, Repr

/-- Losses outside the compulsory insurance.
    [RDLEG:2004:8 art. 5] «La cobertura del seguro de suscripción obligatoria no alcanzará a los daños y perjuicios ocasionados por las lesiones
    o fallecimiento del conductor del vehículo causante del accidente. 2. La cobertura del seguro de suscripción obligatoria tampoco alcanzará a
    los daños en los bienes sufridos por el vehículo asegurado, por las cosas en él transportadas ni por los bienes de los que resulten titulares
    el tomador, el asegurado, el propietario o el conductor, así como los del cónyuge o los parientes hasta el tercer grado de consanguinidad o
    afinidad de los anteriores.» -/
def Loss.covered : Loss → Bool
  | .otherInjury | .otherThings => true
  | _ => false

/-- Whether a defence helps the insurer against the victim.
    [RDLEG:2004:8 art. 5] «Quedan también excluidos de la cobertura de los daños personales y materiales por el seguro de suscripción obligatoria
    quienes sufrieran daños con motivo de la circulación del vehículo causante, si hubiera sido robado.»
    [RDLEG:2004:8 art. 6] «El asegurador no podrá oponer frente al perjudicado ninguna otra exclusión de la cobertura, pactada o no, distinta de
    las recogidas en el artículo anterior, siendo nula de pleno derecho la norma o cláusula contractual que la contenga.» «El asegurador no podrá
    oponer frente al perjudicado la existencia de franquicias.» -/
def Defence.works : Defence → Bool
  | .robbedVehicle => true
  | _ => false

/-- The victim of a robbed car has no claim on the insurer, that of a drunken or unlicensed driver has. -/
theorem robbery_is_the_only_defence (d : Defence) : d.works = true ↔ d = .robbedVehicle := by cases d <;> decide

/-! ## Claim -/

/-- Last day for the reasoned offer or the reasoned answer. [RDLEG:2004:8 art. 7] «En el plazo de tres meses desde la recepción de la reclamación
    del perjudicado, tanto si se trata de daños personales como en los bienes, el asegurador deberá presentar una oferta motivada de
    indemnización si entendiera acreditada la responsabilidad y cuantificado el daño» -/
def answerBy (claimReceived : Date) : Date := civilExpiry claimReceived (.months 3)

/-- Last day to pay an accepted offer without interest, and of the new offer after a further expert report. The text says days and no more; they
    are counted as in the Civil Code.
    [RDLEG:2004:8 art. 7] «no sea satisfecha en el plazo de cinco días» «Esta solicitud de intervención pericial complementaria obligará al
    asegurador a efectuar una nueva oferta motivada en el plazo de un mes desde la entrega del informe pericial complementario» -/
def payBy (accepted : Date) : Date := civilExpiry accepted (.days 5)
def newOfferBy (report : Date) : Date := civilExpiry report (.months 1)

/-- What the insurer did after the claim. -/
structure Offer where
  sentOn : Date
  amount : NatCents
  /-- It meets paragraph 3: separate sums for persons and things, the tables, documents, no waiver asked. -/
  complete : Bool
  /-- The sum was paid or deposited, after acceptance within five days. -/
  paidOrDeposited : Bool
  deriving DecidableEq, Repr

/-- Part of the debt on which default interest runs; its rate is in `Civil/Insurance.lean`. `excused`: the delay has a justified reason that is
    not the insurer's.
    [RDLEG:2004:8 art. 9] «a) No se impondrán intereses por mora cuando el asegurador acredite haber presentado al perjudicado la oferta motivada
    de indemnización a que se refieren los artículos 7.2 y 22.1 de esta Ley, siempre que la oferta se haga dentro del plazo previsto en los
    citados artículos y se ajusten en cuanto a su contenido a lo previsto en el artículo 7.3 de esta Ley. La falta de devengo de intereses de
    demora se limitará a la cantidad ofertada y satisfecha o consignada.»
    [RDLEG:2004:8 art. 7] «Trascurrido el plazo de tres meses sin que se haya presentado una oferta motivada de indemnización por una causa no
    justificada o que le fuera imputable al asegurador, se devengarán intereses de demora» -/
def interestBase (due : NatCents) (claimReceived : Date) (excused : Bool) (offer : Option Offer) : NatCents :=
  if excused then 0 else match offer with
  | none => due
  | some o => if o.complete && o.paidOrDeposited && decide (o.sentOn ≤ answerBy claimReceived) then due - o.amount else due

/-- An offer that is too low saves interest only on what was offered: of 50,000 euros due, 30,000 offered in time leave 20,000 with interest; one
    day too late leaves all. -/
theorem low_offer_example :
    interestBase (euros 50000) ⟨2026, 1, 15⟩ false (some ⟨⟨2026, 4, 15⟩, euros 30000, true, true⟩) = euros 20000 ∧
    interestBase (euros 50000) ⟨2026, 1, 15⟩ false (some ⟨⟨2026, 4, 16⟩, euros 30000, true, true⟩) = euros 50000 := by decide

/-- Whether the lawsuit is admitted: the victim needs the offer or answer, or the claim that was not answered in time.
    [RDLEG:2004:8 art. 7] «No se admitirán a trámite, de conformidad con el artículo 403 de la Ley 1/2000, de 7 de enero, de Enjuiciamiento
    Civil, las demandas en las que no se acompañen los documentos que acrediten la oferta o respuesta motivada, si se hubiese emitido por el
    asegurador o, en caso de no haberse emitido, la reclamación previa al asegurador, que no requerirá cuantificación.» -/
def lawsuitAdmitted (hasOfferOrAnswer hasClaimLetter : Bool) (claimReceived today : Date) : Bool :=
  hasOfferOrAnswer || (hasClaimLetter && decide (answerBy claimReceived < today))

/-- Last day of the direct action against the insurer. `start`: day from which the year runs at first, which the article does not name; the
    general rule fills the gap: [CC art. 1969] «El tiempo para la prescripción de toda clase de acciones, cuando no haya disposición especial que
    otra cosa determine, se contará desde el día en que pudieron ejercitarse.» `none`: no time runs. Not modelled: the longer interruption while
    a further expert report is made (art. 7.5).
    [RDLEG:2004:8 art. 7] «El perjudicado o sus herederos tendrán acción directa para exigir al asegurador la satisfacción de los referidos
    daños, que prescribirá por el transcurso de un año.» «Esta reclamación, comunicación o notificación interrumpirá el cómputo del plazo de
    prescripción desde el momento en que se presente al asegurador obligado a satisfacer el importe de los daños sufridos al perjudicado. En el
    momento en el que se notifique fehacientemente la oferta o la respuesta motivada se iniciará un nuevo plazo de prescripción de un año.» -/
def directActionUntil (start : Date) (claim answer : Option Date) : Option Date :=
  let first := civilExpiry start (.years 1)
  match claim with
  | none => some first
  | some c => if first < c then some first else match answer with
    | none => none
    | some a => some (civilExpiry a (.years 1))

/-- FINDING: an insurer that never answers stays bound without limit, as the paragraph names no other day on which the year begins again. The claim interrupts the year, and the new year begins only with the notice
    of the offer or of the answer. [RDLEG:2004:8 art. 7] «se iniciará un nuevo plazo de prescripción de un año» -/
theorem silence_stops_the_clock (s c : Date) (h : ¬ civilExpiry s (.years 1) < c) : directActionUntil s (some c) none = none := by
  simp [directActionUntil, h]

/-- A claim in the last days of the year saves the action; the reasoned answer then gives a whole new year. -/
theorem direct_action_example :
    directActionUntil ⟨2025, 5, 1⟩ none none = some ⟨2026, 5, 1⟩ ∧
    directActionUntil ⟨2025, 5, 1⟩ (some ⟨2026, 4, 30⟩) (some ⟨2026, 7, 10⟩) = some ⟨2027, 7, 10⟩ ∧
    directActionUntil ⟨2025, 5, 1⟩ (some ⟨2026, 5, 2⟩) (some ⟨2026, 7, 10⟩) = some ⟨2026, 5, 1⟩ := by decide

/-! ## Recourse -/

inductive RecourseGround where
  | intent | alcoholOrDrugs
  /-- Driving without a licence, if the contract provides for the recourse. -/
  | noLicence (contractProvides : Bool)
  | thirdPersonLiable
  | otherByLaw
  | ordinaryNegligence
  deriving DecidableEq, Repr

/-- [RDLEG:2004:8 art. 10] «a) Contra el conductor, el propietario del vehículo causante y el asegurado, si el daño causado fuera debido a la
    conducta dolosa de cualquiera de ellos o a la conducción bajo la influencia de bebidas alcohólicas o de drogas tóxicas, estupefacientes o
    sustancias psicotrópicas. b) Contra el tercero responsable de los daños. c) Contra el tomador del seguro o asegurado, por las causas
    previstas en la Ley 50/1980, de 8 de octubre, de Contrato de Seguro, y, conforme a lo previsto en el contrato, en el caso de conducción del
    vehículo por quien carezca del permiso de conducir.» -/
def RecourseGround.allowed : RecourseGround → Bool
  | .noLicence c => c
  | .ordinaryNegligence => false
  | _ => true

/-- [RDLEG:2004:8 art. 10] «La acción de repetición del asegurador prescribe por el transcurso del plazo de un año, contado a partir de la fecha
    en que hizo el pago al perjudicado.» -/
def recourseUntil (paid : Date) : Date := civilExpiry paid (.years 1)

/-! ## The public fund -/

inductive Culprit where
  | insured
  | unknownVehicle
  | uninsured
  | robbed
  /-- Used as a weapon. -/
  | deliberateWeapon
  deriving DecidableEq, Repr

inductive Payer where
  | insurer | fund | none
  deriving DecidableEq, Repr

/-- What the fund bears if the vehicle was a light personal one (see `Vehicle.isLightPersonal`): injuries that needed medical care, and death;
    never things, unless a regulation extends it.
    [L:2025:5 art. da-1] «se circunscribirá a los daños personales que requieran atención sanitaria, en caso de lesiones, o derivados del
    fallecimiento de la víctima, que se ocasionen por vehículos personales ligeros» -/
def fundBearsForLightVehicle (damageToThings neededCareOrDied : Bool) : Bool := !damageToThings && neededCareOrDied

/-- Who pays for an accident with a motor vehicle in Spain. `significantInjury`: death, permanent incapacity, or temporary incapacity with more than three days in
    hospital in the same accident. `knowingPassenger`: the victim was in the vehicle of his own will and, as the fund proves, knew that it was
    uninsured or robbed.
    [RDLEG:2004:8 art. 11] «a) Indemnizar a quienes hubieran sufrido daños en sus personas, por siniestros ocurridos en España, en aquellos casos
    en que el vehículo a motor causante sea desconocido. No obstante, si como consecuencia de un accidente causado en este supuesto se hubieran
    derivado daños personales significativos, el Consorcio de Compensación de Seguros habrá de indemnizar también los eventuales daños en los
    bienes derivados del mismo accidente.» «Se considerarán daños personales significativos la muerte, la incapacidad permanente o la incapacidad
    temporal que requiera, al menos, una estancia hospitalaria superior a tres días.» «c) Indemnizar los daños a las personas y en los bienes
    ocasionados en España por un vehículo a motor que esté asegurado y haya sido objeto de robo o robo de uso.» «g) Indemnizar los daños a las
    personas y en los bienes ocasionados en España por un vehículo a motor utilizado como medio para causar deliberadamente estos daños.»
    «quedarán excluidos de la indemnización por el Consorcio los daños a las personas y en los bienes sufridos por quienes ocuparan
    voluntariamente el vehículo a motor causante del siniestro, conociendo, según los casos, que este no estaba asegurado o cubierto por
    garantía, o que había sido robado, siempre que el Consorcio probase que aquellos conocían tales circunstancias» -/
def Culprit.payer (c : Culprit) (damageToThings significantInjury knowingPassenger : Bool) : Payer :=
  match c with
  | .insured => .insurer
  | .unknownVehicle => if !damageToThings || significantInjury then .fund else .none
  | .uninsured | .robbed => if knowingPassenger then .none else .fund
  | .deliberateWeapon => .fund

/-- A parked car damaged by a driver who fled: nobody pays, unless somebody was badly hurt in the same accident. -/
theorem hit_and_run (k : Bool) :
    Culprit.unknownVehicle.payer true false k = .none ∧ Culprit.unknownVehicle.payer true true k = .fund := ⟨rfl, rfl⟩

/-- What the fund pays for things damaged by an unknown vehicle. `deductible`: as a regulation may set it. [RDLEG:2004:8 art. 11] «podrá fijarse
    reglamentariamente una franquicia no superior a 500 euros.» -/
def fundForThings (damage deductible : NatCents) : NatCents := min damage (coverThings false) - min deductible (euros 500)

/-- Dispute between fund and insurer: the victim is paid by the fund at once, and the insurer that must bear it returns the sum with the legal
    interest and a quarter more. `legalInterest`: the simple legal interest on the sum since the payment.
    [RDLEG:2004:8 art. 11] «esta reembolsará al Consorcio de Compensación de Seguros la cantidad indemnizada más los intereses legales,
    incrementados en un 25 por 100, desde la fecha en que abonó la indemnización.» -/
def reimbursement (paid legalInterest : NatCents) : NatCents := paid + legalInterest * 125 / 100

/-- The fund cannot send the victim to the culprit first. [RDLEG:2004:8 art. 11] «El Consorcio no podrá condicionar el pago de la indemnización a
    la prueba por parte del perjudicado de que la persona responsable no puede pagar o se niega a hacerlo.» -/
def fundMayWait (_culpritCanPay : Bool) : Bool := false

end SpanishLaw.Civil.MotorLiability
