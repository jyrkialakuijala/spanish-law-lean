import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Ground handling, building near airports, drones, damage on the ground by aircraft

Ground handling at airports of general interest (Real Decreto 1161/1999), servitudes that protect air navigation (Real Decreto 369/2023), civil use of unmanned aircraft (Real Decreto 517/2024, which completes regulations of the European Union that are not modelled) and liability for damage on the ground (Ley 48/1960 with the amounts of Real Decreto 37/2001). Lengths are metres, masses grams or kilograms as named.

COVERS RD:1999:1161 1-4, 6, 7, 9, 10, 12-15, 17, da-4
COVERS RD:2023:369 10, 14, 15, 31-34
COVERS RD:2024:517 3, 6-8, 16, 36, 38-44, 47, 49, 51, da-5
COVERS L:1960:48 119-124, 126, 127
COVERS RD:2001:37 4, 5
LEFT OUT RD:1999:1161 5, 8, 11, 16, 18, da-1, da-2, dt-1, dt-2: shared installations, contract with the airport, papers, rules of 1999
LEFT OUT RD:1999:1161 6: criteria for the choice of users, report to the European Commission
LEFT OUT RD:2023:369 1-9, 11-13, 16-30, 35: geometry of the servitudes, their approval, reports on town plans
LEFT OUT RD:2023:369 15: lower limits set by the Ministry of Defence
LEFT OUT RD:2024:517 36, 38, 39, 41-44, 47: particular zones, military deployment, details of coordination, public bodies outside the EASA rules
LEFT OUT RD:2024:517 1, 2, 4, 5, 9-15, 17-35, 37, 45, 46, 48, 50, 52, 59-64: model clubs, certification, training, restricted airspace, competences
LEFT OUT L:1960:48 1-118, 125, 128-159: other matters of air law; carriage is in `Civil/Carriage.lean`
LEFT OUT L:1960:48 119: scale for death and injury raised by a fifth, reduction in proportion among several victims
LEFT OUT L:1960:48 121, 122: liability of employees, liability in second place of the owner whose aircraft was taken
LEFT OUT RD:2001:37 1-3, 6: passengers, occupants, baggage
-/

namespace SpanishLaw.Public.AirportsAndAirspace

open SpanishLaw.Core

/-! ## Ground handling -/

/-- Yearly traffic of an airport. [RD:1999:1161 art. 1] «regular la prestación de los servicios de asistencia en tierra en los aeropuertos de interés general» only -/
structure Traffic where
  passengers : Nat
  freightTonnes : Nat
  deriving DecidableEq, Repr

/-- Agents allowed for each kind of ramp service (baggage, runway operations, fuel, freight between terminal and aircraft), before orders that raise and exceptions that lower the number. `none`: the text has no rule.
    [RD:1999:1161 art. 4] «En los aeropuertos cuyo tráfico anual sea superior a un millón de pasajeros o a 25.000 toneladas de carga transportada por avión, el número de agentes de asistencia en tierra que podrán prestar las categorías de servicios de rampa quedará limitado a dos por categoría de servicio.» «En los aeropuertos cuyo tráfico anual sea inferior al indicado en el apartado anterior habrá un solo agente que preste los servicios de rampa a terceros por categoría.» «podrá incrementarse progresivamente al número de agentes cuando las condiciones en los aeropuertos lo permitan» «No obstante lo anterior, cuando las condiciones del aeropuerto lo permitan, AENA podrá incrementar el número de agentes que presten servicios de rampa exclusivamente a las aeronaves que realicen operaciones de aviación general» -/
def rampAgents (t : Traffic) : Option Nat :=
  if 1000000 < t.passengers || 25000 < t.freightTonnes then some 2
  else if t.passengers < 1000000 && t.freightTonnes < 25000 then some 1
  else none

/-- FINDING: article 4 divides airports into those above and those below a million passengers or 25000 tonnes; an airport with exactly one of these figures and not above the other falls in neither class. The rule on self-handling says "equal or more". -/
theorem exactly_a_million : rampAgents ⟨1000000, 0⟩ = none ∧ rampAgents ⟨999999, 0⟩ = some 1 ∧ rampAgents ⟨1000001, 0⟩ = some 2 := by decide

/-- Agents every user must be able to choose from for ramp services. [RD:1999:1161 art. 14] «Salvo en el caso de las excepciones acordadas con arreglo a lo previsto en el artículo 6, AENA deberá garantizar a todos los usuarios de un aeropuerto que pueden elegir, para la prestación de cada categoría de servicios de rampa, al menos entre dos agentes de asistencia en tierra.» -/
def choiceGuaranteed (exceptionUnderArticle6 : Bool) : Nat := if exceptionUnderArticle6 then 1 else 2

/-- FINDING: article 14.5 promises the users of "an airport" the choice between two ramp agents unless an exception under article 6 was granted; article 4.3 gives smaller airports a single one, without any such exception. By the letter both cannot be kept there. -/
theorem small_airport_contradiction (p f : Nat) (hp : p < 1000000) (hf : f < 25000) :
    ∃ n, rampAgents ⟨p, f⟩ = some n ∧ n < choiceGuaranteed false := by
  refine ⟨1, ?_, by decide⟩
  simp [rampAgents, hp, hf, Nat.not_lt.mpr (Nat.le_of_lt hp), Nat.not_lt.mpr (Nat.le_of_lt hf)]

/-- Kinds of service: the ramp services are restricted, the others open to every authorised agent.
    [RD:1999:1161 art. 4] «podrán prestar servicios de asistencia a terceros, distintos de los servicios de rampa, en los aeropuertos de interés general» -/
inductive HandlingService where
  | passengers | cleaning | catering | administration | aircraftMaintenance | flightCrew | groundTransport
  | baggage | rampOperations | fuel | freightRamp
  deriving DecidableEq, Repr
/-- [RD:1999:1161 art. 2] «Asistencia de equipajes.» «Asistencia a las operaciones en pista.» «Asistencia de combustible y lubricante.» «en lo que respecta a la manipulación física de la carga y del correo entre la terminal del aeropuerto y el avión» -/
def HandlingService.ramp : HandlingService → Bool
  | .baggage | .rampOperations | .fuel | .freightRamp => true
  | _ => false

/-- How far an airline may serve itself, as long as no exception for lack of space has been made under article 6: that may reserve any service to some users, and forbid self-handling on the ramp or leave it to one.
    [RD:1999:1161 art. 6] «Prohibir o limitar a un solo usuario el ejercicio de la autoasistencia para una o varias categorías de servicios de rampa.» -/
inductive SelfHandling where
  /-- With its authorisation, freely. -/
  | free
  /-- Free, but a ministerial order may limit the number of users, not below two. -/
  | limitableToTwo
  /-- Only if the airport authorises it on grounds of space and safety. -/
  | byLeaveOfAirport
  deriving DecidableEq, Repr

/-- [RD:1999:1161 art. 3] «para el conjunto de los servicios enumerados en el anexo, distintos de los de rampa, en todos los aeropuertos de interés general» «podrá limitarse, hasta un mínimo de dos, el número de usuarios autorizados a practicar la autoasistencia para una o varias de las categorías de servicios de rampa, en los aeropuertos cuyo tráfico anual sea igual o superior a un millón de movimientos de pasajeros o a 25.000 toneladas de carga transportada por avión» «únicamente cuando las características físicas de las instalaciones, sus condiciones de utilización y la seguridad de las mismas y de las aeronaves lo permitan» -/
def selfHandling (s : HandlingService) (t : Traffic) : SelfHandling :=
  if !s.ramp then .free
  else if 1000000 ≤ t.passengers || 25000 ≤ t.freightTonnes then .limitableToTwo
  else .byLeaveOfAirport

theorem self_check_in_free (t : Traffic) : selfHandling .passengers t = .free := rfl

/-- Whether service for another airline still counts as self-handling: only inside a group, by a majority holding of one in the other or of the same body in both; a company made up of such users alone counts too (since 2025).
    [RD:1999:1161 art. 2] «Uno de ellos tenga una participación mayoritaria en el otro» «Una misma entidad tenga una participación mayoritaria en cada uno de ellos.» «las sociedades constituidas exclusivamente por dichos usuarios, para prestar servicios de asistencia en tierra» «sin celebrar con un tercero ningún contrato» -/
def countsAsSelf (majorityInOther sameMajorityOwner companyOfSuchUsersOnly : Bool) : Bool := majorityInOther || sameMajorityOwner || companyOfSuchUsersOnly

/-- Longest limits under the exception for lack of space: three years, but two for a single ramp agent, extended once by two with leave of the European Commission. In years. After the three years the exception may be taken anew: [RD:1999:1161 art. 6] «La extensión, más allá de dicho plazo, se adoptará conforme a lo previsto para su establecimiento inicial.»
    [RD:1999:1161 art. 6] «no será superior a tres años» «no podrán extenderse por un plazo superior a dos años» «podrá prorrogar dicho plazo por dos años más» «distintos de los correspondientes a los servicios de rampa» -/
def exceptionYears (singleRampAgent extended : Bool) : Nat := if singleRampAgent then (if extended then 4 else 2) else 3

/-- An authorisation for each airport; seven years at most; renewal asked six months before the end. [RD:1999:1161 art. 9] «requiere la previa obtención de una autorización para cada uno de los aeropuertos de interés general» «Las autorizaciones se otorgarán por un período máximo de siete años» «la solicitud de renovación deberá presentarse con una antelación mínima de seis meses a su fecha de vencimiento» -/
def authorisationUntil (granted : Date) : Date := civilExpiry granted (.years 7)
def renewalInTime (asked expiry : Date) : Bool := decide (civilExpiry asked (.months 6) ≤ expiry)

/-- Silence after six months grants the authorisation. [RD:1999:1161 art. 12] «Transcurrido el plazo máximo para resolver sin que haya recaído resolución expresa, la solicitud podrá considerarse estimada.» «en el plazo máximo de seis meses desde la fecha en que las mismas hayan tenido entrada en su registro» -/
def grantedBySilenceAfter (p : Place) (received : Date) : Date := adminExpiry p received (.months 6)

theorem renewal_example : renewalInTime ⟨2027, 1, 10⟩ ⟨2027, 7, 10⟩ = true ∧ renewalInTime ⟨2027, 1, 11⟩ ⟨2027, 7, 10⟩ = false := by decide

/-- Conditions an applicant must meet. An agent for others must also be up to date with taxes and social security and not insolvent; an airline serving itself need not show these.
    [RD:1999:1161 art. 10] «Los agentes de asistencia en tierra a terceros deberán estar al corriente del cumplimiento de las obligaciones tributarias y de Seguridad Social» «Para los agentes de asistencia en tierra a terceros, no haber sido declarados en quiebra» «salvo las impuestas por hechos que no tuvieran relación directa con la actividad aeroportuaria» «con un mínimo de 500.000.000 de pesetas» -/
structure Applicant where
  servesOthers : Bool
  taxesPaid : Bool
  insolvent : Bool
  /-- Barred or suspended by a penal judgment in connection with airports, or punished for a very serious breach of airport safety or for a serious one of labour law. -/
  barred : Bool
  deriving DecidableEq, Repr
def Applicant.qualifies (a : Applicant) : Bool := !a.barred && (!a.servesOthers || (a.taxesPaid && !a.insolvent))

theorem airline_in_insolvency_may_serve_itself : (Applicant.mk false true true false).qualifies = true ∧ (Applicant.mk true true true false).qualifies = false := by decide

/-- Selected ramp agents serve seven years; who selects depends on whether the airport body competes itself. [RD:1999:1161 art. 14] «Los agentes de asistencia serán seleccionados por un período de siete años.» «siempre que AENA no preste servicios similares en el aeropuerto y no controle, directa ni indirectamente, o tenga participación en una empresa que preste los mismos servicios en dicho aeropuerto» «la selección será realizada, previa consulta al Comité de usuarios e informe de AENA, por la Dirección General de Aviación Civil» [RD:1999:1161 art. da-4] «AENA podrá agrupar todos o algunos de los aeropuertos en un único proceso de selección» -/
inductive Selector where | airportBody | aviationDirectorate deriving DecidableEq, Repr
def selector (airportBodyCompetes : Bool) : Selector := if airportBodyCompetes then .aviationDirectorate else .airportBody

/-- In the larger airports one of the selected agents must be independent of the airport body and of airlines with over 25 % of the traffic. [RD:1999:1161 art. 14] «en los aeropuertos cuyo tráfico anual sea superior a dos millones de pasajeros o 50.000 toneladas de carga transportada por avión, al menos uno de los agentes de asistencia en tierra seleccionado deberá ser independiente de AENA, de los usuarios que durante el año anterior al de la selección hayan transportado más del 25 por 100 de los pasajeros o de la carga» -/
def independentAgentNeeded (t : Traffic) : Bool := 2000000 < t.passengers || 50000 < t.freightTonnes

/-- The committee of users has two months; its silence is favourable. [RD:1999:1161 art. 7] «se emitirán en un plazo máximo de dos meses desde que fueran solicitados. Transcurrido el mismo sin un pronunciamiento expreso, se entenderá que son favorables» -/
def committeeFavourable (answered : Option Bool) : Bool := answered.getD true

/-- Loss of the conditions: suspension at once and revocation proceedings; for safety, environment and conduct duties only if safety or regular service is gravely harmed. Cured in time, the suspension falls. [RD:1999:1161 art. 13] «de las obligaciones establecidas en los párrafos a), b) o d) del artículo 10.2, y, en todo caso, de las restantes obligaciones establecidas en el mismo artículo, cuando perjudique de modo grave la seguridad del aeropuerto o el regular funcionamiento de los servicios aeroportuarios» «Si durante la tramitación de dicho procedimiento las irregularidades observadas son subsanadas, quedará sin efecto la suspensión.» [RD:1999:1161 art. 15] «deberán llevar una estricta separación contable» [RD:1999:1161 art. 17] «podrá denegar» rights to agents of third countries without reciprocity -/
def suspends (conditionInsuranceOrAccounts otherDuty graveHarm cured : Bool) : Bool := (conditionInsuranceOrAccounts || (otherDuty && graveHarm)) && !cured

/-! ## Building near airports and tall structures -/

/-- Whether a work needs the prior favourable agreement of the aviation authority (or of the Ministry of Defence).
    [RD:2023:369 art. 31] «no podrán desarrollarse dichas construcciones, instalaciones o plantaciones, que se encuentren en los espacios y zonas afectados por servidumbres aeronáuticas o que puedan ser consideradas obstáculos» «Igualmente se exigirá acuerdo favorable para las actuaciones no sujetas a control previo administrativo.» «No será necesario el previo acuerdo favorable a que se refiere este artículo para las actuaciones que lleven a cabo, en el ejercicio de sus funciones aeroportuarias, los gestores de los aeropuertos de interés general en las superficies de su titularidad comprendidas en la zona de servicio delimitada en sus planes directores»
    [RD:2023:369 art. 15] «fuera de servidumbres aeronáuticas, incluyendo sus aguas territoriales, de construcciones o instalaciones que tengan una altura igual o superior a 100 metros sobre el nivel del terreno o agua circundantes»
    [RD:2023:369 art. 32] «no aplicarán a la construcción, establecimiento o modificación de obstáculos de altura igual o superior a 100 metros o de aerogeneradores» «salvo que se confirmen expresamente» -/
structure Work where
  heightMetres : Nat
  inServitudeZone : Bool
  windTurbine : Bool
  /-- The place lies in an area freed by published resolution. -/
  inFreedArea : Bool
  /-- By the manager of an airport of general interest on its own ground in the service zone, by a provider of air navigation for planned installations, or by another manager on the air side of his aerodrome. -/
  byAirportManager : Bool
  deriving DecidableEq, Repr
def Work.needsAgreement (w : Work) : Bool :=
  if w.inServitudeZone then !w.byAirportManager && (!w.inFreedArea || 100 ≤ w.heightMetres || w.windTurbine)
  else decide (100 ≤ w.heightMetres)

/-- Even a tree plantation or a crane without need of any town licence needs the agreement under a servitude; far from airports the threshold is 100 metres. -/
theorem crane_near_airport : (Work.mk 30 true false false false).needsAgreement = true ∧ (Work.mk 99 false false false false).needsAgreement = false ∧ (Work.mk 100 false false false false).needsAgreement = true := by decide

theorem turbine_never_freed (h : Nat) (f : Bool) : (Work.mk h true true f false).needsAgreement = true := by simp [Work.needsAgreement]

/-- Silence after six months refuses, so the town may not grant its licence. [RD:2023:369 art. 33] «será de seis meses, transcurrido el cual se entenderá emitido en sentido desfavorable» [RD:2023:369 art. 31] «no podrán autorizar, ni expresa ni implícitamente o mediante consideración favorable de una comunicación previa o declaración responsable» «No podrán adquirirse derechos en contra de las servidumbres aeronáuticas.» -/
def townMayPermit (w : Work) (agreementGiven : Bool) : Bool := !w.needsAgreement || agreementGiven
def agreementRefusedAfter (p : Place) (asked : Date) : Date := adminExpiry p asked (.months 6)

/-- The agreement falls if building has not begun within five years. [RD:2023:369 art. 31] «si no se hubieran iniciado los trabajos de construcción en un plazo de 5 años» -/
def agreementLapses (agreed : Date) : Date := civilExpiry agreed (.years 5)

/-- Whether a work may be authorised as to its height (the authority is not obliged, and the agreement is needed besides). Above the limiting surface: only with an authorisation of the obstacle, on proof that safety is not at stake, or if other obstacles screen it. [RD:2023:369 art. 10] «salvo que se encuentren amparadas en su correspondiente autorización de obstáculo prevista en los casos excepcionales» «salvo en los casos excepcionales contemplados en el artículo 28» [RD:2023:369 art. 34] «que no se compromete la seguridad, ni queda afectada de modo significativo la regularidad de las operaciones de aeronaves» [RD:2023:369 art. 14] «podrán prohibir, limitar o condicionar actividades que se ubiquen dentro de la misma» such as fireworks, lasers and what draws birds -/
def obstacleAllowed (aboveSurface : Bool) (safe : Finding) (screenedByOthers : Bool) : Option Bool :=
  if !aboveSurface || screenedByOthers then some true else safe.decide true false

/-! ## Drones -/

/-- Outside the decree: flights wholly indoors, tethered aircraft of annex I and military ones. [RD:2024:517 art. 3] «en espacios interiores cerrados o en aquellos espacios donde la probabilidad de que la aeronave no tripulada escape hacia espacio aéreo abierto sea muy baja» «Las aeronaves no tripuladas y a los UAS militares» -/
def decreeApplies (indoors tetheredAnnexI military : Bool) : Bool := !indoors && !tetheredAnnexI && !military

/-- Category of the operation under the regulations of the Union. -/
inductive DroneCategory where | openA1 | openA2 | openA3 | specific | certified deriving DecidableEq, Repr
/-- Class marking; `ownBuild`: built privately, with its mass; `legacy`: without marking, placed on the market before the class rules (article 20 of the implementing regulation). -/
inductive DroneClass where | c0 | c0Toy | c1 | c2 | c3 | c4 | ownBuild (grams : Nat) | legacy deriving DecidableEq, Repr

/-- Youngest remote pilot in the open category; the operator (who answers for the flight) must always be sixteen.
    [RD:2024:517 art. 7] «La edad mínima de dieciséis años» «A doce años, para la utilización de UAS en la subcategoría A1» «que no sea un juguete en el sentido del Real Decreto 1205/2011» «A catorce años, en los supuestos siguientes» «Un UAS de construcción privada con una MTOM inferior a 25 kilogramos»
    [RD:2024:517 art. 6] «se establece en dieciséis años» [RD:2024:517 art. 16] «se establece en dieciséis años» for public services too.
    Toys and the age in the specific category follow the regulations of the Union: `none`. -/
def youngestPilot : DroneCategory → DroneClass → Option Nat
  | _, .c0Toy => none
  | .openA1, .c0 | .openA1, .legacy => some 12
  | .openA1, .c1 | .openA2, .c2 | .openA3, .c2 | .openA3, .c3 | .openA3, .c4 | .openA3, .legacy => some 14
  | .openA3, .ownBuild g => if g < 25000 then some 14 else none
  | .openA1, _ | .openA2, _ | .openA3, _ => some 16
  | .specific, _ | .certified, _ => none
def youngestOperator : Nat := 16

/-- A pilot of twelve cannot be his own operator: somebody of sixteen or more must answer for the flight. -/
theorem child_pilot_needs_operator : youngestPilot .openA1 .c0 = some 12 ∧ 12 < youngestOperator := by decide

inductive DroneInsurance where
  /-- Amounts of Regulation (EC) 785/2004. -/
  | unionRegulation
  /-- Amounts of Real Decreto 37/2001; a club or federation policy will do. -/
  | nationalAmounts
  | notCompulsory
  deriving DecidableEq, Repr

/-- [RD:2024:517 art. 8] «Los operadores de UAS con aeronaves no tripuladas con una MTOM igual o superior a 20 kilogramos estarán asegurados de conformidad con el Reglamento (CE) n.º 785/2004» «En la categoría «abierta», dentro de subcategoría A2;» «En la categoría «específica», en cualquier modalidad; o» «El resto de las operaciones con UAS con una MTOM inferior a 20 kilogramos, quedan excepcionadas del cumplimiento de las obligaciones de aseguramiento»
    [RD:2024:517 art. da-5] «Las operaciones de UAS realizadas íntegramente en espacios interiores y las realizadas por aeronaves no tripuladas ancladas excluidas del ámbito de aplicación de este real decreto» are free of it too. -/
def droneInsurance (grams : Nat) (c : DroneCategory) (indoorsOrTethered : Bool) : DroneInsurance :=
  if indoorsOrTethered then .notCompulsory
  else if 20000 ≤ grams then .unionRegulation
  else match c with
    | .openA2 | .specific | .certified => .nationalAmounts
    | .openA1 | .openA3 => .notCompulsory

/-! ### Liability for damage on the ground -/

/-- Ceiling for each aircraft and accident in special drawing rights, by mass allowed at take-off in kilograms.
    [L:1960:48 art. 119] «Para aeronaves de hasta 500 kilogramos de peso bruto, 220.000 derechos especiales de giro.» «660.000 derechos especiales de giro, más 520 derechos especiales de giro por kilogramo que exceda de los 1.000» «3.260.000 derechos especiales de giro, más 330» «7.880.000 derechos especiales de giro, más 190» «13.580.000 derechos especiales de giro, más 130» «No obstante, las indemnizaciones debidas por daños a las personas gozarán de preferencia para el cobro»
    [RD:2001:37 art. 4] «A los efectos previstos en el artículo 119 de la Ley 48/1960, las indemnizaciones debidas, por aeronave y accidente, estarán limitadas» «No obstante, las indemnizaciones debidas por daños a las personas gozarán de preferencia» -/
def groundDamageCeiling (kg : Nat) : Nat :=
  if kg ≤ 500 then 220000
  else if kg ≤ 1000 then 660000
  else if kg ≤ 6000 then 660000 + 520 * (kg - 1000)
  else if kg ≤ 20000 then 3260000 + 330 * (kg - 6000)
  else if kg ≤ 50000 then 7880000 + 190 * (kg - 20000)
  else 13580000 + 130 * (kg - 50000)

theorem ceiling_grows (a b : Nat) (h : a ≤ b) : groundDamageCeiling a ≤ groundDamageCeiling b := by
  unfold groundDamageCeiling; grind

/-- What the operator owes for harm on the ground, in special drawing rights. Fault is not asked for; the ceiling falls with intent or gross negligence, and for one who took the aircraft without leave.
    [L:1960:48 art. 120] «La razón de indemnizar tiene su base objetiva en el accidente o daño y procederá, hasta los límites de responsabilidad que en este capítulo se establecen, en cualquier supuesto, incluso en el de accidente fortuito»
    [L:1960:48 art. 121] «No obstante lo dispuesto en el artículo anterior» «no podrán ampararse en los límites de responsabilidad que en este capítulo se establecen, si se prueba que el daño es el resultado de una acción u omisión suya o de sus dependientes, en la que exista dolo o culpa grave»
    [L:1960:48 art. 122] «responderá aquélla ilimitadamente de los daños» [RD:2001:37 art. 5] «No obstante las limitaciones» higher limits may be agreed. -/
def groundDamageOwed (kg damage : Nat) (intentOrGrossFault : Finding) (tookWithoutLeave : Bool) : Option Nat :=
  if tookWithoutLeave then some damage else intentOrGrossFault.decide damage (min damage (groundDamageCeiling kg))

theorem no_fault_needed (kg d : Nat) : groundDamageOwed kg d .denied false = some (min d (groundDamageCeiling kg)) := rfl

/-- FINDING: a drone just under 20 kilograms in subcategory A3, or a small one in A1, needs no insurance, although air law makes its operator liable without any fault for up to 220000 special drawing rights, the same as for a manned aircraft of half a tonne. The exemption lifts the duty to insure, not the liability. -/
theorem uninsured_strict_liability :
    droneInsurance 19999 .openA3 false = .notCompulsory ∧ groundDamageCeiling 20 = 220000 ∧ groundDamageOwed 20 150000 .denied false = some 150000 := by decide

/-- Collision of two aircraft: both answer in full to third persons; between them the one whose crew alone was at fault bears all; with common or unknown fault, or by chance, each by the mass of his aircraft. Share of the first operator in thousandths; `onlyFirstAtFault`: `none` if the fault is common, unknown or nobody's. [L:1960:48 art. 123] «serán solidariamente responsables de los daños causados a tercero» «Si la colisión ocurre por culpa de la tripulación de una de ellas serán de cargo del empresario los daños y pérdidas, y si la culpa fuese común o indeterminada, o por caso fortuito, cada uno de los empresarios responderá en proporción al peso de la aeronave» -/
def collisionShare (onlyFirstAtFault : Option Bool) (kg₁ kg₂ : Nat) : Nat :=
  match onlyFirstAtFault with
  | some true => 1000
  | some false => 0
  | none => kg₁ * 1000 / (kg₁ + kg₂)

/-- A two-tonne aircraft and one of six: by chance the light one bears a quarter, by the fault of its crew all. -/
theorem collision_example : collisionShare none 2000 6000 = 250 ∧ collisionShare (some true) 2000 6000 = 1000 := by decide

/-- The claim is time-barred six months after the damage (interruption is not modelled). [L:1960:48 art. 124] «prescribirá a los seis meses, a contar desde la fecha en que se produjo el daño» [L:1960:48 art. 126] «las responsabilidades derivadas de los daños causados a tercero por la aeronave en tierra, agua o vuelo» [L:1960:48 art. 127] «Serán obligatorios el seguro de pasajeros, el de daños causados a tercero» -/
def groundClaimUntil (damage : Date) : Date := civilExpiry damage (.months 6)

/-- FINDING: the term is half the year of ordinary liability outside contract, and it runs from the damage, not from the day when the victim learnt of it: one hit by a drone whose operator is found only after seven months has lost the claim of air law (whether the claim of the Civil Code stays open beside it, this act does not say). -/
theorem found_too_late : ¬ (Date.mk 2027 2 1) ≤ groundClaimUntil ⟨2026, 7, 1⟩ := by decide

/-! ### Where drones may fly -/

/-- Flight over built-up areas (houses, estates with streets, sewers and lighting, public beaches and parks with facilities), up to 300 metres above the highest obstacle within 600 metres.
    [RD:2024:517 art. 40] «Núcleos de población con áreas consolidadas por la edificación» «entre las que, en todo caso, se encuentran las playas que reúnan ambos requisitos así como los parques o jardines de competencia de las Entidades locales» -/
structure TownFlight where
  category : DroneCategory
  grams : Nat
  droneClass : DroneClass
  /-- The operator must be in the register (rule of the Union). -/
  mustRegister : Bool
  /-- Calendar days between the notice to the Ministry of the Interior and the flight; `none`: no notice. -/
  noticeDays : Option Nat
  /-- Horizontal distance to houses, their yards and gardens, metres; 0 means above them. -/
  distanceToHouses : Nat
  lowSpeedMode : Bool
  /-- The holder or manager of the building has released the operator beforehand. -/
  releasedByHouse : Bool
  forbiddenByPolice : Bool
  deriving DecidableEq, Repr

/-- Least distance to houses in the open category. [RD:2024:517 art. 40] «a una distancia de seguridad horizontal de al menos 5 metros de edificios» «mantendrá la aeronave no tripulada a una distancia de seguridad horizontal de al menos 30 metros de edificios» «a un mínimo de 5 metros, cuando utilice UAS de clase C2 con una función activa del modo de baja velocidad» «igual o superior a 250 gramos» «no sobrevuele edificios, construcciones estables similares a edificios, casas, ni cualquier otro domicilio de personas físicas, incluyendo en todos los casos sus zonas de recreo, patios y zonas análogas»
    Lighter ones and other classes need only not fly above: one metre stands for "not above". -/
def leastDistance (f : TownFlight) : Nat :=
  match f.category, f.droneClass with
  | .openA1, .c1 => if 250 ≤ f.grams then 5 else 1
  | .openA2, .c2 => if f.grams < 4000 then (if f.lowSpeedMode then 5 else 30) else 1
  | .openA1, _ | .openA2, _ | .openA3, _ => 1
  | .specific, _ | .certified, _ => 0

/-- [RD:2024:517 art. 40] «deberán comunicarlo previamente al Ministerio del Interior con una antelación mínima de cinco días naturales respecto a la fecha prevista para el inicio de la operación» «podrán limitar o prohibir su realización» «No obstante lo previsto en la letra b) del apartado 3, el órgano competente, el titular o administrador responsable del edificio» «podrá eximirle» «no son aplicables a las operaciones realizadas en ejecución de actividades o servicios no EASA»
    Rules of the Union on people below, height and registration stay on top. -/
def TownFlight.allowed (f : TownFlight) : Bool :=
  !f.forbiddenByPolice && (!f.mustRegister || f.noticeDays.any (5 ≤ ·)) && (f.releasedByHouse || decide (leastDistance f ≤ f.distanceToHouses))

/-- A light camera drone over the neighbour's garden: forbidden even with notice given, unless the neighbour releases it. -/
theorem neighbours_garden :
    let f : TownFlight := ⟨.openA1, 249, .c0, true, some 5, 0, false, false, false⟩
    f.allowed = false ∧ { f with releasedByHouse := true }.allowed = true ∧ { f with distanceToHouses := 1 }.allowed = true ∧ { f with distanceToHouses := 1, noticeDays := some 4 }.allowed = false := by decide

/-- Distance kept from works of essential services (power, water, ports, railways, roads, telephone, hospitals): 25 m from lines, 10 m from others, 50 m above; less only with express leave of the holder. Reading adopted: the border itself belongs to the zone.
    [RD:2024:517 art. 39] «En el caso de infraestructuras lineales, hasta una distancia horizontal de 25 metros medidos desde los extremos exteriores de sus laterales.» «En el caso de infraestructuras no lineales, a una distancia horizontal de 10 metros» «a una altura mínima de 50 metros sobre el punto más elevado» «no se podrán realizar operaciones con UAS salvo permiso previo y expreso del titular o del gestor responsable» -/
def nearInfrastructureAllowed (linear : Bool) (horizontal above : Nat) (holderAllows : Bool) : Bool :=
  holderAllows || decide ((if linear then 25 else 10) < horizontal) || decide (50 < above)

/-- A road is a line of 25 metres each side: crossing it below 50 metres needs leave of the road's holder. -/
theorem crossing_a_road : nearInfrastructureAllowed true 0 40 false = false ∧ nearInfrastructureAllowed true 0 51 false = true := by decide

inductive Aerodrome where | publicAerodrome | publicHeliport | restrictedAerodrome | restrictedHeliport deriving DecidableEq, Repr

/-- Whether a point lies in the forbidden zone round an aerodrome: metres beyond the end of the runway (in its line), metres to the side of the axis, height above the reference point. For restricted heliports both stand for the distance from the centre. Military fields count as public.
    [RD:2024:517 art. 41] «un área de 6 kilómetros de longitud medida desde los extremos de pista en sentido de prolongación del eje de pista hacia fuera y una anchura de 5 kilómetros a ambos lados» «un área de 10 kilómetros de longitud» «una anchura de 7,5 kilómetros a ambos lados» «un área de 2,5 kilómetros de longitud» «de 3,3 kilómetros de longitud» «un área de 3 kilómetros de longitud» «de 5 kilómetros de longitud» «una anchura de 4,5 kilómetros a ambos lados» «un área circular de 2,5 kilómetros de radio» «Por encima de los 90 metros y hasta los 450 metros de altura» -/
def Aerodrome.inZone (a : Aerodrome) (beyond side height : Nat) : Bool :=
  let box (l w : Nat) : Bool := decide (beyond ≤ l) && decide (side ≤ w)
  match a with
  | .publicAerodrome => if height ≤ 45 then box 6000 5000 else decide (height ≤ 900) && box 10000 7500
  | .publicHeliport => if height ≤ 90 then box 2500 2500 else decide (height ≤ 900) && box 3300 3300
  | .restrictedAerodrome => if height ≤ 45 then box 3000 3000 else decide (height ≤ 900) && box 5000 4500
  | .restrictedHeliport => if height ≤ 90 then decide (beyond * beyond + side * side ≤ 2500 * 2500) else decide (height ≤ 450) && decide (beyond * beyond + side * side ≤ 3300 * 3300)

/-- The zone widens with height: at seven kilometres from the runway a drone may fly at 45 metres and not at 46. -/
theorem lower_is_free : Aerodrome.publicAerodrome.inZone 7000 0 45 = false ∧ Aerodrome.publicAerodrome.inZone 7000 0 46 = true := by decide

/-- Flight near an aerodrome or in controlled airspace: near an aerodrome only as coordinated; in controlled airspace and flight information zones also in sight and up to 60 metres without coordination.
    [RD:2024:517 art. 41] «está prohibida la operación de UAS, sin perjuicio de las excepciones recogidas en el artículo 44» «No obstante lo previsto en el apartado 2, a través de los procedimientos operativos de coordinación» [RD:2024:517 art. 42] «está prohibida la operación de UAS, salvo que se realice con sujeción a las siguientes reglas» «a una altura máxima de 60 metros y fuera de las zonas geográficas de UAS generales por razón de la seguridad operacional en el entorno de los aeródromos o helipuertos»
    [RD:2024:517 art. 38] «el permiso previo y expreso del titular o del gestor responsable de las infraestructuras, instalaciones o terrenos a sobrevolar» over military places. -/
def airspaceAllows (aerodromeZone controlled inSight : Bool) (height : Nat) (coordinated : Bool) : Bool :=
  if aerodromeZone then coordinated else !controlled || coordinated || (inSight && decide (height ≤ 60))

/-- Silence of the airport for a month is a refusal; it may still agree later. [RD:2024:517 art. 43] «la operación no podrá realizarse en ningún caso salvo que se cuente con coordinación o respuesta afirmativa expresa de todos y cada uno de los gestores» «se entenderá en todo caso denegada tácitamente cuando no se haya acordado la coordinación de la operación u operaciones y haya transcurrido el plazo de un mes» «No obstante, la coordinación entre el gestor de aeródromo o el proveedor ATS afectados y el operador de UAS podrá acordarse posteriormente» -/
def coordinated (answers : List (Option Bool)) : Bool := !answers.isEmpty && answers.all (· == some true)

theorem one_silence_blocks (as : List (Option Bool)) (h : none ∈ as) : coordinated as = false := by
  simp only [coordinated, Bool.and_eq_false_iff, List.all_eq_false]
  exact Or.inr ⟨none, h, by decide⟩

/-- Zones overlap: the flight must meet the conditions of all general ones; the conditions of particular zones come on top, and where they contradict, the particular zone goes before the general one and among particular ones the later (`contradicting`: its answer). [RD:2024:517 art. 36] «deberá ajustarse a las condiciones operacionales de todas las zonas geográficas de UAS generales aplicables» «las condiciones operacionales de la zona geográfica de UAS particular complementarán las establecidas por las zonas geográficas de UAS generales» «En caso de contradicción, prevalecerán las condiciones operacionales de la zona geográfica de UAS particular.» «la zona geográfica de UAS particular establecida con posterioridad en el tiempo» «salvo que en la definición de la zona geográfica de UAS particular se establezca otra cosa» -/
def zonesAllow (general particular : List Bool) (contradicting : Option Bool) : Bool := contradicting.getD (general.all id && particular.all id)

/-- Without contradiction a particular zone never frees what a general one forbids. -/
theorem particular_adds (g p : List Bool) (h : zonesAllow g p none = true) : g.all id = true := by
  simp only [zonesAllow, Option.getD_none, Bool.and_eq_true] at h
  exact h.1

/-- Silence refuses a new particular zone after six months. [RD:2024:517 art. 47] «transcurrido el cual los interesados podrán entender desestimadas sus pretensiones por silencio administrativo» -/
def zoneRefusedAfter (p : Place) (opened : Date) : Date := adminExpiry p opened (.months 6)

/-- The entry of an operator who works in the open category, or in the specific one under a declaration, ends by itself after three years unless he has reported the end of a pause and the return to activity; operators living elsewhere register there. [RD:2024:517 art. 51] «Automáticamente, por el transcurso de al menos tres años desde la inscripción» «salvo que el interesado haya comunicado» [RD:2024:517 art. 49] «ya sean personas físicas, residentes en España, o personas jurídicas que tengan su centro de actividad principal en España» «salvo que se trate de las Fuerzas y Cuerpos de Seguridad» «exceptuados de conformidad con el artículo 13, apartado 2» -/
def registrationUntil (entered : Date) : Date := civilExpiry entered (.years 3)

end SpanishLaw.Public.AirportsAndAirspace
