import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Pleasure boats, fast inflatable boats, transfer of fishing rights

Compulsory liability insurance of pleasure boats (Real Decreto 607/1999), titles to steer them (Real Decreto 875/2014), inflatable and semi-rigid boats of high speed as prohibited goods (Real Decreto-ley 16/2018), fishing licence and transfer of fishing possibilities (Ley 5/2023, which replaced the articles of Ley 3/2001 on this matter).
Port concessions are in `Public/PortConcessions.lean`, contracts of the sea in `Civil/`. Lengths are millimetres, distances nautical miles.

COVERS RD:1999:607 1-9, 12
COVERS RD:2014:875 3-6, 8-11, 13, 25, 26, 34, 35, da-3, da-5
COVERS RDL:2018:16 unico
LEFT OUT RD:2014:875 34: supply trips, mooring and moving of boats, sea trials, beach rescue
LEFT OUT RD:2014:875 11: powers of the regions over federations, notice of licences given
LEFT OUT L:2023:5 33: limits by decree to who may acquire and how much
COVERS L:2023:5 7, 8, 32, 33, 35, 40, 42, 44, da-2
LEFT OUT RD:1999:607 1: further cover agreed freely
LEFT OUT RD:1999:607 10, 11: which insurers, papers of the contract
LEFT OUT RD:2014:875 1, 2, 7, 12, 14-24, 27-33, 36-38: examinations, schools, medical tests, sanctions
LEFT OUT RD:2014:875 3: definitions beyond boat, water scooter and night
LEFT OUT RD:2014:875 da-1, da-2, da-4, da-6, da-7, da-8, da-9, da-10, dt-1: exchange and recognition of titles, adapted boats
LEFT OUT RDL:2018:16 unico: other boats than inflatables with signs of smuggling, access to the register, geographic conditions, inspection
LEFT OUT RDL:2018:16 dt-unica: applications of 2018 and provisional authorisation, until the regulation of 2021 (Real Decreto 807/2021, not covered)
LEFT OUT L:2023:5 7: foreign ships, further conditions by regulation
LEFT OUT L:2023:5 8: temporary change of the conditions, health permits
LEFT OUT L:2023:5 32: criteria of the first share-out, left to decrees
LEFT OUT L:2023:5 34, 36-39, 41, 43: joint management, closing of fisheries, exchanges
LEFT OUT L:2023:5 35, 40, 42, 44: regularisation by order, uses of the reserve, what the administration does with unused rights, measures for angling
-/

namespace SpanishLaw.Public.SeaAndPorts

open SpanishLaw.Core

/-! ## Compulsory insurance of pleasure boats -/

/-- Whether a pleasure boat must be insured. Any engine is enough; without one, more than six metres.
    [RD:1999:607 art. 2] «los objetos flotantes destinados a la navegación de recreo y deportiva propulsados a motor, incluidas las motos náuticas, así como aquellos que carezcan de motor y tengan una eslora superior a seis metros»
    [RD:1999:607 art. 3] «deberá tener asegurada la responsabilidad civil en que pueda incurrir con motivo de la navegación de sus embarcaciones o, estando las mismas atracadas»
    [RD:1999:607 art. 4] «siempre que tengan entrada o salida en un puerto español» for foreign boats. -/
def mustInsure (engine : Bool) (lengthMm : Nat) (foreign callsAtSpanishPort : Bool) : Bool :=
  (engine || decide (6000 < lengthMm)) && (!foreign || callsAtSpanishPort)

/-- A dinghy of six metres under sail needs no insurance; the same hull with an outboard motor does. -/
theorem engine_makes_the_duty : mustInsure false 6000 false false = false ∧ mustInsure true 6000 false false = true ∧ mustInsure false 6001 false false = true := by decide

/-- Who suffered harm, or by what. -/
inductive Harm where
  /-- Swimmer, crew of another boat, guest who does not pay. -/
  | thirdPerson
  | payingPassenger
  | skipper
  | policyHolderOrOwner
  | maintenanceWorker
  | insuredBoatItself
  | goodsInCustody
  /-- Harm done while the boat is ashore, under repair or carried by road. -/
  | whileAshore
  | byStolenBoat
  /-- In a race or its training: a special policy is needed. -/
  | inRace
  /-- Came aboard of his own will; the skipper had no title. `knewShown`: the insurer proves that he knew. -/
  | aboardUntitledSkipper (knewShown : Bool)
  | rescuedBoat
  | fine
  deriving DecidableEq, Repr

/-- [RD:1999:607 art. 7] «Los daños producidos al tomador del seguro, al naviero o al propietario de la embarcación identificada en la póliza o al asegurado usuario de la misma.» «La muerte o lesiones sufridas por personas transportadas que efectúen pagos para el crucero o viaje.» «La muerte o lesiones sufridas por el patrón o piloto de la embarcación.» «Los daños causados por la embarcación durante su reparación, su permanencia en tierra» «si el asegurador probase que aquéllos conocían tal circunstancia» «Los daños personales y materiales producidos por embarcaciones aseguradas que hubieran sido robadas o hurtadas.» «sin perjuicio de lo establecido en el apartado 2 del artículo 3 precedente»
    [RD:1999:607 art. 6] «Muerte o lesiones corporales de terceras personas.» -/
def Harm.covered : Harm → Bool
  | .thirdPerson => true
  | .aboardUntitledSkipper knew => !knew
  | _ => false

/-- Ceilings in pesetas, as the text gives them. [RD:1999:607 art. 8] «hasta un límite de 20.000.000 de pesetas por víctima con un límite máximo de 40.000.000 de pesetas por siniestro, y los daños materiales y las pérdidas económicas a que se refiere el artículo 6.1 de este Reglamento hasta el límite de 16.000.000 de pesetas por siniestro» -/
def personalCover (victims : List Nat) : Nat := min 40000000 ((victims.map (min 20000000)).sum)
def propertyCover (losses : Nat) : Nat := min 16000000 losses

/-- FINDING: the ceilings are still in pesetas and have not been raised since 1999: with three victims harmed beyond the ceiling the compulsory cover pays no more than with two, and leaves at least a third of the sum of their claims under the ceiling unpaid. What is above is owed by the owner himself. -/
theorem third_victim_adds_nothing : personalCover [20000000, 20000000] = 40000000 ∧ personalCover [20000000, 20000000, 20000000] = 40000000 := by decide

theorem cover_never_above (vs : List Nat) : personalCover vs ≤ 40000000 := Nat.min_le_left _ _

/-- The liability itself needs fault; an excluded harm is not paid whatever the fault. [RD:1999:607 art. 1] «mediando culpa o negligencia, causen a terceros, a puertos o instalaciones marítimas» -/
def insurerPays (fault : Finding) (h : Harm) : Option Bool := if h.covered then fault.decide true false else some false

/-- Nobody has to assess the fault to know that the skipper's own injuries are not covered. -/
theorem exclusion_needs_no_finding (f : Finding) : insurerPays f .skipper = some false := rfl

/-- Papers aboard: the receipt of the premium proves the cover; if it is not aboard, five working days to show it. Sailing uninsured is a serious infringement.
    [RD:1999:607 art. 12] «el tomador dispondrá del plazo de cinco días hábiles para justificar ante las mismas la vigencia del seguro» [RD:1999:607 art. 5] «será considerada infracción grave» -/
def showCoverBy (p : Place) (asked : Date) : Date := adminDaysExpiry p asked 5

/-- Whoever has an interest may take out the policy, not only the owner. [RD:1999:607 art. 9] «No obstante, podrá también concertar el seguro cualquier otra persona o usuario que tenga interés en el aseguramiento de la embarcación» [RD:1999:607 art. 6] «Salvo pacto en contrario, será de cuenta del asegurador el pago de las costas» -/
def insurerPaysCosts (otherwiseAgreed : Bool) : Bool := !otherwiseAgreed

/-! ## Titles -/

inductive Title where
  /-- *Capitán de yate*, *patrón de yate*, *patrón de embarcaciones de recreo*, *patrón para navegación básica*, *licencia de navegación*. -/
  | yachtMaster | yachtSkipper | boatSkipper | basicSkipper | licence
  deriving DecidableEq, Repr

inductive Drive where | motor | sail | waterScooter deriving DecidableEq, Repr

/-- A trip: distances from the coast and from the nearest port, marina or shelter in nautical miles, rounded up. -/
structure Trip where
  drive : Drive
  lengthMm : Nat
  milesFromCoast : Nat
  milesFromShelter : Nat
  /-- Between islands of one archipelago (Balearic, Canary). -/
  withinArchipelago : Bool
  /-- Between the mainland and the Balearic Islands. -/
  toBalearics : Bool
  night : Bool
  deriving DecidableEq, Repr

/-- Whether the title covers the trip. Two kinds of complementary training: `sailTraining` gives sail, `navigationTraining` gives the boat skipper the crossing to the Balearic Islands and, by the reading adopted, boats of 15 to 24 metres (the articles do not say which training gives the length; the annexes are not in the texts).
    [RD:2014:875 art. 3] «Prácticas complementarias de carácter voluntario, cuya realización y superación supone la capacidad de una persona para navegar a vela, de acuerdo con las atribuciones que le confiere su titulación.» «Prácticas complementarias de carácter voluntario, cuya realización y superación habilita a los poseedores del título de patrón de embarcaciones de recreo a navegar entre la Península Ibérica y las Islas Baleares.»
    [RD:2014:875 art. 8] «Gobierno de embarcaciones de recreo a motor de hasta 24 metros de eslora, que faculta para la navegación sin límites geográficos.» «trazada a una distancia de 150 millas náuticas» «Gobierno de embarcaciones de recreo a motor de hasta 15 metros de eslora, que faculta para navegar en la zona comprendida entre la costa y una línea paralela a la misma, trazada a 12 millas de ésta.» «que faculta para la navegación entre islas dentro del archipiélago balear y canario» «Gobierno de embarcaciones de recreo a motor, de hasta 8 metros de eslora, siempre que la embarcación no se aleje más de 5 millas en cualquier dirección de un puerto, marina o lugar de abrigo.»
    [RD:2014:875 art. 9] «Gobierno de embarcaciones de recreo a vela de hasta 24 metros de eslora, que faculta para la navegación sin límites geográficos.» «Gobierno de embarcaciones de recreo a vela de hasta 15 metros de eslora, que faculta para navegar en la zona comprendida entre la costa y una línea paralela a la misma, trazada a 12 millas de ésta.» «Gobierno de embarcaciones de recreo a motor de hasta 24 metros de eslora, que faculta para navegar entre la Península Ibérica y las Islas Baleares, incluidas las islas intermedias.» «Gobierno de embarcaciones de recreo a vela, de hasta 8 metros de eslora»
    [RD:2014:875 art. 11] «habilitan para el gobierno de motos náuticas y embarcaciones de recreo de hasta 6 metros de eslora» «que habilitarán para la realización de navegaciones diurnas siempre que no se alejen más de 2 millas náuticas en cualquier dirección de un puerto, marina o lugar de abrigo»
    Limits of a water scooter by its own design are not modelled; the engine of a boat steered with the licence must be fit for it according to its maker. -/
def Title.covers (t : Title) (sailTraining navigationTraining : Bool) (x : Trip) : Bool :=
  let maxLength : Nat := match t with
    | .yachtMaster | .yachtSkipper => 24000
    | .boatSkipper => if navigationTraining then 24000 else 15000
    | .basicSkipper => 8000
    | .licence => 6000
  let zone : Bool := match t with
    | .yachtMaster => true
    | .yachtSkipper => decide (x.milesFromCoast ≤ 150)
    | .boatSkipper => decide (x.milesFromCoast ≤ 12) || x.withinArchipelago || (navigationTraining && x.toBalearics)
    | .basicSkipper => decide (x.milesFromShelter ≤ 5)
    | .licence => decide (x.milesFromShelter ≤ 2) && !x.night
  match x.drive with
  | .waterScooter => if t = .licence then zone else true
  | .motor => decide (x.lengthMm ≤ maxLength) && zone
  | .sail => decide (x.lengthMm ≤ maxLength) && zone && (sailTraining || t = .licence)

/-- The higher of the two yacht titles covers all that the lower one does. -/
theorem master_covers_skipper (s n : Bool) (x : Trip) (h : Title.yachtSkipper.covers s n x = true) : Title.yachtMaster.covers s n x = true := by
  unfold Title.covers at *
  cases hd : x.drive <;> simp_all

/-- FINDING: the steps are not nested. The licence covers sail from the start, the higher basic title only after further training: the holder of the licence may sail a dinghy of six metres, one who passed the basic examination alone may not by his title, although lower titles lapse when a higher one is obtained (whether the licence lapses with them is not said: article 6 names it beside the titles). It matters at 16 and 17 years and outside sport use, where the freedom of article 10 does not help.
    [RD:2014:875 art. 26] «sin perjuicio de que una vez en posesión de cualquiera de ellos los de inferior rango queden anulados»
    Rests on the reading that the licence, for "boats" without limit, includes sail; the text does not name the drive. -/
theorem higher_title_loses_sail :
    let dinghy : Trip := ⟨.sail, 6000, 1, 1, false, false, false⟩
    Title.licence.covers false false dinghy = true ∧ Title.basicSkipper.covers false false dinghy = false ∧ Title.basicSkipper.covers true false dinghy = true := by decide

/-- To the Balearic Islands: the boat skipper needs the navigation training, sail training does not help. -/
theorem balearic_crossing :
    let crossing : Trip := ⟨.motor, 12000, 45, 45, false, true, false⟩
    Title.boatSkipper.covers true false crossing = false ∧ Title.boatSkipper.covers false true crossing = true ∧ Title.yachtSkipper.covers false false crossing = true := by decide

/-- Boat or craft steered without any title, as in force since 1 October 2026: from 18 years, by day, within two miles of the starting point; never a water scooter. Official competitions and their preparation are free of age and title.
    [RD:2014:875 art. 10] «Para el uso privado de embarcaciones de recreo a motor de hasta 5 metros de eslora y con una potencia nominal máxima de 15 CV, sin dispositivo reductor de potencia.» «Para el uso deportivo de embarcaciones de vela hasta 6 metros de eslora.» «Para el manejo de artefactos flotantes o de playa.» «Se exceptúan de este régimen las motos náuticas.» «Es requisito necesario haber cumplido 18 años, sin que le sea de aplicación lo dispuesto en el artículo 13.2.» «No será necesario cumplir con los requisitos de edad ni de titulación regulados en este título para la preparación y participación en competiciones marítimo-deportivas oficiales.» -/
inductive Craft where
  | motorBoat (lengthMm horsepower : Nat) (privateUse powerLimiter : Bool)
  | sailBoat (lengthMm : Nat) (sportUse : Bool)
  /-- Canoe, kayak, pedal boat, sailboard. -/
  | beachCraft
  | waterScooter
  deriving DecidableEq, Repr

def Craft.small : Craft → Bool
  | .motorBoat l hp priv lim => decide (l ≤ 5000) && decide (hp ≤ 15) && priv && !lim
  | .sailBoat l sport => decide (l ≤ 6000) && sport
  | .beachCraft => true
  | .waterScooter => false

def freeOfTitle (c : Craft) (age miles : Nat) (night officialCompetition : Bool) : Bool :=
  officialCompetition || (c.small && decide (18 ≤ age) && decide (miles ≤ 2) && !night)

/-- Youngest age for a title or the licence: 18, but 16 with written consent of the parents for the licence and the basic title. [RD:2014:875 art. 13] «Sin perjuicio de lo dispuesto en el apartado anterior, los menores de edad que hayan cumplido 16 años en el momento de la realización de las pruebas podrán obtener la licencia de navegación y el título de patrón para navegación básica, siempre que acrediten, mediante su presentación por escrito, el consentimiento de sus padres o tutores» -/
def mayObtain (t : Title) (age : Nat) (parentsConsent : Bool) : Bool :=
  decide (18 ≤ age) || (decide (16 ≤ age) && parentsConsent && (t = .licence || t = .basicSkipper))

/-- FINDING: since 1 October 2026 a child under sixteen can lawfully steer nothing by the letter, not even a canoe or a dinghy near the beach, unless in an official competition or its preparation: the freedom from titles now asks for 18 years, and no title or licence can be had before 16. The text makes no exception for beach craft without engine. Rests on the reading that such craft, of 2.5 metres of hull or more, need a title but for article 10, which frees them expressly. -/
theorem no_canoe_before_sixteen (age miles : Nat) (night : Bool) (c : Craft) (t : Title) (consent : Bool) (h : age < 16) :
    freeOfTitle c age miles night false = false ∧ mayObtain t age consent = false := by
  constructor
  · simp [freeOfTitle, show ¬ 18 ≤ age by omega]
  · simp [mayObtain, show ¬ 18 ≤ age by omega, show ¬ 16 ≤ age by omega]

/-- The title does not lapse; its card holds ten years, five for one who has turned 70 when he applies.
    [RD:2014:875 art. 26] «Los títulos regulados en este real decreto no están sujetos a caducidad» «Las tarjetas tendrán un periodo de validez de 10 años» «cuando los solicitantes hayan cumplido la edad de 70 años, la renovación de la tarjeta deberá solicitarse cada 5 años» -/
def cardUntil (issued : Date) (ageAtIssue : Nat) : Date := civilExpiry issued (.years (if 70 ≤ ageAtIssue then 5 else 10))

/-- With a stamped copy of the application aboard one may steer for three months, in Spanish territorial waters only. [RD:2014:875 art. 25] «limitando la navegación a las aguas territoriales españolas» «durante un período máximo de 3 meses contados a partir de la fecha de presentación de la solicitud» -/
def provisionalUntil (applied : Date) : Date := civilExpiry applied (.months 3)

/-- Which title must be held before: the yacht titles need the one directly below, the others are open. [RD:2014:875 art. 6] «Sin embargo para la obtención de los títulos de patrón de yate y capitán de yate será necesario estar en posesión del título inmediatamente inferior.» «deberán llevar a bordo dichos documentos siempre que se hagan a la mar» -/
def Title.neededBefore : Title → Option Title
  | .yachtMaster => some .yachtSkipper
  | .yachtSkipper => some .boatSkipper
  | _ => none

/-- A deck officer of the merchant or fishing fleet steers pleasure boats with his professional card aboard, within what it allows. [RD:2014:875 art. 5] «Para ejercer el gobierno de las embarcaciones será necesario llevar a bordo su tarjeta profesional en vigor.» -/
def professionalMaySteer (deckOfficer cardAboard withinPowers : Bool) : Bool := deckOfficer && cardAboard && withinPowers

/-- Work for others with a pleasure title: only with the extra qualification, safety course and complementary powers; paying trips for at most six passengers, only yacht titles, within five miles of the port or beach of departure, and never more than the boat was built for.
    [RD:2014:875 art. 34] «Los poseedores de los títulos de capitán de yate y patrón de yate podrán igualmente patronear embarcaciones de recreo transportando hasta 6 pasajeros para la realización de excursiones turísticas y la práctica de pesca de recreo» «hasta una distancia máxima de cinco millas» [RD:2014:875 art. 35] «No se podrá trasladar un número de pasajeros o un volumen de carga mayor de aquel para el que estuviesen diseñadas las embarcaciones, sin que, en ningún caso, el número de pasajeros pueda ser superior a 6 personas» [RD:2014:875 art. 4] «En ningún caso los títulos regulados en este real decreto habilitan para el gobierno de buques de recreo» -/
def touristTripAllowed (t : Title) (extraQualification : Bool) (passengers builtFor miles : Nat) : Bool :=
  (t = .yachtMaster || t = .yachtSkipper) && extraQualification && decide (passengers ≤ 6) && decide (passengers ≤ builtFor) && decide (miles ≤ 5)

theorem boat_skipper_no_tourists (q : Bool) (p b m : Nat) : touristTripAllowed .boatSkipper q p b m = false := by simp [touristTripAllowed]

/-- Hire of a Spanish boat without crew: a title in force of the country of nationality or residence, in the European Economic Area or on the list of annex IX. One who holds a professional title may hire as well, within what it allows: `professionalMaySteer`.
    [RD:2014:875 art. da-3] «el cual, deberá estar expedido por el país de su nacionalidad o el de su residencia y siempre que éstos pertenezca al espacio económico europeo o estén recogidos en el anexo IX de este real decreto» «a ciudadanos en posesión de un título profesional en vigor expedido por un país firmante del Convenio STCW» -/
def mayHire (titleInForce issuedByNationalityOrResidence countryAccepted : Bool) : Bool := titleInForce && issuedByNationalityOrResidence && countryAccepted

/-- Law that says which title is needed on a boat under a foreign flag in Spanish waters: that of the skipper's nationality if it is also the flag, otherwise that of his residence (failing that, of his nationality). [RD:2014:875 art. da-5] «la titulación será aquella requerida por la legislación del país de residencia del patrón o en su defecto, la de su nacionalidad» -/
def titleLaw {Country : Type} [DecidableEq Country] (flag nationality : Country) (residence : Option Country) : Country :=
  if flag = nationality then nationality else residence.getD nationality

/-! ## Fast inflatable and semi-rigid boats -/

inductive Use where
  | defence | foreignState | police | otherPublicBody | tender
  | rescue | inlandWaters | businessSportResearch | privatePleasure
  | none
  deriving DecidableEq, Repr

/-- Uses that need the operator and the boat in the special register first. [RDL:2018:16 art. unico] «En los supuestos previstos en las letras f), g), h) e i) anteriores la exclusión de la calificación como género prohibido requerirá como condición previa la inscripción del operador en el Registro Especial de Operadores de Embarcaciones Neumáticas y Semirrígidas de Alta Velocidad y la autorización de uso e inscripción en el mismo Registro de cada una de las embarcaciones» -/
def Use.needsRegister : Use → Bool
  | .rescue | .inlandWaters | .businessSportResearch | .privatePleasure => true
  | _ => false

/-- Uses for which the text asks that they be real and exclusive; boats of the armed forces, the police, other public bodies and foreign States are out by what they are.
    [RDL:2018:16 art. unico] «que se encuentren efectiva y exclusivamente afectas al servicio de una embarcación principal» «la afectación a los usos previstos en las letras f), g), h) e i) habrá, en todo caso, ser efectiva y exclusiva en relación con uno o varios de dichos usos» -/
def Use.mustBeExclusive (u : Use) : Bool := u = .tender || u.needsRegister

structure InflatableBoat where
  lengthMm : Nat
  /-- Sum of all engines, kilowatts. -/
  powerKw : Nat
  use : Use
  /-- The use is real and exclusive (asked only of tenders and of the uses that need the register). -/
  exclusiveUse : Bool
  /-- Asked only of private pleasure: rules on safety, technique and marketing met. -/
  pleasureRulesMet : Bool
  operatorRegistered : Bool
  boatAuthorised : Bool
  /-- The conditions of that authorisation have been broken. -/
  conditionsBroken : Bool
  /-- Signs of smuggling: no registration, false bottoms, changed hull, no lights, flight from control; open to counter-proof. -/
  smugglingSigns : Finding
  deriving DecidableEq, Repr

/-- [RDL:2018:16 art. unico] «sea menor o igual a 8 metros de eslora total, que dispongan de una potencia máxima, independientemente del número de motores, igual o superior a 150 kilovatios» «sea mayor de 8 metros de eslora total» -/
def InflatableBoat.fast (b : InflatableBoat) : Bool := decide (8000 < b.lengthMm) || decide (150 ≤ b.powerKw)

/-- Whether the boat is a prohibited good, so that keeping, making, repairing, trading or sailing it is smuggling law.
    [RDL:2018:16 art. unico] «Tendrán la consideración de género prohibido» «cuando se acredite la existencia de elementos o indicios racionales que pongan de manifiesto la intención de utilizarlas para cometer o para facilitar la comisión de un acto de contrabando» «Salvo prueba en contrario, se considerarán elementos o indicios racionales» «La calificación como género prohibido no alcanzará a las siguientes embarcaciones neumáticas y semirrígidas» «ser efectiva y exclusiva en relación con uno o varios de dichos usos» «se extenderá a la fabricación, reparación, reforma, circulación, tenencia o comercio de las embarcaciones citadas»
    [RDL:2018:16 art. unico] «Las de recreo destinadas a uso privado que cumplan los requisitos reglamentariamente establecidos en materia de seguridad, técnicos y de comercialización.» «El incumplimiento de las condiciones de la autorización de uso e inscripción determinará la calificación de la embarcación como género prohibido»
    Exempt uses take a fast boat out of the class; for the slower ones only the signs count. The entry of the operator is asked of all the registered uses, the authorisation only of the fast boats: «cada una de las embarcaciones en que concurra alguna de las circunstancias previstas en el apartado 1, letra a)». -/
def InflatableBoat.prohibited (b : InflatableBoat) : Option Bool :=
  let exempt := b.use ≠ .none && (b.exclusiveUse || !b.use.mustBeExclusive) && (b.use ≠ .privatePleasure || b.pleasureRulesMet) &&
    (!b.use.needsRegister || (b.operatorRegistered && (b.boatAuthorised || !b.fast)))
  if b.use.needsRegister && b.boatAuthorised && b.conditionsBroken then some true else if exempt then some false else if b.fast then some true else b.smugglingSigns.decide true false

/-- A family boat of 8.5 metres with a small engine is a prohibited good until its owner and the boat are in the register, whatever its papers at sea say; at 7.9 metres with 100 kW it is not. -/
theorem family_boat :
    let boat : InflatableBoat := ⟨8500, 80, .privatePleasure, true, true, false, false, false, .denied⟩
    boat.prohibited = some true ∧ { boat with operatorRegistered := true, boatAuthorised := true }.prohibited = some false ∧
    { boat with operatorRegistered := true, boatAuthorised := true, conditionsBroken := true }.prohibited = some true ∧ { boat with lengthMm := 7900, powerKw := 100 }.prohibited = some false := by decide

/-- For a fast boat without exempt use the owner's innocence does not matter. -/
theorem fast_boat_no_intent_needed (l k : Nat) (e r o a b : Bool) (s : Finding) (h : 8000 < l ∨ 150 ≤ k) :
    (InflatableBoat.mk l k .none e r o a b s).prohibited = some true := by
  simp [InflatableBoat.prohibited, InflatableBoat.fast, Use.needsRegister]
  intro h1 h2
  omega

/-- Sale or loan of a fast boat: only for a listed use, and the buyer shows the seller his entry and the authorisation where the use needs them. The same holds for a judicial sale. [RDL:2018:16 art. unico] «cualquiera que sea el título por el que se realicen o el procedimiento judicial o administrativo como consecuencia del cual se produzcan» «acrediten ante los transmitentes o cedentes que se encuentran debidamente inscritos» -/
def mayTransfer (use : Use) (buyerShowsEntry : Bool) : Bool := use ≠ .none && (!use.needsRegister || buyerShowsEntry)

/-! ## Fishing licence and fishing possibilities -/

/-- What every ship under the Spanish flag needs to fish; necessary, not enough: a special census, shares in a divided fishery or a permit for distant waters may be asked besides. [L:2023:5 art. 7] «En concreto, podrá exigirse pertenecer a censos específicos, disponer de posibilidades de pesca» [L:2023:5 art. 7] «Disponer de una licencia de pesca.» «Estar en situación de alta en el Registro General de la Flota Pesquera.» «Pertenecer a un censo por caladero y modalidad.» -/
def meetsBasicConditions (licence inRegister inCensus : Bool) : Bool := licence && inRegister && inCensus

/-- The licence goes with the ship, never alone; four years, renewed by itself. [L:2023:5 art. 8] «La licencia es inherente al buque o almadraba y no es posible su transmisión de forma separada a los mismos.» «La licencia tendrá una vigencia de 4 años, salvo que en la misma se indique expresamente otra cosa, y su renovación será automática, siempre que no hayan cambiado las características del buque» -/
def licenceUntil (issued : Date) (otherTerm : Option Date) : Date := otherTerm.getD (civilExpiry issued (.years 4))

inductive Duration where | temporary | definitive deriving DecidableEq, Repr

structure QuotaTransfer where
  duration : Duration
  /-- Possibilities given to the single ship, not to a group. -/
  individual : Bool
  authorised : Bool
  /-- Express consent of the owner of the ship, who need not be the shipowner who runs it (*armador*). -/
  ownerConsents : Bool
  /-- Certificate of charges from the register of movables sent in. -/
  chargesCertificate : Bool
  /-- A pledge exists; the pledgee has allowed the transfer. -/
  pledged : Bool
  pledgeeAllows : Bool
  deriving DecidableEq, Repr

/-- Whether a voluntary transfer of fishing possibilities works.
    [L:2023:5 art. 33] «En caso de asignación individual de posibilidades de pesca a buques o almadrabas, éstas, previa autorización del Ministerio de Agricultura, Pesca y Alimentación, se podrán transmitir total o parcialmente, con carácter temporal o con carácter definitivo. No cabe la transmisión definitiva de posibilidades de pesca asignadas por grupos de buques.» «En el caso de las transmisiones definitivas requerirá el consentimiento expreso de la persona propietaria del buque.» «el adquirente deberá comunicar por medios electrónicos a la Secretaría General de Pesca certificación de cargas de las posibilidades de pesca emitida por el Registro de Bienes Muebles y, en su caso, autorización del acreedor pignoraticio» «sin perjuicio de su concreción mediante orden» «Ningún negocio jurídico podrá alterar, limitar o excluir el régimen de transmisión»
    Temporary transfer of what a group holds: the text allows transfers for individual shares and denies only the definitive one for groups; no answer. -/
def QuotaTransfer.works (t : QuotaTransfer) : Option Bool :=
  match t.duration, t.individual with
  | .definitive, true => some (t.authorised && t.ownerConsents && t.chargesCertificate && (!t.pledged || t.pledgeeAllows))
  | .definitive, false => some false
  | .temporary, true => some t.authorised
  | .temporary, false => if t.authorised then none else some false

/-- Without authorisation nothing passes. -/
theorem no_authorisation_no_transfer (t : QuotaTransfer) (h : t.authorised = false) : t.works = some false := by
  unfold QuotaTransfer.works
  split <;> simp [h]

/-- Silence refuses, for transfers as for all procedures of the act. [L:2023:5 art. da-2] «legitima a la persona interesada para entenderla desestimada por silencio administrativo negativo» -/
def silenceGrants : Bool := false

/-- Last day of a temporary transfer: end of the calendar year, or of the season fixed when the shares were given. [L:2023:5 art. 33] «Estas transmisiones surtirán efectos hasta la finalización del año natural o la campaña anual que se estableciera al hacer la asignación de las posibilidades de pesca.» -/
def temporaryUntil (day : Date) (seasonEnd : Option Date) : Date := seasonEnd.getD ⟨day.year, 12, 31⟩

/-- When a pledge on fishing possibilities has effect: from the communication by the creditor. The debtor must tell the ministry before, and nothing more is needed from it.
    [L:2023:5 art. 33] «La pignoración de las posibilidades de pesca requerirá exclusivamente la comunicación previa por parte del armador a la Secretaría General de Pesca.» «No surtirá efecto la prenda constituida sobre las posibilidades de pesca hasta su comunicación por el acreedor pignoraticio a la Secretaría General de Pesca por medios electrónicos.» -/
def pledgeEffectiveFrom (constituted : Date) (toldByDebtor toldByCreditor : Option Date) : Option Date :=
  match toldByDebtor, toldByCreditor with
  | some d, some c => if d ≤ constituted then some (if constituted ≤ c then c else constituted) else none
  | _, _ => none

/-- FINDING: the act wants two messages on the same pledge from two persons, and gives a consequence only to the lack of the creditor's. A creditor who trusts in the message of the shipowner has a pledge without effect. What follows if only the shipowner forgot his is not said; `pledgeEffectiveFrom` treats his message as required. -/
theorem creditor_must_tell_himself (c d : Date) : pledgeEffectiveFrom c (some d) none = none := rfl

/-- The buyer at a forced sale must himself meet the conditions of the fishery. [L:2023:5 art. 33] «sólo se autorizará por el Ministerio de Agricultura, Pesca y Alimentación cuando el adjudicatario acredite que cumple con todos los requisitos fijados en la normativa para poder acceder a la actividad pesquera» -/
def forcedSaleAuthorised (buyerQualified : Bool) : Bool := buyerQualified

/-- Loss of unused possibilities: not used in two whole consecutive periods, without a justified case; only for a time if the ship fishes abroad with leave. The least share that counts as use is left to a decree.
    [L:2023:5 art. 42] «durante dos periodos de gestión completos y consecutivos» «conllevará que dichas posibilidades pasen a disposición de la Administración de modo definitivo» «Se exceptúa lo anterior, de manera que las posibilidades pasarán a disposición de la Administración de modo temporal» -/
inductive UnusedOutcome where | kept | takenForATime | lost deriving DecidableEq, Repr

def unusedOutcome (consecutivePeriodsUnused : Nat) (justified fishingAbroad : Bool) : UnusedOutcome :=
  if consecutivePeriodsUnused < 2 || justified then .kept else if fishingAbroad then .takenForATime else .lost

/-- Using them every second period keeps them for ever. -/
theorem one_period_never_loses (j a : Bool) : unusedOutcome 1 j a = .kept := by cases j <;> cases a <;> decide

/-- Reserve kept back before the share-out: 5 %, exceptionally 10 %. [L:2023:5 art. 40] «hasta el 5 % de las posibilidades a repartir en la respectiva pesquería, si bien de forma excepcional podrán alcanzar el 10 %» -/
def largestReserve (total : Nat) (exceptional : Bool) : Nat := total * (if exceptional then 10 else 5) / 100

/-- Share of a ship in a year, from its quota in basis points. [L:2023:5 art. 32] «aplicar la cuota o porcentaje correspondiente a cada buque o grupo de buques al total de posibilidades de pesca disponibles» «sin perjuicio de las limitaciones y prohibiciones que en la misma se prevean» -/
def shipShare (total reserve : Nat) (quota : BasisPoints) : Nat := applyBpsFloor (total - reserve) quota

theorem reserve_lowers_share (t r s : Nat) (q : BasisPoints) (h : r ≤ s) : shipShare t s q ≤ shipShare t r q :=
  applyBpsFloor_mono_amount q (by omega)

/-- When all is fished the ship stops; shipowner, skipper and the joint body answer jointly, and the excess is taken from the next year, raised by the coefficients of the European rules. When the fishery is closed the ship stops although it has a share left. [L:2023:5 art. 35] «los buques deberán cesar la actividad en el momento en el que hayan consumido la totalidad de las posibilidades de pesca asignadas, salvo que por orden» «Asimismo, en ambos casos deberán abandonar su actividad cuando se acuerde el cierre de pesquería» «recae bajo la responsabilidad solidaria del armador, el patrón, y, en su caso, la entidad de gestión conjunta» «conllevará la deducción de dicho exceso de las posibilidades que se asignen en el ejercicio siguiente» -/
def mustStop (caught share : Nat) (regularisationSystem fisheryClosed : Bool) : Bool := fisheryClosed || (decide (share ≤ caught) && !regularisationSystem)

/-- Angling at sea: licence of a coastal region, which holds in the waters of the other regions of the same fishing ground; for species under a plan also a special authorisation of the ministry; species on the list of the decree not at all. [L:2023:5 art. 44] «tendrá validez para operar tanto en aguas exteriores como en las aguas interiores del resto de comunidades autónomas del mismo caladero» «será necesaria, además de la licencia, una autorización especial del Ministerio» «Se establecerá por Real Decreto una lista de especies prohibidas a la pesca recreativa.» The protective measures for professional fishing hold for anglers too, «salvo que la normativa específica disponga otra cosa». -/
def anglingAllowed (licence sameGround speciesForbidden speciesUnderPlan specialAuthorisation : Bool) : Bool := licence && sameGround && !speciesForbidden && (!speciesUnderPlan || specialAuthorisation)

end SpanishLaw.Public.SeaAndPorts
