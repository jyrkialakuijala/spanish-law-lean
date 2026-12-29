import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Land beside state railways: zones, building line, leave, fines

Ley 38/2015, for the lines of the general interest network (*Red Ferroviaria de Interés General*). Distances in metres.

COVERS L:2015:38 12-18, 107-109, 114
LEFT OUT L:2015:38 12: stretches with rules of their own under article 8.9
LEFT OUT L:2015:38 13: stations, bridges and tunnels, smaller zones by regulation
LEFT OUT L:2015:38 14: tunnels
LEFT OUT L:2015:38 15: smaller distances by regulation, noise zones, wide earthworks where the line is moved out to the edge of the public domain
LEFT OUT L:2015:38 16: costs and guarantees of the application, town planning on several levels
LEFT OUT L:2015:38 109: infringements in rail transport, benefit from the infringement, loss of licences, staff
LEFT OUT L:2015:38 114: other infringements of the railway act
LEFT OUT L:2015:38 106-108: all other infringements, among them those of carriers and staff
COVERS L:2022:26 dt-3
-/

namespace SpanishLaw.Public.RailwayProtection

open SpanishLaw.Core

/-- What the town plan says of the land. -/
inductive Land where
  /-- Urban, or marked for development with its sector or programme fixed. -/
  | town
  | country
  /-- Country land that became land for development after 21 December 2022. -/
  | formerCountry
  deriving DecidableEq, Repr

/-- Eight metres, five in town; formerly country land keeps the eight unless the administrator has reduced it; never below two.
    [L:2015:38 art. 13] «una franja de terreno de ocho metros a cada lado de la plataforma, medida en horizontal y perpendicularmente al eje de la misma, desde la arista exterior de la explanación» «la distancia establecida en el apartado anterior para la zona de dominio público será de cinco metros» «sin que, en ningún caso, la zona de dominio público pueda ser inferior a dos metros» «la Zona de Dominio Público se mantendrá en los ocho metros desde la arista exterior de la explanación, salvo que los administradores de infraestructuras ferroviarias utilicen el procedimiento previsto en este apartado para determinar esta reducción»
    [L:2022:26 art. dt-3] «se entenderá referido a aquellos suelos que cambien de clasificación en el sentido indicado en tales artículos tras la entrada en vigor de la presente ley» -/
def publicDomain (l : Land) (reduced : Option Nat) : Nat :=
  match l, reduced with
  | .country, _ => 8
  | _, some m => max 2 m
  | .town, none => 5
  | .formerCountry, none => 8

/-- Outer edge of the zone of protection. The text keeps no older width for reclassified land here, unlike for the other two lines.
    [L:2015:38 art. 14] «por dos líneas paralelas situadas a 70 metros de las aristas exteriores de la explanación» «la distancia establecida en el apartado anterior para la protección de la infraestructura ferroviaria será de veinte metros, contados en todos los casos desde las aristas exteriores de la explanación» -/
def protectionZone : Land → Nat
  | .country => 70
  | _ => 20

/-- Building line, from the nearest outer edge of the track platform. `fixed`: another line set by the administrator for a long stretch, or a shorter distance for a single place at the request of the person concerned, there only for reasons of general interest; with the reports the act asks for.
    [L:2015:38 art. 15] «La línea límite de edificación se sitúa a cincuenta metros de la arista exterior más próxima de la plataforma, medidos horizontalmente a partir de la mencionada arista.» «la línea límite de la edificación se sitúa a veinte metros de la arista más próxima a la plataforma» «la línea límite de edificación se mantendrá en los cincuenta metros desde la arista exterior más próxima a la plataforma salvo que los administradores de infraestructuras ferroviarias utilicen el procedimiento previsto en el apartado tercero de este artículo» «podrán, por razones geográficas o socioeconómicas, fijar una línea límite de edificación diferente a la establecida con carácter general» «Esta reducción no afectará a puntos concretos, sino que será de aplicación a lo largo de tramos completos y de longitud significativa.» «justificadamente exista una razón de interés general para ello» «podrán establecer la línea límite de edificación a una distancia inferior a las señaladas en el apartado 2 de este artículo, a solicitud del interesado» «siempre y cuando se cuente con el informe favorable de la administración competente en materia de urbanismo y no cause perjuicio a la seguridad, regularidad, conservación y libre tránsito del ferrocarril» -/
def buildingLine (l : Land) (fixed : Option Nat) : Nat :=
  match fixed with
  | some m => m
  | none => match l with
    | .town => 20
    | _ => 50

/-- FINDING: on country land reclassified after December 2022 the building line stays at fifty metres while the zone of protection shrinks to twenty: between the two nothing may be built although the land is outside the zone for which leave is needed. The zone is measured from the edge of the earthworks and the line from the edge of the platform, `slope` metres nearer to the track: the strip is there wherever the slope is less than thirty metres wide. -/
theorem line_outside_the_zone (slope : Nat) :
    slope + protectionZone .formerCountry < buildingLine .formerCountry none ↔ slope < 30 := by
  simp only [protectionZone, buildingLine]; omega

/-- On country land the line always lies inside the zone, in town at its edge or inside it. -/
theorem line_inside_the_zone (slope : Nat) :
    buildingLine .country none < slope + protectionZone .country ∧ buildingLine .town none ≤ slope + protectionZone .town := by
  simp only [protectionZone, buildingLine]; omega

/-! ## Building -/

inductive Work where
  /-- Reconstruction too. -/
  | newBuildingOrExtension
  /-- Indispensable to keep up a building that stood when the act came into force. -/
  | indispensableMaintenance
  | fenceOrRetainingWallForSafety
  | interchangeTerminal
  | railwayServiceFacility
  /-- A provisional or dismountable building that needs no foundation, or any dismountable installation. -/
  | withoutFoundation
  deriving DecidableEq, Repr

/-- Is the work barred by the building line? It does not exist over tunnels and covered lines. Exceptionally a gap on consolidated town land can be built up in line with its neighbours, after a proceeding to reduce the line (then `fixed` above).
    [L:2015:38 art. 15] «desde la cual hasta la línea ferroviaria queda prohibido cualquier tipo de obra de construcción, reconstrucción o ampliación de edificaciones existentes a excepción de las que resultaren imprescindibles para la conservación y mantenimiento de las edificaciones existentes en el momento de la entrada en vigor de esta ley y ello sin perjuicio de la salvedad establecida en el apartado 4 siguiente» «En los túneles y en las líneas férreas soterradas o cubiertas con losas.» «Cuando la obra a ejecutar sea un vallado o cerramiento o un muro de contención o de sostenimiento de desmontes y terraplenes que redunden en beneficio de la seguridad para el ferrocarril.» «que configuren un núcleo de intercambio modal de transporte» «A las edificaciones provisionales o desmontables que no requieran ningún tipo de cimentación o a las instalaciones desmontables.» «en parcelas o solares clasificados como suelo urbano consolidado, siempre que respeten, en todo caso, las condiciones de alineación de los edificios colindantes» -/
def barredByLine (line metresFromPlatform : Nat) (coveredLine : Bool) (w : Work) : Bool :=
  !coveredLine && decide (metresFromPlatform < line) && decide (w = .newBuildingOrExtension)

/-- Consent of the infrastructure administrator, besides other permits: any work, change of use, felling or planting in the two zones. Crops in the zone of protection need none, but stubble may never be burnt there.
    [L:2015:38 art. 16] «Para ejecutar, en las zonas de dominio público y de protección de la infraestructura ferroviaria, cualquier tipo de obras o instalaciones fijas o provisionales, cambiar el destino de las mismas o el tipo de actividad que se puede realizar en ellas y plantar o talar árboles, se requerirá la previa autorización del administrador de infraestructuras ferroviarias» «Lo dispuesto en este apartado se entiende sin perjuicio de las competencias de otras administraciones públicas.» «Podrán realizarse cultivos agrícolas en la zona de protección, sin necesidad de autorización previa, siempre que se garantice la correcta evacuación de las aguas de riego y no se causen perjuicios a la explanación, quedando prohibida la quema de rastrojos.» «sin perjuicio de los demás permisos o autorizaciones que pudieran resultar necesarios en función de la normativa aplicable» -/
def consentNeeded (l : Land) (reduced : Option Nat) (metres : Nat) (harmlessCrops : Bool) : Bool :=
  decide (metres < max (protectionZone l) (publicDomain l reduced)) && !(harmlessCrops && decide (publicDomain l reduced ≤ metres))

inductive DomainReason where
  | railwayService | serviceOfGeneralInterest
  /-- Crossing above or below by a private work, for duly justified reasons. -/
  | justifiedPrivateCrossing
  /-- Improvement of the town's fabric on town land. -/
  | integrationWorksInTown
  | otherPrivate
  deriving DecidableEq, Repr

/-- On the public domain itself, and always with consent and without danger to the traffic.
    [L:2015:38 art. 16] «No obstante lo anterior, sólo podrán realizarse obras o instalaciones en la zona de dominio público, previa autorización del administrador de infraestructuras ferroviarias, cuando sean necesarias para la prestación del servicio ferroviario o bien cuando la prestación de un servicio de interés general así lo requiera. Excepcionalmente y por causas debidamente justificadas, podrá autorizarse el cruce de la zona de dominio público, tanto aéreo como subterráneo, por obras e instalaciones de interés privado.» «obras de urbanización que mejoren la integración del ferrocarril en dichos suelos» «En ningún caso se autorizarán obras o instalaciones que puedan afectar a la seguridad de la circulación ferroviaria, perjudiquen la infraestructura ferroviaria o impidan su adecuada explotación.» -/
def domainWorkPossible (l : Land) (r : DomainReason) (harmsRailway : Bool) : Bool :=
  !harmsRailway && match r with
    | .otherPrivate => false
    | .integrationWorksInTown => !(l == .country)
    | _ => true

/-- Works on an existing building in the zones: repair and improvement, no more volume, the added value does not count in an expropriation. [L:2015:38 art. 16] «podrán realizarse, exclusivamente, obras de reparación y mejora, siempre que no supongan aumento de volumen de la construcción y sin que el incremento de valor que aquéllas comporten puedan ser tenidas en cuenta a efectos expropiatorios» -/
def oldBuildingWorkPossible (moreVolume consent : Bool) : Bool := !moreVolume && consent

/-- Grounds of a refusal in the zone of protection. [L:2015:38 art. 16] «La denegación de la autorización deberá fundarse en las previsiones de los planes o proyectos de ampliación o variación de la línea ferroviaria en los diez años posteriores al acuerdo, o en razones de seguridad del tráfico ferroviario» -/
def refusalLawful (plannedWithinYears : Option Nat) (safety harmsStructure : Bool) : Bool :=
  safety || harmsStructure || (match plannedWithinYears with | some y => decide (y ≤ 10) | none => false)

theorem distances_examples :
    barredByLine (buildingLine .town none) 19 false .newBuildingOrExtension = true ∧
    barredByLine (buildingLine .town none) 20 false .newBuildingOrExtension = false ∧
    barredByLine (buildingLine .country none) 49 false .withoutFoundation = false ∧
    consentNeeded .country none 60 false = true ∧ consentNeeded .country none 60 true = false ∧
    consentNeeded .country none 5 true = true ∧ consentNeeded .town none 20 false = false := by decide

/-- If a place needs consent, so does every place nearer to the line, for the same kind of work. -/
theorem consent_antitone (l : Land) (r : Option Nat) (a b : Nat) (c : Bool) (h : a ≤ b)
    (hb : consentNeeded l r b c = true) : consentNeeded l r a c = true := by
  simp only [consentNeeded, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hb ⊢
  refine ⟨by omega, ?_⟩
  rcases hb.2 with e | e
  · exact Or.inl e
  · exact Or.inr (by omega)

/-! ## Works without leave -/

inductive Grade where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Building without leave in the zones: very serious if it touches the safety of the traffic, else serious. [L:2015:38 art. 106] «sin contar con la preceptiva autorización o incumpliendo las prescripciones impuestas en las autorizaciones otorgadas, cuando afecten a la seguridad del tráfico ferroviario» [L:2015:38 art. 107] «sin contar con la preceptiva autorización o incumpliendo las prescripciones impuestas en las autorizaciones otorgadas, cuando no constituyan infracción muy grave» -/
def unauthorisedWork (safetyAffected : Bool) : Grade := if safetyAffected then .verySerious else .serious

/-- One step lower, if the circumstances call for it and the decision gives the reasons; when they do is a judgment of the authority.
    [L:2015:38 art. 107] «cuando por su naturaleza, ocasión o circunstancia no deban ser calificadas como muy graves, habiéndose de justificar la existencia de dichas circunstancias en la resolución correspondiente» [L:2015:38 art. 108] «las conductas tipificadas en el artículo anterior cuando en atención a las circunstancias concurrentes no deban ser calificadas como infracciones muy graves o graves, habiéndose de justificar la existencia de dichas circunstancias en la resolución correspondiente» -/
def gradeInDecision (safetyAffected milderCircumstances reasonsGiven : Bool) : Grade :=
  match unauthorisedWork safetyAffected, milderCircumstances && reasonsGiven with
  | .verySerious, true => .serious
  | .serious, true => .minor
  | g, _ => g

theorem no_reasons_no_lower_grade (s m : Bool) : gradeInDecision s m false = unauthorisedWork s := by cases s <;> cases m <;> rfl

/-- [L:2015:38 art. 109] «Las muy graves con multa de 38.001 hasta 380.000 euros.» «Las graves con multa de 7.501 hasta 38.000 euros.» «Las leves con multa de hasta 7.500 euros.» «podrá llevar aparejada la obligación de su demolición y la reposición de la situación a su estado originario, siendo de cuenta del infractor el coste de la demolición o reposición» -/
def Grade.fine : Grade → NatCents × NatCents
  | .minor => (0, euros 7500)
  | .serious => (euros 7501, euros 38000)
  | .verySerious => (euros 38001, euros 380000)

/-- Thirty per cent off for payment before thirty days have passed since the notice that the proceeding was opened; paying accepts the facts, but the appeals stay open. In cents, for a whole number of euros.
    [L:2015:38 art. 109] «En todos aquellos supuestos en que el interesado decida voluntariamente hacer efectiva la sanción antes de que transcurran los 30 días siguientes a la notificación del inicio del expediente sancionador, la cuantía pecuniaria de la sanción inicialmente propuesta se reducirá en un 30 por ciento.» -/
def earlyPayment (proposed : NatCents) : NatCents := proposed - proposed * 30 / 100

/-- Limitation of breaches of these limits to property, from the day on which the offender proves that the conduct ended: a building that stands is never out of reach. [L:2015:38 art. 114] «No obstante lo anterior, el plazo de prescripción de las infracciones derivadas de incumplimientos a las limitaciones a la propiedad establecidas en el capítulo III del título II será de cinco años para las infracciones muy graves, tres años para las graves y 1 año para las leves, contados a partir del momento en que el presunto responsable pruebe que cesó la conducta infractora.» -/
def limitationEnd (g : Grade) (provedEnd : Option Date) : Option Date :=
  provedEnd.map fun d => d.addYears (match g with | .verySerious => 5 | .serious => 3 | .minor => 1)

theorem no_proof_no_limitation (g : Grade) : limitationEnd g none = none := rfl

/-- After an order to stop, the administrator has two months to order demolition or open a legalisation. [L:2015:38 art. 18] «en el plazo de dos meses desde que se produzca la instancia y previa audiencia de quienes puedan resultar directamente afectados» «La adopción de los oportunos acuerdos se hará sin perjuicio de las sanciones y de las responsabilidades de todo orden que resulten procedentes.» -/
def decisionAfterStopUntil (p : Place) (requested : Date) : Date := adminExpiry p requested (.months 2)

/-- Expropriation up to the building line carries public need and urgency with it. [L:2015:38 art. 17] «entendiéndose implícita la declaración de utilidad pública, y la necesidad de su ocupación y la declaración de urgencia de la misma, siempre que se justifique su interés para la idónea prestación de los servicios ferroviarios y para la seguridad de la circulación» -/
def expropriationPossible (insideLine interestShown : Bool) : Bool := insideLine && interestShown

theorem fines_example : earlyPayment (euros 10000) = euros 7000 ∧ (unauthorisedWork false).fine.1 = 750100 := by decide

end SpanishLaw.Public.RailwayProtection
