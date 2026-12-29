import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# State roads: zones, building line, access, advertising, pre-emption, fines

Ley 37/2015, for roads owned by the State only; regional, provincial and town roads have acts of their own. Distances in metres.

COVERS L:2015:37 1, 4, 28-33, 35-37, 41-43, 45-47
LEFT OUT L:2015:37 1: aims
LEFT OUT L:2015:37 4: names, classes and changes of the network
LEFT OUT L:2015:37 28: roads that are only planned, functional elements other than service roads
LEFT OUT L:2015:37 29: charges for the use of the public domain, special structures, marking of the land
LEFT OUT L:2015:37 30: course of the delimitation, land owned by the State beside the road
LEFT OUT L:2015:37 31: use of the zone by the administration itself
LEFT OUT L:2015:37 32: zone of tunnels
LEFT OUT L:2015:37 33: noise zones, plans of the towns
LEFT OUT L:2015:37 35: course between ministry and government delegation
LEFT OUT L:2015:37 36: special contributions, traffic study, links with other networks
LEFT OUT L:2015:37 41: damage to signs, weights, lights, negligence of concession holders, repeated infringements
LEFT OUT L:2015:37 42: criminal proceedings running beside
LEFT OUT L:2015:37 43: criteria for the amount
LEFT OUT L:2015:37 37: removal from the public domain at the cost of the offender, without prejudice to sanctions
LEFT OUT L:2015:37 46: which land counts as adjoining
LEFT OUT L:2015:37 47: upkeep and transfer of urban stretches
-/

namespace SpanishLaw.Public.Roads

open SpanishLaw.Core

/-! ## Zones -/

/-- `motorway`: *autopista* or *autovía*. -/
inductive RoadClass where
  | motorway | multilane | conventional
  deriving DecidableEq, Repr

/-- Eight metres beside a motorway, three beside the others, from the outer edge of the earthworks (*arista exterior de la explanación*).
    [L:2015:37 art. 29] «una franja de terreno a cada lado de la vía de 8 metros de anchura en autopistas y autovías y de 3 metros en carreteras convencionales, carreteras multicarril y vías de servicio, medidos horizontalmente desde la arista exterior de la explanación» -/
def RoadClass.publicDomain : RoadClass → Nat
  | .motorway => 8 | _ => 3

/-- [L:2015:37 art. 31] «a una distancia de 25 metros en autopistas y autovías y de 8 metros en carreteras convencionales y carreteras multicarril, medidos horizontalmente desde las citadas aristas» -/
def RoadClass.easement : RoadClass → Nat
  | .motorway => 25 | _ => 8

/-- [L:2015:37 art. 32] «a una distancia de 100 metros en autopistas y autovías y de 50 metros en carreteras multicarril y convencionales, medidos horizontalmente desde las citadas aristas» -/
def RoadClass.affected : RoadClass → Nat
  | .motorway => 100 | _ => 50

theorem zones_nested (c : RoadClass) : c.publicDomain < c.easement ∧ c.easement < c.affected := by cases c <;> decide

structure Road where
  cls : RoadClass
  /-- Built to lead the traffic round a town: *variante* or *carretera de circunvalación*. -/
  bypass : Bool
  /-- The road element beside the plot is a junction, a turning lane, a slip road, a collector road or a lateral carriageway, and the distances are taken from it. If the plot is also near the main carriageway, the zones of that one are looked at apart. -/
  junction : Bool
  /-- Shorter line fixed by the ministry for this stretch, for geographic or social and economic reasons. -/
  reducedLine : Option Nat
  /-- Metres from the outer edge of the carriageway to the outer edge of the earthworks: the two edges from which the act measures. -/
  carriagewayToEarthworks : Nat
  deriving DecidableEq, Repr

/-- Class by which the zones are measured: beside the elements of a junction those of a conventional road, also at a motorway.
    [L:2015:37 art. 28] «los nudos viarios, los ramales de enlaces, los cambios de sentido, las intersecciones y las vías de giro, las vías colectoras - distribuidoras y las calzadas laterales tendrán la consideración de carretera convencional» -/
def Road.zoneClass (r : Road) : RoadClass := if r.junction then .conventional else r.cls

/-- Service roads have a zone of public domain, three metres, and no other zone of their own.
    [L:2015:37 art. 28] «Así se considerará análogamente en el caso de las vías de servicio, pero sólo a los efectos de la existencia de zona de dominio público, no así de las restantes zonas de protección.» -/
def serviceRoadPublicDomain : Nat := RoadClass.conventional.publicDomain

/-- Building line from the edge of the carriageway: 50 metres beside motorways, junctions and bypasses of any class, 25 beside other roads. Reading adopted: a collector road or a lateral carriageway, which article 33.2 does not name, is taken with the junctions. Not modelled: whether a reduced line can be fixed for a bypass, on which the text says only that the fifty metres hold notwithstanding the paragraphs before; the bypass prevails here. A reduced line of the main road does not reduce that of a junction: the farther one prevails in every case.
    [L:2015:37 art. 33] «se sitúa a 50 metros en autopistas y autovías y a 25 metros en carreteras convencionales y carreteras multicarril, medidos horizontal y perpendicularmente a partir de la arista exterior de la calzada más próxima» «los nudos viarios y cambios de sentido, las intersecciones, las vías de giro y los ramales tendrán la línea límite de edificación a 50 metros medidos horizontal y perpendicularmente desde la arista exterior de la calzada en cada caso» «fijar una línea límite de edificación inferior a la establecida con carácter general, aplicable a determinadas carreteras estatales en zonas o tramos perfectamente delimitados» «No obstante lo dispuesto en los apartados anteriores, en las variantes o carreteras de circunvalación, cualquiera que sea su clasificación, que se construyan con el objeto de evitar el paso por poblaciones, la línea límite de edificación se situará a 50 metros» «Donde distintas líneas límite de edificación se superpongan, en función de que su medición se realice desde la carretera principal o desde las intersecciones, nudos viarios, cambios de sentido, vías de giro y ramales, prevalecerá, en todo caso, la más alejada de la carretera» [L:2015:37 art. 28] «Sin perjuicio de lo indicado en el artículo 33.2» -/
def Road.lineFromCarriageway (r : Road) : Nat :=
  if r.bypass || r.junction then 50
  else
    let general := match r.cls with | .motorway => 50 | _ => 25
    match r.reducedLine with
    | some m => min m general
    | none => general

/-- The same line, in metres from the edge of the earthworks. It never falls inside the zone of easement.
    [L:2015:37 art. 33] «Donde, por ser muy grande la proyección horizontal de la explanación, la línea límite de edificación quede dentro de las zonas de dominio público o de servidumbre, la línea límite de edificación se hará coincidir con el borde exterior de la zona de servidumbre.» -/
def Road.buildingLine (r : Road) : Nat := max (r.lineFromCarriageway - r.carriagewayToEarthworks) r.zoneClass.easement

theorem line_beyond_easement (r : Road) : r.zoneClass.easement ≤ r.buildingLine := by unfold Road.buildingLine; omega

/-- A junction or a bypass never brings the line nearer, and no line is farther than fifty metres from the carriageway. -/
theorem bypass_never_nearer (r : Road) :
    r.lineFromCarriageway ≤ 50 ∧ ({ r with bypass := true } : Road).lineFromCarriageway = 50 ∧
    ({ r with junction := true } : Road).lineFromCarriageway = 50 := by
  refine ⟨?_, by simp [Road.lineFromCarriageway], by simp [Road.lineFromCarriageway]⟩
  unfold Road.lineFromCarriageway
  split
  · exact Nat.le_refl _
  · cases r.cls <;> cases r.reducedLine <;> simp <;> omega

/-- The ministry reduces the line of a conventional road to 15 metres: beside its crossing the fifty metres stay. -/
theorem reduced_line_example :
    Road.lineFromCarriageway ⟨.conventional, false, false, some 15, 0⟩ = 15 ∧
    Road.lineFromCarriageway ⟨.conventional, false, true, some 15, 0⟩ = 50 := by decide

/-! ## What can be done where -/

inductive Work where
  /-- New building, rebuilding or extension, also underground. -/
  | building
  | changeOfUse
  /-- Work without which an existing building cannot be kept up. -/
  | indispensableMaintenance
  /-- Repair or improvement without more volume. -/
  | repairSameVolume
  /-- Easily taken apart: charging points with their canopies, for instance. -/
  | dismountable
  /-- Planting or felling trees, fences and other works or fixed installations that are no building. -/
  | otherWork
  deriving DecidableEq, Repr

inductive Answer where
  | noStateConsent
  /-- Needs the prior authorisation of the ministry of transport, besides the town's licence. -/
  | withAuthorisation
  /-- Only for a public service, a legal rule, lack of any other viable way, or an authorised access; and with authorisation. -/
  | exceptionallyWithAuthorisation
  | forbidden
  deriving DecidableEq, Repr

/-- `metres` from the edge of the earthworks, on the open road; in towns see `ministryAuthorises`. Reading adopted: a work exactly on a line is outside it; repair without more volume is neither building nor rebuilding, so that it needs leave but is not forbidden inside the building line.
    [L:2015:37 art. 28] «La realización de cualquier actividad que pueda afectar al régimen de las zonas de protección requiere autorización» «sin perjuicio de otras competencias concurrentes» «podrá autorizar la colocación de instalaciones fácilmente desmontables entre el borde exterior de la zona de dominio público y el de la zona de limitación a la edificabilidad, siempre que no resulten menoscabadas la seguridad viaria o la adecuada explotación de la carretera»
    [L:2015:37 art. 29] «Sólo podrán realizarse obras, instalaciones u otros usos en la zona de dominio público cuando la prestación de un servicio público de interés general así lo exija, por encontrarse así establecido por una disposición legal o, en general, cuando se justifique debidamente que no existe otra alternativa técnica o económicamente viable, o con motivo de la construcción o reposición de accesos o conexiones autorizados.» «En todos los casos será precisa la previa autorización»
    [L:2015:37 art. 31] «previa autorización, en cualquier caso, del Ministerio de Fomento, y sin perjuicio de otras competencias concurrentes»
    [L:2015:37 art. 32] «Para ejecutar en la zona de afección cualquier tipo de obras o instalaciones fijas o provisionales, cambiar el uso o destino de las existentes y plantar o talar árboles, se requerirá la previa autorización del Ministerio de Fomento» «siempre que no supongan aumento de volumen de la construcción y sin que el incremento de valor que aquellas comporten pueda ser tenido en cuenta a efectos expropiatorios»
    [L:2015:37 art. 33] «Queda prohibido en esta zona cualquier tipo de obra de construcción, reconstrucción o ampliación, incluidas las que se desarrollen en el subsuelo, o cambio de uso, a excepción de las que resultaren imprescindibles para la conservación y mantenimiento de las construcciones o instalaciones ya existentes.» -/
def Road.rule (r : Road) (metres : Nat) (w : Work) : Answer :=
  if metres < r.buildingLine ∧ (w = .building ∨ w = .changeOfUse) then .forbidden
  else if metres < r.zoneClass.publicDomain then .exceptionallyWithAuthorisation
  else if metres < max r.zoneClass.affected r.buildingLine then .withAuthorisation
  else .noStateConsent

/-- Whoever moves away from the road never meets a stricter rule. -/
def Answer.strictness : Answer → Nat
  | .noStateConsent => 0 | .withAuthorisation => 1 | .exceptionallyWithAuthorisation => 2 | .forbidden => 3

theorem farther_is_freer (r : Road) (a b : Nat) (w : Work) (h : a ≤ b) :
    (r.rule b w).strictness ≤ (r.rule a w).strictness := by
  have hpd : r.zoneClass.publicDomain ≤ r.buildingLine := by
    have := line_beyond_easement r
    have := (zones_nested r.zoneClass).1
    omega
  unfold Road.rule
  by_cases hw : w = .building ∨ w = .changeOfUse
  · simp only [hw, and_true]
    repeat' split
    all_goals first | omega | decide
  · simp only [hw, and_false, ite_false]
    repeat' split
    all_goals first | omega | decide

/-- FINDING: on a conventional bypass whose earthworks end at the carriageway the building line of 50 metres reaches the outer edge of the zone of affection, so no strip is left in which a house needs only leave; beside a conventional road that is no bypass that strip is half of the zone. -/
theorem bypass_fills_the_zone (m : Nat) :
    (Road.rule ⟨.conventional, true, false, none, 0⟩ m .building = .forbidden ↔ m < 50) ∧
    Road.rule ⟨.conventional, false, false, none, 0⟩ 25 .building = .withAuthorisation := by
  constructor
  · simp only [Road.rule, Road.buildingLine, Road.zoneClass, Bool.false_eq_true, ite_false, Road.lineFromCarriageway, RoadClass.easement, RoadClass.publicDomain, RoadClass.affected]
    have e : max (50 - 0) 8 = 50 := by decide
    simp only [Bool.true_or, ite_true, e]
    constructor
    · intro h
      split at h
      · rename_i c; exact c.1
      · split at h
        · cases h
        · split at h <;> cases h
    · intro h
      simp [h]
  · decide

/-- A shed at 30 metres from the earthworks: forbidden beside a motorway, with leave beside a conventional road, forbidden again beside its bypass. -/
theorem thirty_metres :
    Road.rule ⟨.motorway, false, false, none, 3⟩ 30 .building = .forbidden ∧
    Road.rule ⟨.conventional, false, false, none, 3⟩ 30 .building = .withAuthorisation ∧
    Road.rule ⟨.conventional, true, false, none, 3⟩ 30 .building = .forbidden ∧
    Road.rule ⟨.motorway, false, false, none, 3⟩ 30 .dismountable = .withAuthorisation ∧
    Road.rule ⟨.conventional, false, false, none, 0⟩ 50 .building = .noStateConsent := by decide

/-- At the slip road of a motorway the zone of affection is that of a conventional road, fifty metres, not a hundred; the building line stays at fifty. -/
theorem slip_road_of_a_motorway :
    Road.rule ⟨.motorway, false, false, none, 0⟩ 60 .otherWork = .withAuthorisation ∧
    Road.rule ⟨.motorway, false, true, none, 0⟩ 60 .otherWork = .noStateConsent ∧
    Road.rule ⟨.motorway, false, true, none, 0⟩ 49 .building = .forbidden ∧
    Road.rule ⟨.motorway, false, true, none, 0⟩ 5 .otherWork = .withAuthorisation := by decide

/-- What a request in or beside a road touches. -/
inductive Strip where
  | roadElements | publicDomain | easement | affected
  deriving DecidableEq, Repr

/-- Does the ministry grant the authorisation? On the open road for every zone. `urbanStretch`: recognised as such in a study approved by the ministry; `crossing`: *travesía*. Where it does not, the act leaves the matter to others and says nothing on what the town asks.
    [L:2015:37 art. 47] «corresponde al Ministerio de Fomento, previo informe del ayuntamiento correspondiente, el otorgamiento de autorizaciones relativas a la carretera o a los terrenos y edificaciones colindantes cuando se afecte a los elementos de la carretera o a las zonas de dominio público y servidumbre» «Cuando dichos tramos sean asimismo considerados como travesía, prevalecerá lo establecido en el artículo 46.2.»
    [L:2015:37 art. 46] «cuando se afecte a los elementos de la carretera o a la zona de dominio público. En caso de que la travesía no estuviera incluida dentro de alguno de los tramos urbanos definidos en el artículo 47, el otorgamiento de autorizaciones en las restantes zonas de protección de la carretera corresponderá asimismo al Ministerio de Fomento» -/
def ministryAuthorises (urbanStretch crossing : Bool) : Strip → Bool
  | .roadElements | .publicDomain => true
  | .easement => !urbanStretch || !crossing
  | .affected => !urbanStretch

/-- A town crossing is free of the ministry in the zones beyond the public domain only if it is also a recognised urban stretch. -/
theorem crossing_alone_is_not_enough (s : Strip) :
    ministryAuthorises false true s = true ∧ ministryAuthorises true true .easement = false ∧ ministryAuthorises true false .easement = true := by cases s <;> decide

/-- Why the ministry can say no beyond the building line. [L:2015:37 art. 32] «sólo podrá fundamentarse en razones de seguridad viaria, o en la adecuada explotación de la vía, o en las previsiones de los planes, estudios o proyectos de construcción, conservación, ampliación o variación de carreteras del Estado en un futuro no superior a diez años» -/
inductive RefusalGround where
  | roadSafety | operationOfTheRoad
  | plannedWorks (yearsAhead : Nat)
  | other
  deriving DecidableEq, Repr

def refusalLawful : RefusalGround → Bool
  | .roadSafety | .operationOfTheRoad => true
  | .plannedWorks y => decide (y ≤ 10)
  | .other => false

/-- Is the licence of the town good as far as this act goes? One given against the act is void. It is not against the act if it is expressly subject to the authorisation, though nothing can be built on it before that comes. Reading adopted: a licence without the condition is cured by an authorisation already obtained. Silence of the ministry on a request in an urban stretch or a town crossing is a refusal.
    [L:2015:37 art. 28] «deberán quedar siempre expresamente condicionadas a la obtención de las autorizaciones a que hace referencia esta ley» «Serán nulas de pleno derecho las autorizaciones administrativas y licencias que hayan sido otorgadas contraviniendo los preceptos de la presente ley.» [L:2015:37 art. 46] «El silencio administrativo respecto a las solicitudes de autorización indicadas tendrá siempre carácter negativo.» [L:2015:37 art. 47] «El silencio administrativo tendrá siempre carácter negativo respecto a las solicitudes de autorización indicadas.» -/
def townLicenceValid (a : Answer) (stateAuthorised expresslyConditioned : Bool) : Bool :=
  match a with
  | .noStateConsent => true
  | .forbidden => false
  | _ => stateAuthorised || expresslyConditioned

/-- No condition saves a licence for a house inside the building line. -/
theorem condition_does_not_save_the_forbidden (s : Bool) : townLicenceValid .forbidden s true = false ∧ townLicenceValid .withAuthorisation false true = true ∧ townLicenceValid .withAuthorisation false false = false := by cases s <;> decide

/-- Loss of building rights by a new road is compensated if they cannot be used elsewhere. [L:2015:37 art. 33] «conferirán derecho a indemnización a favor de los titulares de derechos reales sobre los terrenos incluidos en la zona de limitación a la edificabilidad así como en los afectados por las restricciones en las zonas de servidumbre acústica que acrediten el menoscabo de sus derechos y no pudieran ejercerlos en otras ubicaciones» -/
def compensationForNewLine (lossProved usableElsewhere : Bool) : Bool := lossProved && !usableElsewhere

/-! ## Sale of land beside the road -/

/-- Sale of land that borders on the public domain of a state road: the seller must give written notice with the essential conditions; the ministry can step in for three months before the sale and one year after it, both from the notice. Without notice the terms do not begin: `none`. Reading adopted: terms of an administration, moved past a last day that is no working day.
    [L:2015:37 art. 30] «tendrá derecho de tanteo y retracto en las transmisiones onerosas intervivos de los bienes colindantes con el dominio público viario, a cuyo efecto deberá ser notificada por escrito por los cedentes, o en su defecto por el notario que intervenga en la transmisión. El derecho de tanteo podrá ejercerse en el plazo de tres meses y el de retracto en el de un año, ambos a contar desde la correspondiente notificación, que comprenderá las condiciones esenciales de la transmisión.» -/
def ministryMayStepInUntil (p : Place) (forValueBetweenLiving bordersDomain : Bool) (completeNotice : Option Date) (afterSale : Bool) : Option Date :=
  if forValueBetweenLiving && bordersDomain then
    completeNotice.map fun d => adminExpiry p d (if afterSale then .years 1 else .months 3)
  else none

theorem preemption_example :
    ministryMayStepInUntil .plain true true (some ⟨2026, 2, 16⟩) false = some ⟨2026, 5, 18⟩ ∧
    ministryMayStepInUntil .plain true true (some ⟨2026, 2, 16⟩) true = some ⟨2027, 2, 16⟩ ∧
    ministryMayStepInUntil .plain false true (some ⟨2026, 2, 16⟩) true = none := by decide

/-- First entry in the land register. [L:2015:37 art. 30] «no podrá practicarse la inmatriculación si no se acompaña al título la certificación de la Administración General del Estado, en la que se acredite que no se invade el dominio público» The approved delimitation prevails: «tendrá preferencia frente a otras inscripciones que puedan incidir sobre el mismo ámbito físico». -/
def firstEntryPossible (bordersDomain certificate : Bool) : Bool := !bordersDomain || certificate

/-! ## Access -/

inductive AccessPoint where
  /-- The carriageway itself, on the open stretch. -/
  | openStretch
  /-- Junction, slip road, turning lane, acceleration lane, collector road. -/
  | junctionPart
  | serviceRoad
  deriving DecidableEq, Repr

/-- Can an adjoining property have an access authorised? Motorways, bypasses and ring roads only through their junctions, to which a property has no direct access either; other roads by a service road, or directly for a public interest or where no other access is possible. Reading adopted: the service road itself may be joined beside a motorway too, since it leads to the motorway only through its junctions.
    [L:2015:37 art. 36] «El acceso a las autopistas, a las autovías, a las variantes de población y circunvalaciones se producirá exclusivamente a través de sus nudos.» «En el resto de las carreteras, las propiedades colindantes no tendrán acceso a las mismas, salvo que se realice mediante vías de servicio.» «Que el acceso sea de interés público por encontrarse vinculado a bienes, obras o servicios de carácter igualmente público.» «Que esté suficientemente justificada la imposibilidad de otro tipo de acceso.» «En todo caso no habrá acceso directo de las propiedades colindantes a los nudos viarios y cambios de sentido, ni a los ramales, a las intersecciones, las vías de giro, ni a los carriles de cambio de velocidad o vías colectoras-distribuidoras.» New links of farm tracks only exceptionally: «salvo excepcionalmente y de forma debidamente justificada a través de enlaces e intersecciones ya existentes». -/
def directAccessPossible (cls : RoadClass) (bypass : Bool) (pt : AccessPoint) (publicInterest noOtherAccess : Bool) : Bool :=
  match pt with
  | .junctionPart => false
  | .serviceRoad => true
  | .openStretch => !(cls == .motorway) && !bypass && (publicInterest || noOtherAccess)

/-- Need does not open a motorway: a plot that has no other way out gets no direct access to it. -/
theorem no_way_out_no_motorway (b p n : Bool) : directAccessPossible .motorway b .openStretch p n = false := by simp [directAccessPossible]

/-- An authorised access is never safe for ever. [L:2015:37 art. 36] «en cualquier momento, modificar o suspender temporal o definitivamente la autorización de los accesos existentes, cuando se haya cambiado el uso de los mismos, se incremente sustancialmente su tráfico, se afecte negativamente a la seguridad viaria o a la adecuada explotación de la carretera, se produzcan daños en el dominio público o en el equipamiento de la vía, se alteren los supuestos de su otorgamiento o resulten incompatibles con normas aprobadas con posterioridad a su autorización» -/
def accessCanBeWithdrawn (useChanged trafficGrew safetySuffers damage groundsChanged laterRule : Bool) : Bool :=
  useChanged || trafficGrew || safetySuffers || damage || groundsChanged || laterRule

/-! ## Advertising -/

structure Sign where
  urbanStretch : Bool
  visibleFromCarriageway : Bool
  /-- Says only who runs the business on the plot where it stands. -/
  onlyCorporateIdentityOnOwnPlot : Bool
  authorisedByMinistry : Bool
  deriving DecidableEq, Repr

/-- Outside urban stretches no advertising that can be seen from the carriageway, at any distance; a sign with the name of the business on its own plot is no advertising once authorised. In urban stretches this act does not forbid it, but the ministry can have it removed.
    [L:2015:37 art. 37] «Fuera de los tramos urbanos de las carreteras queda prohibido realizar publicidad en cualquier lugar que sea visible desde las calzadas de la carretera, y en general cualquier anuncio que pueda captar la atención de los conductores que circulan por la misma. Esta prohibición no dará en ningún caso derecho a indemnización.» «no se consideran publicidad los carteles informativos autorizados por el Ministerio de Fomento» «los rótulos o carteles que informen exclusivamente de la identidad corporativa de la actividad desarrollada en la propiedad donde se ubiquen» «No obstante lo dispuesto en este artículo, el Ministerio de Fomento podrá ordenar, incluso en las travesías, la retirada o modificación de aquellos elementos publicitarios o informativos que puedan afectar a la seguridad viaria» [L:2015:37 art. 47] «aquellos de las carreteras del Estado que discurran por suelo clasificado como urbano por el correspondiente instrumento de planeamiento urbanístico y que estén reconocidos como tales en un estudio de delimitación de tramos urbanos» -/
def Sign.allowed (s : Sign) : Bool :=
  s.urbanStretch || !s.visibleFromCarriageway || (s.onlyCorporateIdentityOnOwnPlot && s.authorisedByMinistry)

/-- A landowner paid for a hoarding beyond the affected zone still breaks the ban if drivers can see it: distance plays no part. -/
theorem hoarding_example :
    Sign.allowed ⟨false, true, false, false⟩ = false ∧ Sign.allowed ⟨false, true, true, false⟩ = false ∧
    Sign.allowed ⟨false, true, true, true⟩ = true := by decide

/-! ## Infringements -/

inductive Grade where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

inductive Location where
  | publicDomain | withinBuildingLine | easementOrAffected
  deriving DecidableEq, Repr

inductive Breach where
  /-- `forbiddenOutright`: a building the act forbids there, not one that only lacked leave. `harm`: later loss, or road safety hurt. -/
  | works (place : Location) (forbiddenOutright canBeLegalised restored harm : Bool)
  | accessWithoutLeave
  /-- More volume on an existing building inside the building line. -/
  | volumeAdded
  | advertising (restored : Bool)
  | rubbishOnEarthworks
  | rubbishOnRestOfDomain
  deriving DecidableEq, Repr

/-- [L:2015:37 art. 41] «cuando no fuera posible su legalización y no se hubiesen restituido dichas zonas a su estado anterior a la infracción cometida» «Realizar instalaciones u obras de construcción, reconstrucción o ampliación, incluidas las que se desarrollen en el subsuelo, que estén prohibidas en la zona de limitación a la edificabilidad, a excepción de las que resultaren imprescindibles para la conservación y mantenimiento de las ya existentes.» «Realizar actos que supongan o puedan suponer aumento del volumen de las edificaciones existentes cuando éstas se encuentren situadas en la zona de limitación a la edificabilidad.» «Construir nuevos accesos o modificar los usos o características de los existentes sin la correspondiente autorización.» «Establecer cualquier tipo de publicidad prohibida en el caso de que no se hubieran restituido las zonas a su estado anterior a la infracción cometida» «cuando puedan ser objeto de legalización posterior, o cuando no puedan ser objeto de legalización y se hubieren restituido las cosas a su estado anterior a la infracción cometida sin causar perjuicios posteriores» «siempre que no se hubieran producido daños a la vía o perjudicado a la seguridad viaria o la adecuada explotación de la misma» «cuando no puedan ser objeto de legalización posterior o puedan afectar a la seguridad viaria, y no se hubiesen restituido dichas zonas a su estado anterior a la infracción cometida, o habiéndose restituido, se hubieran causado perjuicios» «Establecer cualquier tipo de publicidad prohibida, en el caso de que se hubieran restituido las zonas a su estado anterior a la infracción cometida.» «Colocar, verter, desaguar, arrojar o abandonar objetos, vehículos a motor o materiales de cualquier naturaleza en la explanación.» «Colocar, verter, desaguar, arrojar o abandonar dentro de la franja de zona de dominio público exterior a la explanación, objetos, vehículos a motor o materiales de cualquier naturaleza.»
    Letter c of the very serious ones overlaps letter a of the serious ones for a forbidden building that was pulled down again without harm: the milder letter, which speaks of that case expressly, is taken here. Reading adopted. A work inside the building line that only lacked leave, cannot be legalised and was not undone fits no letter exactly; it is taken as serious. -/
def Breach.grade : Breach → Grade
  | .works .publicDomain _ canBeLegalised restored harm =>
      if (canBeLegalised || restored) && !harm then .serious else .verySerious
  | .works .withinBuildingLine forbiddenOutright canBeLegalised restored harm =>
      if canBeLegalised || (restored && !harm) then .serious else if forbiddenOutright then .verySerious else .serious
  | .works .easementOrAffected _ canBeLegalised restored harm =>
      if (canBeLegalised || restored) && !harm then .minor else .serious
  | .accessWithoutLeave | .volumeAdded => .verySerious
  | .advertising restored => if restored then .serious else .verySerious
  | .rubbishOnEarthworks => .serious
  | .rubbishOnRestOfDomain => .minor

/-- [L:2015:37 art. 43] «Infracciones leves: multa de 300 a 3.000 euros.» «Infracciones graves: multa de 3.001 a 15.000 euros.» «Infracciones muy graves: multa de 15.001 a 300.000 euros.» -/
def Grade.fine : Grade → NatCents × NatCents
  | .minor => (euros 300, euros 3000)
  | .serious => (euros 3001, euros 15000)
  | .verySerious => (euros 15001, euros 300000)

/-- [L:2015:37 art. 45] «será de un año para las leves, de cuatro años para las graves y seis para las muy graves» «en la fecha en que se hubiera cometido la infracción o, si el objeto de la infracción constituye una actividad o un hecho continuado en el tiempo, en la fecha de su cese» «se computará a partir de cuando estos se manifiesten» -/
def Grade.limitationYears : Grade → Nat
  | .minor => 1 | .serious => 4 | .verySerious => 6

/-- The proceeding lapses if the decision is not notified within twelve months. [L:2015:37 art. 42] «será de doce meses desde la fecha del acuerdo de iniciación del expediente» -/
def decisionNotifiedUntil (p : Place) (opened : Date) : Date := adminExpiry p opened (.months 12)

/-- Each coercive fine for not obeying an order to stop, pull down or change. [L:2015:37 art. 43] «La cuantía de cada una de dichas multas no podrá superar el 20% de la que se fije para el supuesto de que la no atención de los requerimientos suponga una infracción administrativa.» -/
def coerciveFineMax (fineForTheInfringement : NatCents) : NatCents := fineForTheInfringement / 5

/-- Several infringements by one act: only the one with the highest sanction counts. [L:2015:37 art. 41] «Si un mismo hecho fuera constitutivo de dos o más infracciones, se tomará en consideración únicamente aquélla que comporte la mayor sanción.» -/
def oneActFineMax (gs : List Grade) : NatCents := gs.foldr (fun g m => max g.fine.2 m) 0

/-- Restoring the land always pays, or changes nothing. -/
theorem restoring_never_worse (pl : Location) (f l h : Bool) :
    (Breach.works pl f l true h).grade.fine.2 ≤ (Breach.works pl f l false h).grade.fine.2 := by
  cases pl <;> cases f <;> cases l <;> cases h <;> decide

/-- FINDING: a new access without leave is very serious even if it can be legalised or is taken away again (at least 15 001 euros), while a building without leave on the public domain itself becomes merely serious in both cases. -/
theorem access_graver_than_building (f l : Bool) :
    Breach.accessWithoutLeave.grade = .verySerious ∧ (Breach.works .publicDomain f l true false).grade = .serious := by
  cases f <;> cases l <;> decide

/-- Who answers for a hoarding that was not taken away: holder of the sign, advertiser and, in the last place, the owner of the land.
    [L:2015:37 art. 41] «el titular del cartel informativo o instalación o equipamiento publicitario, el anunciante y subsidiariamente el propietario del terreno» «Si hubiera más de un sujeto responsable, responderán todos ellos de forma solidaria de la infracción y de la sanción que en su caso se imponga.» -/
inductive HoardingParty where
  | holder | advertiser | landowner
  deriving DecidableEq, Repr

def HoardingParty.onlyIfOthersFail : HoardingParty → Bool
  | .landowner => true | _ => false

/-- Infringements that article 41 calls by a letter. -/
inductive ListedInfringement where
  /-- 2.h: forbidden advertising, not undone. -/
  | advertisingNotUndone
  /-- 3.i: forbidden advertising, undone. -/
  | advertisingUndone
  /-- 3.j: lights and luminous signs that harm road safety, undone. -/
  | lightsUndone
  deriving DecidableEq, Repr

/-- For which infringements the special list of those liable holds; for the others whoever did or carried out the act answers.
    [L:2015:37 art. 41] «En las infracciones previstas en los apartados 2.h), y 3.j) de este artículo» «el autor material de la actividad infractora o la persona física o jurídica que la ejecuta y, en su caso, el técnico director de la obra o actuación» -/
def ListedInfringement.specialList : ListedInfringement → Bool
  | .advertisingUndone => false
  | _ => true

/-- FINDING: the list names holder of the sign, advertiser and landowner for letter 3.j, which is on lights, and not for letter 3.i, which is on advertising already removed; by the words the advertiser answers for the hoarding that still stands and not for the one taken down. -/
theorem wrong_letter (i : ListedInfringement) : i.specialList = false ↔ i = .advertisingUndone := by cases i <;> decide

end SpanishLaw.Public.Roads
