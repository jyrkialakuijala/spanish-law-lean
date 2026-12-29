import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# The coast: public domain, limits on private land, concessions, beaches

Ley 22/1988 and Real Decreto 876/2014.

COVERS L:1988:22 3-4, 7-9, 13, 15, 23-28, 30-33, 51-52, 64, 66, 70, 78, 90, 97, dt-1, dt-3, dt-4
COVERS L:2013:2 2
COVERS L:2021:7 20
COVERS RD:2014:876 59, 68-69, 74, 141-142
LEFT OUT L:1988:22 51-52: activities of special intensity or danger, discharges
LEFT OUT L:1988:22 78: withdrawal, renunciation and lapse for breach
LEFT OUT L:2013:2 2: industry, harbours
LEFT OUT L:2021:7 20: aims of planning
LEFT OUT RD:2014:876 68-69: places of the stalls, water and waste water
LEFT OUT RD:2014:876 141-142: papers and course of the transfer, seizure
LEFT OUT L:1988:22 3: land flooded on purpose, definitions
LEFT OUT L:1988:22 4: ports, lights, land no longer needed
LEFT OUT L:1988:22 9: reclaimed land under concession
LEFT OUT L:1988:22 15: steps of the first entry in the register
LEFT OUT L:1988:22 24: fences, salvage
LEFT OUT L:1988:22 25: roads, power lines and industry allowed by the Council of Ministers
LEFT OUT L:1988:22 26: title for activities tied to the public domain
LEFT OUT L:1988:22 27: paths moved for works
LEFT OUT L:1988:22 28: planning of the ways to the sea
LEFT OUT L:1988:22 33: reserves, urban and natural beaches
LEFT OUT L:1988:22 32: public works, treatment of waste water
LEFT OUT L:1988:22 66: rights of third persons, terms by use
LEFT OUT L:1988:22 90, 97: other infringements and how the fine is reckoned
LEFT OUT L:1988:22 dt-1: undelimited coast, industry, claims before the civil courts
LEFT OUT L:1988:22 dt-3: land with a plan of 1988, and built-up places treated as town land by Ley 2/2013
LEFT OUT L:1988:22 dt-4: energy and water saving, demolition
-/

namespace SpanishLaw.Public.Coasts

open SpanishLaw.Core

/-! ## Public domain -/

inductive Zone where
  | beach | dune | waveZone | verticalCliff | behindTheShore
  deriving DecidableEq, Repr

/-- `dune`: as far as the beach needs it, which the delimitation settles. [L:1988:22 art. 3] «Las playas o zonas de depósito de materiales sueltos, tales como arenas, gravas y guijarros, incluyendo escarpes, bermas y dunas, estas últimas se incluirán hasta el límite que resulte necesario para garantizar la estabilidad de la playa y la defensa de la costa» «el límite hasta donde alcancen las olas en los mayores temporales conocidos» [L:1988:22 art. 4] «Los terrenos acantilados sensiblemente verticales, que estén en contacto con el mar o con espacios de dominio público marítimo-terrestre, hasta su coronación.» -/
def Zone.publicDomain : Zone → Bool
  | .behindTheShore => false
  | _ => true

/-- No sale, no acquisition by long possession, no attachment, whatever the land register says.
    [L:1988:22 art. 7] «son inalienables, imprescriptibles e inembargables» [L:1988:22 art. 8] «careciendo de todo valor obstativo frente al dominio público las detentaciones privadas, por prolongadas que sean en el tiempo y aunque aparezcan amparadas por asientos del Registro de la Propiedad» [L:1988:22 art. 9] «Serán nulos de pleno derecho los actos administrativos que infrinjan lo dispuesto en el apartado anterior. Los actos particulares en fraude del mencionado precepto no impedirán la debida aplicación del mismo.»
    [L:1988:22 art. 13] «sin que las inscripciones del Registro de la Propiedad puedan prevalecer frente a la naturaleza demanial de los bienes deslindados» -/
def privateOwnership (z : Zone) (_registered : Bool) (_yearsOfPossession : Nat) : Bool := !z.publicDomain

theorem register_does_not_help (z : Zone) (h : z.publicDomain = true) (r : Bool) (y : Nat) : privateOwnership z r y = false := by simp [privateOwnership, h]

/-- First entry of land by the sea needs a certificate that it does not reach into the public domain. [L:1988:22 art. 15] «no podrá practicarse la inmatriculación si no se acompaña al título la certificación de la Administración del Estado que acredite que no se invade el dominio público» -/
def firstEntryPossible (bordersPublicDomain certificate : Bool) : Bool := !bordersPublicDomain || certificate

/-! ## Private land behind the shore -/

structure Coastline where
  urbanWhenActCameIntoForce : Bool
  /-- Metres added by decision of the State with the community and the town. -/
  extension : Nat
  /-- Width set along a tidal river, if reduced. -/
  riverWidth : Option Nat
  deriving DecidableEq, Repr

/-- Width of the zone of protection in metres: 100, up to 100 more by decision; 20 on land that was urban when the act came into force (July 1988). Along tidal rivers it can go down to 20.
    [L:1988:22 art. 23] «recaerá sobre una zona de 100 metros medida tierra adentro desde el límite interior de la ribera del mar» «hasta un máximo de otros 100 metros» «hasta un mínimo de 20 metros»
    [L:1988:22 art. dt-3] «Los terrenos clasificados como suelo urbano a la entrada en vigor de la presente Ley estarán sujetos a las servidumbres establecidas en ella, con la salvedad de que la anchura de la servidumbre de protección será de 20 metros.» -/
def Coastline.protectionWidth (c : Coastline) : Nat :=
  if c.urbanWhenActCameIntoForce then 20
  else match c.riverWidth with
    | some w => max 20 (min w 100)
    | none => 100 + min c.extension 100

theorem width_bounds (c : Coastline) : 20 ≤ c.protectionWidth ∧ c.protectionWidth ≤ 200 := by
  unfold Coastline.protectionWidth
  repeat' split
  all_goals omega

inductive Use where
  | dwelling
  /-- `partOfPermittedUse`: belongs to an installation or activity that is permitted there. -/
  | advertisingBoard (partOfPermittedUse : Bool)
  | highVoltageLine | crops | uncoveredSports | servingTheBeach
  deriving DecidableEq, Repr

inductive Rule where
  | free | withPermit | forbidden
  /-- Only exceptionally, under a town plan that shows six conditions one by one: closed front of houses, same line, few gaps. -/
  | exceptionalInClosedFront
  /-- Forbidden, save by leave of the Council of Ministers for exceptional works. -/
  | forbiddenSaveCouncilOfMinisters
  deriving DecidableEq, Repr

/-- In the zone of protection; `none` outside it. The first six metres stay clear in any case (article 27). On urban land of 1988 a new dwelling in the zone fills a gap in a closed front of houses, or is not allowed.
    [L:1988:22 art. 25] «Las edificaciones destinadas a residencia o habitación.» «La publicidad a través de carteles o vallas o por medios acústicos o audiovisuales.» «solo se permitirán en esta zona, las obras, instalaciones y actividades que, por su naturaleza, no puedan tener otra ubicación» «así como las instalaciones deportivas descubiertas» «Excepcionalmente y por razones de utilidad pública debidamente acreditadas, el Consejo de Ministros podrá autorizar» «siempre que sea parte integrante o acompañe a instalaciones o actividades permitidas y no sea incompatible con la finalidad de la servidumbre de protección» [L:1988:22 art. 24] «se podrán realizar sin necesidad de autorización cultivos y plantaciones, sin perjuicio de lo establecido en el artículo 27» [L:1988:22 art. 27] «Esta zona deberá dejarse permanentemente expedita para el paso público peatonal y para los vehículos de vigilancia y salvamento, salvo en espacios especialmente protegidos.» [L:1988:22 art. dt-3] «Cuando se trate de edificaciones destinadas a residencia o habitación» «sólo podrán otorgarse autorizaciones de forma excepcional» -/
def ruleAt (c : Coastline) (metresFromShore : Nat) (u : Use) : Option Rule :=
  if c.protectionWidth < metresFromShore then none
  else if metresFromShore ≤ 6 then some .forbidden
  else some (match u with
    | .crops => .free
    | .uncoveredSports | .servingTheBeach => .withPermit
    | .dwelling => if c.urbanWhenActCameIntoForce then .exceptionalInClosedFront else .forbiddenSaveCouncilOfMinisters
    | .highVoltageLine => .forbiddenSaveCouncilOfMinisters
    | .advertisingBoard partOfPermittedUse => if partOfPermittedUse then .withPermit else .forbidden)

/-- The same house at fifty metres from the shore: forbidden on former country land, outside the zone in a place that was town in 1988. -/
theorem fifty_metres :
    ruleAt ⟨false, 0, none⟩ 50 .dwelling = some .forbiddenSaveCouncilOfMinisters ∧ ruleAt ⟨true, 0, none⟩ 50 .dwelling = none := by decide

/-- Six metres stay open for people on foot, up to twenty where the way is hard. [L:1988:22 art. 27] «recaerá sobre una franja de 6 metros, medidos tierra adentro a partir del límite interior de la ribera del mar» «hasta un máximo de 20 metros» [L:1988:22 art. 28] «No se permitirán en ningún caso obras o instalaciones que interrumpan el acceso al mar sin que se proponga por los interesados una solución alternativa» -/
def passageKept (closedFromMetre requiredWidth : Nat) : Bool := decide (max 6 (min requiredWidth 20) ≤ closedFromMetre)

/-- The Constitutional Court annulled letter c) in its first wording (judgment 149/1991); the present one is of 2013. An older lawful building: repairs and modernisation, but no more volume, height or area; once pulled down, the new act applies in full. On public domain it is demolished at the end of the concession.
    [L:1988:22 art. dt-4] «podrán realizarse obras de reparación, mejora, consolidación y modernización siempre que no impliquen aumento de volumen, altura ni superficie de las construcciones existentes» «En caso de demolición total o parcial, las nuevas construcciones deberán ajustarse íntegramente a las disposiciones de esta Ley.» «Si ocupan terrenos de dominio público marítimo-terrestre, serán demolidas al extinguirse la concesión.» «Mientras la concesión esté vigente, sus titulares podrán realizar obras de reparación, mejora, consolidación y modernización» «No podrán ser autorizadas por el órgano urbanístico competente sin que los titulares de las concesiones acrediten haber presentado ante la Administración del Estado y los de las construcciones e instalaciones ante los órganos competentes de las Comunidades Autónomas una declaración responsable» In the six metres of passage a favourable report of the State is needed besides (two months; silence is favourable). -/
def oldBuildingWorks (lawfulBeforeAct growsVolumeHeightOrArea : Bool) (onPublicDomain concessionRunning declarationFiled : Bool) : Bool :=
  lawfulBeforeAct && !growsVolumeHeightOrArea && (!onPublicDomain || concessionRunning) && declarationFiled

/-! ## Zone of influence -/

/-- Class of the land on 29 July 1988, when the act came into force. -/
inductive LandIn1988 where
  /-- *no urbanizable*, or *urbanizable no programado*. -/
  | ruralOrUnprogrammed
  /-- *urbanizable programado* or *apto para la urbanización*, without a definitively approved partial plan. -/
  | programmedWithoutPartialPlan
  /-- The same with an approved partial plan. `openToRevision`: the plan was approved after 1 January 1988 and before the act and goes against it, or it was not carried out in its time for reasons that the administration does not answer for. -/
  | programmedWithPartialPlan (openToRevision : Bool)
  | urban
  deriving DecidableEq, Repr

/-- Does the zone of influence bind the plans for this land? `compensation`: respecting it would give a claim to compensation under planning law. `none`: the plan of the time is carried out, with the servitudes of urban land, or, for urban land itself, the text speaks only of the servitudes.
    [L:1988:22 art. dt-3] «Las disposiciones contenidas en el título II sobre las zonas de servidumbre de protección y de influencia serán aplicables a los terrenos que a la entrada en vigor de la presente Ley estén clasificados como suelo urbanizable no programado y suelo no urbanizable.» «Si no cuentan con Plan parcial aprobado definitivamente, dicho Plan deberá respetar íntegramente y en los términos del apartado anterior las disposiciones de esta Ley, siempre que no se dé lugar a indemnización de acuerdo con la legislación urbanística.» «Si cuentan con Plan parcial aprobado definitivamente, se ejecutarán las determinaciones del Plan respectivo» «los Planes parciales aprobados definitivamente con posterioridad al 1 de enero de 1988 y antes de la entrada en vigor de esta Ley, que resulten contrarios a lo previsto en ella, deberán ser revisados para adaptarlos a sus disposiciones, siempre que no se dé lugar a indemnización de acuerdo con la legislación urbanística. La misma regla se aplicará a los Planes parciales cuya ejecución no se hubiera llevado a efecto en el plazo previsto por causas no imputables a la Administración, cualquiera que sea la fecha de su aprobación definitiva.» -/
def influenceApplies (l : LandIn1988) (compensation : Bool) : Option Bool :=
  match l with
  | .ruralOrUnprogrammed => some true
  | .programmedWithoutPartialPlan | .programmedWithPartialPlan true => some (!compensation)
  | .programmedWithPartialPlan false | .urban => none

/-- An approved partial plan is no shelter if it was hurried through in 1988 or left undone. -/
theorem late_plan_is_revised :
    influenceApplies (.programmedWithPartialPlan true) false = some true ∧ influenceApplies (.programmedWithPartialPlan true) true = some false ∧
    influenceApplies (.programmedWithPartialPlan false) false = none := by decide

/-- Width of the zone: set by the plans, five hundred metres at least from the inner limit of the shore. [L:1988:22 art. 30] «cuya anchura se determinará en los instrumentos correspondientes y que será como mínimo de 500 metros a partir del límite interior de la ribera del mar» [RD:2014:876 art. 59] «será como mínimo de 500 metros a partir del límite interior de la ribera del mar» -/
def influenceWidth (widthInPlan : Option Nat) : Nat := max 500 (widthInPlan.getD 500)

/-- The zone of influence always reaches beyond the zone of protection. It forbids no single house by itself: it is a rule for the plans. -/
theorem influence_wider_than_protection (c : Coastline) (w : Option Nat) : c.protectionWidth < influenceWidth w := by
  have h := (width_bounds c).2
  unfold influenceWidth; omega

/-- A plan for land in the zone. Densities in the same unit. `screen`: a wall of buildings or a heap of volumes, an assessment.
    [L:1988:22 art. 30] «En tramos con playa y con acceso de tráfico rodado, se preverán reservas de suelo para aparcamientos de vehículos en cuantía suficiente para garantizar el estacionamiento fuera de la zona de servidumbre de tránsito.» «Se deberá evitar la formación de pantallas arquitectónicas o acumulación de volúmenes, sin que, a estos efectos, la densidad de edificación pueda ser superior a la media del suelo urbanizable programado o apto para urbanizar en el término municipal respectivo.»
    The letter b) of article 59 of the regulation, which defined that density, is annulled since the judgments of the Supreme Court of 2024: only the words of the act are left. -/
structure InfluencePlan where
  beachWithRoadAccess : Bool
  parkingOutsideTransitZone : Bool
  screen : Bool
  density : Nat
  meanDensityOfDevelopableLand : Nat
  deriving DecidableEq, Repr

def InfluencePlan.lawful (q : InfluencePlan) : Bool :=
  (!q.beachWithRoadAccess || q.parkingOutsideTransitZone) && !q.screen && decide (q.density ≤ q.meanDensityOfDevelopableLand)

/-- A higher density never passes where a lower one failed. -/
theorem denser_is_not_better (q : InfluencePlan) (d : Nat) (h : q.density ≤ d) (k : ({ q with density := d } : InfluencePlan).lawful = true) : q.lawful = true := by
  simp only [InfluencePlan.lawful, Bool.and_eq_true, decide_eq_true_eq] at k ⊢
  exact ⟨k.1, Nat.le_trans h k.2⟩

theorem influence_example :
    InfluencePlan.lawful ⟨true, true, false, 30, 30⟩ = true ∧ InfluencePlan.lawful ⟨true, false, false, 30, 30⟩ = false ∧
    InfluencePlan.lawful ⟨false, false, false, 31, 30⟩ = false := by decide

/-- A licence for works or use that discharges into the public domain comes after the discharge permit, never before. [L:1988:22 art. 30] «Para el otorgamiento de las licencias de obra o uso que impliquen la realización de vertidos al dominio público marítimo-terrestre se requerirá la previa obtención de la autorización de vertido correspondiente.» -/
def licencePossible (discharges dischargePermitObtained : Bool) : Bool := !discharges || dischargePermitObtained

/-! ## Concessions -/

/-- Title for an occupation: things that can be taken apart need a permit of at most four years, personal and not transferable; fixed works a concession.
    [L:1988:22 art. 51] «la ocupación del dominio público marítimo-terrestre con instalaciones desmontables o con bienes muebles» [L:1988:22 art. 52] «Las autorizaciones se otorgarán con carácter personal e intransferible intervivos, salvo en el caso de vertidos» «no podrá exceder de cuatro años, salvo en los casos en que esta Ley establece otro diferente» -/
inductive Title where
  | permit | concession
  deriving DecidableEq, Repr

def Title.longestYears : Title → Nat
  | .permit => 4
  | .concession => 75

/-- Fixed works on the public domain need a concession, at most seventy-five years; the owners by a judgment before the act got thirty years and may have thirty more.
    [L:1988:22 art. 64] «Toda ocupación de los bienes de dominio público marítimo-terrestre estatal con obras o instalaciones no desmontables estará sujeta a previa concesión otorgada por la Administración del Estado.» [L:1988:22 art. 66] «en ningún caso podrá exceder de setenta y cinco años» [L:1988:22 art. dt-1] «La concesión se otorgará por treinta años, prorrogables por otros treinta, respetando los usos y aprovechamientos existentes, sin obligación de abonar canon»
    Since 22 May 2021 the years count from the first grant and include every extension; an act beyond them is void: [L:2021:7 art. 20] «se computarán desde su otorgamiento e incluirán todas sus prórrogas, de ser estas posibles, sin superar los plazos máximos establecidos en la Ley 22/1988» «siendo nulos de pleno derecho los actos administrativos que se dicten tras la entrada en vigor de esta ley en incumplimiento de lo previsto en este artículo»
    The regulation sets lower limits by use, but its article 135 was annulled in the wording of 2022 and is printed only in a note. -/
def concessionTermLawful (firstTermYears extensionYears : Nat) : Bool := decide (firstTermYears + extensionYears ≤ 75)

/-- Extension of a concession granted before 31 May 2013: asked for before the term ends, never longer than seventy-five years.
    [L:2013:2 art. 2] «El concesionario podrá solicitar la prórroga de la concesión desde la entrada en vigor de la presente Ley, y en todo caso, antes de que se extinga el plazo para el que fue concedida.» «El plazo de la prórroga se computará desde la fecha de la solicitud» «La duración de esta prórroga en ningún caso excederá de setenta y cinco años.» -/
def extensionLawful (granted asked oldEnd newEnd decided : Date) : Bool :=
  decide (granted < ⟨2013, 5, 31⟩) && decide (asked < oldEnd) && decide (newEnd ≤ asked.addYears 75)
    && (decide (decided < ⟨2021, 5, 22⟩) || decide (newEnd ≤ granted.addYears 75))

/-- The act of 2013 counts the extension from the request, the act of 2021 from the first grant: a concession of 1990 could be extended to 2088 in 2020 and only to 2065 in 2022. -/
theorem extension_shrinks :
    extensionLawful ⟨1990, 1, 1⟩ ⟨2014, 1, 1⟩ ⟨2020, 1, 1⟩ ⟨2088, 1, 1⟩ ⟨2020, 6, 1⟩ = true ∧
    extensionLawful ⟨1990, 1, 1⟩ ⟨2014, 1, 1⟩ ⟨2020, 1, 1⟩ ⟨2088, 1, 1⟩ ⟨2022, 6, 1⟩ = false ∧
    extensionLawful ⟨1990, 1, 1⟩ ⟨2014, 1, 1⟩ ⟨2020, 1, 1⟩ ⟨2065, 1, 1⟩ ⟨2022, 6, 1⟩ = true := by decide

/-- Sale of a bar on the beach or of a house under concession: not valid unless the administration first recognises the buyer. Without it the concession itself comes to an end. Under a mere permit nothing can be sold.
    [L:1988:22 art. 70] «La transmisión inter vivos solo será válida si con carácter previo la Administración reconoce el cumplimiento, por parte del adquirente, de las condiciones establecidas en la concesión.» [L:1988:22 art. 78] «La falta del reconocimiento previo por la Administración previsto en el segundo párrafo del artículo 70.2.» -/
def saleValid (t : Title) (sale : Date) (recognised : Option Date) : Bool :=
  match t, recognised with
  | .concession, some r => decide (r ≤ sale)
  | _, _ => false

/-- Recognition after the sale does not heal it: the text asks for it beforehand. -/
theorem later_recognition_too_late : saleValid .concession ⟨2026, 3, 1⟩ (some ⟨2026, 3, 2⟩) = false := by decide

/-- Sale of shares counts as transfer of the concession from half of the capital on (or with loss of control), where the company exists for the concession. [RD:2014:876 art. 141] «Cuando el concesionario sea una persona jurídica cuya actividad consista en el disfrute de la concesión» «en porcentaje igual o superior al 50 por ciento del capital social» -/
def sharesCountAsTransfer (companyOnlyForConcession lossOfControl : Bool) (percentSold : Nat) : Bool := companyOnlyForConcession && (decide (50 ≤ percentSold) || lossOfControl)

/-- The ministry can step into the bargain: three months before the sale, one year after it, from the notice with the conditions; the concession then ends. [RD:2014:876 art. 142] «tendrá derecho de tanteo y retracto en las transmisiones por actos ínter vivos de las concesiones. El derecho de tanteo podrá ejercerse en el plazo de tres meses y el de retracto en el de un año» -/
def stateMayStepInUntil (p : Place) (notice : Date) (afterSale : Bool) : Date := adminExpiry p notice (if afterSale then .years 1 else .months 3)

/-- What the holder must do for other contracts on the concession. A lease of the running (or any share of a third person in it) is told to the coastal service and can be forbidden by the title; a mortgage is told before.
    [RD:2014:876 art. 141] «La celebración de cualquier contrato que implique la participación de un tercero en la explotación de la concesión deberá notificarse al Servicio Periférico de Costas. Dicha participación podrá ser prohibida en el citado título, salvo cuando se trate de concesiones inherentes a la prestación de un servicio público.» [L:1988:22 art. 70] «La constitución de hipotecas y otros derechos de garantía sobre las concesiones transmisibles, así como el embargo de las mismas, deberán ser comunicados previamente a la Administración concedente» For the concessions of former owners (first transitional provision) a lease goes through the procedure of a transfer: [RD:2014:876 art. 141] «podrán formalizarse contratos de arrendamiento sobre las concesiones otorgadas al amparo de lo previsto en la disposición transitoria primera de la Ley 22/1988» -/
def leaseLawful (forbiddenByTitle publicServiceConcession notified formerOwner recognisedBefore : Bool) : Bool :=
  notified && (!forbiddenByTitle || publicServiceConcession) && (!formerOwner || recognisedBefore)

/-- Heirs have four years to tell. [L:1988:22 art. 70] «siempre que en el plazo de cuatro años comuniquen expresamente a la Administración el fallecimiento y la voluntad de subrogarse. Transcurrido dicho plazo sin que se hubiera hecho la comunicación, la concesión quedará extinguida» -/
def heirsKeepConcession (p : Place) (death : Date) (told : Option Date) : Bool :=
  match told with
  | some t => decide (t ≤ adminExpiry p death (.years 4))
  | none => false

theorem heirs_late : heirsKeepConcession .plain ⟨2022, 2, 10⟩ (some ⟨2026, 2, 11⟩) = false := by decide

/-- What can be given in concession at all: no dwellings, no advertising. [L:1988:22 art. 32] «Únicamente se podrá permitir la ocupación del dominio público marítimo-terrestre para aquellas actividades o instalaciones que, por su naturaleza, no puedan tener otra ubicación.» «quedarán expresamente excluidas las utilizaciones mencionadas en el artículo 25.1» -/
def concessionPossible (needsTheSea : Bool) (u : Use) : Bool :=
  needsTheSea && match u with
    | .dwelling | .advertisingBoard _ | .highVoltageLine => false
    | _ => true

/-! ## Beaches -/

structure BeachStalls where
  occupied : Nat
  beachAtHighTide : Nat
  /-- Natural stretch of the beach, not one along a town. -/
  naturalStretch : Bool
  metresFromWater : Nat
  longestStretch : Nat
  /-- Shortest free stretch between the occupied ones. -/
  shortestFreeStretch : Nat
  /-- A plan for the beach settles the distribution: then the letters of article 74 give way, the half of article 33 does not. -/
  planOfBeach : Bool
  /-- The shape of the beach calls for another distribution. -/
  shapeAsksOtherwise : Bool
  deriving DecidableEq, Repr

/-- Common uses are free of charge; stalls and hammocks at most half of the area at high tide, on a natural stretch a tenth; six metres from the water free, stretches of at most one hundred metres with free ones as long between them.
    [RD:2014:876 art. 68] «la ocupación total no podrá, en ningún caso, exceder del 10 por ciento de la superficie de la playa en pleamar» [RD:2014:876 art. 69] «exceder del 50 por ciento de la superficie de la playa en pleamar» The sizes and distances of the stands for food in these two articles were annulled with the decree of 2022.
    [L:1988:22 art. 31] «será libre, pública y gratuita para los usos comunes y acordes con la naturaleza de aquél» [L:1988:22 art. 33] «Las playas no serán de uso privado» «no podrá exceder, en conjunto, de la mitad de la superficie de aquélla en pleamar» «Quedarán prohibidos el estacionamiento y la circulación no autorizada de vehículos, así como los campamentos y acampadas.»
    [RD:2014:876 art. 74] «Se dejará libre permanentemente una franja de seis metros, como mínimo, desde la orilla en pleamar.» «Las longitudes de los tramos libres de ocupación deberán ser, como mínimo, equivalentes a las que se prevé en explotación, sin que estas últimas puedan superar los 100 metros, salvo que la configuración de la playa aconseje otra distribución» The words that open article 74 were changed in 2022 and the Supreme Court annulled the change; the older wording, which the BOE prints only in a note, applies its letters where there is no plan for the beach. -/
def BeachStalls.lawful (b : BeachStalls) : Bool :=
  decide ((if b.naturalStretch then 10 else 2) * b.occupied ≤ b.beachAtHighTide)
    && (b.planOfBeach || (decide (6 ≤ b.metresFromWater) && ((decide (b.longestStretch ≤ 100) && decide (b.longestStretch ≤ b.shortestFreeStretch)) || b.shapeAsksOtherwise)))

/-- Can the public be kept out? Never from the beach itself, save the reserves of the State; from an installation on it only where another use was authorised for public reasons. A hotel cannot promise a private beach.
    [L:1988:22 art. 33] «Las playas no serán de uso privado, sin perjuicio de lo establecido en la presente Ley sobre las reservas demaniales.» «serán de libre acceso público, salvo que por razones de policía, de economía u otras de interés público, debidamente justificadas, se autoricen otras modalidades de uso» -/
def publicKeptOut (installation stateReserve otherUseAuthorised : Bool) : Bool := stateReserve || (installation && otherUseAuthorised)

theorem no_private_beach (otherUse : Bool) : publicKeptOut false false otherUse = false := rfl

theorem stalls_example : BeachStalls.lawful ⟨500, 1000, false, 6, 100, 100, false, false⟩ = true ∧ BeachStalls.lawful ⟨501, 1000, false, 6, 100, 100, true, false⟩ = false ∧ BeachStalls.lawful ⟨500, 1000, true, 6, 100, 100, false, false⟩ = false := by decide

/-! ## Fines -/

/-- Building without leave in the zones and closing the ways to the sea are serious; for the second 1 000 to 5 000 euros a day, up to 300 000; in cents.
    [L:1988:22 art. 90] «La interrupción de los accesos públicos al mar y de la servidumbre de tránsito.» «La realización de construcciones no autorizadas en las zonas de servidumbre de protección y tránsito y acceso al mar.» [L:1988:22 art. 97] «multa de hasta 300.000 euros» «entre 1.000 y 5.000 euros por cada día en que el acceso o el tránsito se encuentre interrumpido» «En el caso de acampada, 40 euros por metro cuadrado ocupado y día» -/
def closedAccessFineMax (days : Nat) : Nat := min 30000000 (days * 500000)

theorem closed_sixty_days : closedAccessFineMax 60 = 30000000 ∧ closedAccessFineMax 61 = 30000000 := by decide

end SpanishLaw.Public.Coasts
