import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Water: wells, concessions, lease of rights, discharges

Consolidated Water Act (RDLEG:2001:1) with the regulation of the public water domain (RD:1986:849). Volumes in cubic metres, distances in metres.

COVERS RDLEG:2001:1 6, 50-54, 59-69, 72, 83, 96, 100, 101, 105, 113, 116, 117, dt-1, dt-2, dt-3, dt-3-bis
COVERS RD:1986:849 9, 78, 84, 85, 87, 184, 315-318, 327, 343-345, 347-349
LEFT OUT RDLEG:2001:1 6: change of the widths near the sea, reservoirs or steep banks, which the regulation decides
LEFT OUT RDLEG:2001:1 50: fishing resources
LEFT OUT RDLEG:2001:1 53: nuclear power stations, hearing before the extinction
LEFT OUT RDLEG:2001:1 59: special authorisations for ministries and regions, moving the intake of others, ecological flows
LEFT OUT RDLEG:2001:1 60: criteria between uses of the same class
LEFT OUT RDLEG:2001:1 61: replacement of the flow by the administration, collective concessions
LEFT OUT RDLEG:2001:1 62: tariffs
LEFT OUT RDLEG:2001:1 65: audits and aid
LEFT OUT RDLEG:2001:1 68: registers, reports of region and ministry on irrigation water, basins inside one region
LEFT OUT RDLEG:2001:1 72: financial regime of the transfer works
LEFT OUT RDLEG:2001:1 83: works ordered by the administration, expropriation
LEFT OUT RDLEG:2001:1 100: conditions and programmes of reduction
LEFT OUT RDLEG:2001:1 101: contents of the authorisation, statements of the towns
LEFT OUT RDLEG:2001:1 113: collection, share of the year, deduction of regional taxes
LEFT OUT RDLEG:2001:1 116: the list of infringements beyond wells, abstraction and discharge
LEFT OUT RDLEG:2001:1 117: valuation of the damage
LEFT OUT RDLEG:2001:1 dt-1: adjustment of the flow to real needs
LEFT OUT RDLEG:2001:1 dt-3-bis: course of the new concession, aquifers at risk
LEFT OUT RD:1986:849 9: preferential flow zone and floods, change of the width of the police zone
LEFT OUT RD:1986:849 78: which works need leave and for which a statement is enough (article 78 bis), reports on plans
LEFT OUT RD:1986:849 85: contents of the notice
LEFT OUT RD:1986:849 87: documents
LEFT OUT RD:1986:849 184: harm to older wells, research permits, documents
LEFT OUT RD:1986:849 315: infringements other than abstraction and discharge
LEFT OUT RD:1986:849 316: infringements other than abstraction and discharge
LEFT OUT RD:1986:849 317: infringements of article 116.g, graded by harm to the order of the domain
LEFT OUT RD:1986:849 343: agreements inside a user community
LEFT OUT RD:1986:849 344: the rest of the contents of the contract, remarks of the user communities
LEFT OUT RD:1986:849 345: maximum price, correction of the mean
-/

namespace SpanishLaw.Public.Water

open SpanishLaw.Core

/-! ## Banks -/

inductive BankZone where
  | servitude | police | outside
  deriving DecidableEq, Repr

/-- Zone by the distance from the channel. The first five metres are for public use; within the hundred the use of the land is conditioned. Lakes and reservoirs have the same zones.
    [RDLEG:2001:1 art. 6] «A una zona de servidumbre de cinco metros de anchura, para uso público que se regulará reglamentariamente.» «A una zona de policía de 100 metros de anchura en la que se condicionará el uso del suelo y las actividades que se desarrollen.» [RDLEG:2001:1 art. 96] «En todo caso, las márgenes de lagos, lagunas y embalses quedarán sujetas a las zonas de servidumbre y policía fijadas para las corrientes de agua.» -/
def bankZone (distance : Nat) : BankZone :=
  if distance ≤ 5 then .servitude else if distance ≤ 100 then .police else .outside

/-- Works in the police zone, the servitude strip included, need leave or a responsible statement, besides every other licence. Free are the upkeep, repair and technical renewal of public networks of electronic communications.
    [RD:1986:849 art. 9] «deberá contar con la correspondiente autorización administrativa previa o declaración responsable ante el organismo de cuenca» «serán independientes de cualquier otra que haya de ser otorgada por los distintos órganos de las administraciones públicas» «sin perjuicio de los supuestos especiales regulados en este reglamento»
    [RD:1986:849 art. 78] «Se exceptúa de lo anterior las labores de mantenimiento, reparación y actualización tecnológica de redes públicas de comunicaciones electrónicas» -/
def worksNeedTitle (distance : Nat) (upkeepOfPublicNetwork : Bool) : Bool := decide (distance ≤ 100) && !upkeepOfPublicNetwork

theorem title_iff_in_zone (d : Nat) : worksNeedTitle d false = true ↔ bankZone d ≠ .outside := by
  simp only [worksNeedTitle, bankZone, Bool.not_false, Bool.and_true, decide_eq_true_eq]
  split
  · simp; omega
  · split <;> simp <;> omega

/-! ## Title for using water -/

inductive WaterUse where
  /-- drinking, bathing, household, watering cattle from surface water in its natural channel -/
  | common
  /-- navigation, ferries, any other that does not exclude others -/
  | specialCommon
  /-- rain water running or standing on the own land -/
  | ownRain
  /-- spring or groundwater of the own land; volume each year from all points of the holding; new works in water declared at risk -/
  | ownWell (yearlyVolume : Nat) (newWorksInWaterAtRisk : Bool)
  /-- any other use that excludes others -/
  | exclusive
  deriving DecidableEq, Repr

inductive UseTitle where
  | none
  | responsibleStatement
  /-- by law; the owner tells the basin body of it -/
  | byLawWithNotice
  | authorisation
  | concession
  deriving DecidableEq, Repr

/-- [RDLEG:2001:1 art. 50] «Todos pueden, sin necesidad de autorización administrativa y de conformidad con lo que dispongan las Leyes y Reglamentos, usar de las aguas superficiales, mientras discurren por sus cauces naturales, para beber, bañarse y otros usos domésticos, así como para abrevar el ganado.»
    [RDLEG:2001:1 art. 51] «requerirá previa declaración responsable» «que no excluya la utilización del recurso por terceros»
    [RDLEG:2001:1 art. 54] «El propietario de una finca puede aprovechar las aguas pluviales que discurran por ella y las estancadas, dentro de sus linderos» «cuando el volumen total anual no sobrepase los 7.000 metros cúbicos» «no podrán realizarse nuevas obras de las amparadas por este apartado sin la correspondiente autorización»
    [RD:1986:849 art. 85] «el propietario de la finca o, en su nombre, el que ejercite el derecho reconocido en el artículo anterior, viene obligado a comunicar al Organismo de cuenca las características de la utilización que se pretende»
    [RDLEG:2001:1 art. 59] «Todo uso privativo de las aguas no incluido en el artículo 54 requiere concesión administrativa.» -/
def titleFor : WaterUse → UseTitle
  | .common => .none
  | .specialCommon => .responsibleStatement
  | .ownRain => .byLawWithNotice
  | .ownWell v risk => if 7000 < v then .concession else (if risk then .authorisation else .byLawWithNotice)
  | .exclusive => .concession

/-- The limit is for the holding, not for each well: two wells of 4 000 need a concession, and for the whole volume.
    [RD:1986:849 art. 87] «el derecho de utilización queda limitado a un volumen máximo anual de 7.000 metros cúbicos, aunque sean más de uno los puntos de derivación o extracción dentro del mismo predio» «el propietario del predio solicitará la concesión de la totalidad de aquél» -/
def holdingTitle (wells : List Nat) (risk : Bool) : UseTitle := titleFor (.ownWell wells.sum risk)

theorem limit_is_for_the_holding :
    holdingTitle [4000] false = .byLawWithNotice ∧ holdingTitle [4000, 4000] false = .concession ∧
    holdingTitle [3500, 3500] false = .byLawWithNotice ∧ holdingTitle [3500, 3500] true = .authorisation := by decide

/-- A well more never frees from the concession. -/
theorem more_wells_no_escape (w : Nat) (ws : List Nat) (r r' : Bool) (h : holdingTitle ws r = .concession) :
    holdingTitle (w :: ws) r' = .concession := by
  by_cases c : 7000 < ws.sum
  · have k : 7000 < (w :: ws).sum := by rw [List.sum_cons]; omega
    simp only [holdingTitle, titleFor, k, ite_true]
  · cases r <;> simp [holdingTitle, titleFor, c] at h

/-- The water of the own land stays on that land. [RD:1986:849 art. 84] «no podrán utilizarse en finca distinta de aquellas en las que nacen, discurren o están estancadas» -/
def mayUseOwnWater (sameHolding : Bool) : Bool := sameHolding

/-- A well in the police zone needs leave in every case. [RD:1986:849 art. 87] «Cuando el pozo se situase en la zona de policía de las márgenes, será necesario, en todo caso, solicitar autorización del organismo de cuenca» -/
def wellNeedsLeave (yearlyVolume : Nat) (risk : Bool) (distanceToChannel : Nat) : Bool :=
  decide (distanceToChannel ≤ 100) || decide (titleFor (.ownWell yearlyVolume risk) ≠ .byLawWithNotice)

/-- A special common use is declared fifteen days before. [RDLEG:2001:1 art. 51] «deberá presentarse con un periodo mínimo de antelación de quince días» -/
def statementInTime (presented start : Date) : Bool := decide (presented.addDays 15 ≤ start)

/-- Long use never gives the right. [RDLEG:2001:1 art. 52] «No podrá adquirirse por prescripción el derecho al uso privativo del dominio público hidráulico.» «se adquiere por disposición legal o por concesión administrativa» -/
def rightByLongUse (_years : Nat) : Bool := false

/-! ### Distance between wells -/

inductive Soil where
  | urban | developable | rural
  deriving DecidableEq, Repr

/-- Minimum distance for wells under article 54.2 when the plan of the basin has none; peak flow in cubic centimetres per second (10⁻⁶ m³/s; 0,15 litres are 150). `none`: no rule in the words.
    [RD:1986:849 art. 87] «las distancias mínimas entre éstos o entre pozos y manantial, serán las que señale el plan hidrológico de la demarcación hidrográfica y en su defecto, para caudales máximos instantáneos inferiores a 0,15 litros/segundo, la de diez metros en suelo urbano, de veinte metros en suelo no urbanizable, y de cien metros en caso de caudales superiores al mencionado» -/
def wellDistance (plan : Option Nat) (flow : Nat) (soil : Soil) : Option Nat :=
  match plan with
  | some d => some d
  | none =>
      if flow < 150 then (match soil with | .urban => some 10 | .rural => some 20 | .developable => none)
      else if 150 < flow then some 100 else none

/-- FINDING: without a plan the regulation has no distance for a flow of exactly 0,15 litres a second (neither below nor above), and none for small wells on developable land (*suelo urbanizable*). -/
theorem well_distance_gaps (s : Soil) : wellDistance none 150 s = none ∧ wellDistance none 100 .developable = none := by
  cases s <;> decide

/-- Wells under a concession, without a rule in the plan: 100 metres from older wells and springs, unless their holder agrees or, by way of exception, it is proved that they do not suffer. If they suffer after all, the new well given on that proof is closed without compensation.
    [RD:1986:849 art. 184] «A falta de definición en el Plan Hidrológico, la distancia entre los nuevos pozos y los existentes o manantiales no podrá ser inferior a 100 metros sin el permiso del titular del aprovechamiento preexistente legalizado.» «si el interesado acredita la no afección a los aprovechamientos anteriores legalizados» «resultaren afectados los aprovechamientos anteriores, se clausurará el nuevo sin derecho a indemnización» -/
def concessionWellAllowed (distance : Nat) (olderHolderAgrees noHarmProved : Bool) : Bool :=
  decide (100 ≤ distance) || olderHolderAgrees || noHarmProved

/-! ## Concession -/

/-- Order of uses when the plan of the basin has none. [RDLEG:2001:1 art. 60] «se observará, a efectos de su otorgamiento, el orden de preferencia que se establezca en el Plan Hidrológico de la demarcación hidrográfica correspondiente» «A falta de dicho orden de preferencia regirá con carácter general el siguiente» «Abastecimiento de población» «Regadíos y usos agrarios.» «Almacenamiento hidráulico de energía.» «Usos industriales para producción de energía eléctrica.» «Otros usos industriales no incluidos en los apartados anteriores.» «Acuicultura.» «Usos recreativos.» «Navegación y transporte acuático.» «Otros aprovechamientos.» -/
inductive Purpose where
  | townSupply | irrigation | energyStorage | electricity | otherIndustry | aquaculture | recreation | navigation | other
  deriving DecidableEq, Repr

/-- Place in the statutory order; 1 comes first. -/
def Purpose.place : Purpose → Nat
  | .townSupply => 1 | .irrigation => 2 | .energyStorage => 3 | .electricity => 4 | .otherIndustry => 5
  | .aquaculture => 6 | .recreation => 7 | .navigation => 8 | .other => 9

/-- An order of a plan is lawful if town supply stays first and energy storage before the other industrial uses. [RDLEG:2001:1 art. 60] «deberá respetar en todo caso la supremacía del uso consignado en el apartado 1.º de la precedente enumeración, y la prioridad del uso de almacenamiento hidráulico de energía frente al resto de usos industriales» -/
def planOrderLawful (order : Purpose → Nat) : Bool :=
  [Purpose.irrigation, .energyStorage, .electricity, .otherIndustry, .aquaculture, .recreation, .navigation, .other].all
      (fun p => decide (order .townSupply < order p)) &&
    decide (order .energyStorage < order .electricity) && decide (order .energyStorage < order .otherIndustry)

theorem statutory_order_is_lawful : planOrderLawful Purpose.place = true := by decide

/-- A plan may put industry before irrigation, but not before the towns. -/
theorem plan_may_reorder :
    planOrderLawful (fun p => match p with | .irrigation => 7 | .recreation => 2 | q => q.place) = true ∧
    planOrderLawful (fun p => match p with | .irrigation => 1 | .townSupply => 2 | q => q.place) = false := by decide

/-- A concession can be expropriated for a use that comes before it in the plan. [RDLEG:2001:1 art. 60] «Toda concesión está sujeta a expropiación forzosa, de conformidad con lo dispuesto en la legislación general sobre la materia, a favor de otro aprovechamiento que le preceda según el orden de preferencia establecido en el Plan Hidrológico de la demarcación hidrográfica.» -/
def expropriableFor (planOrder : Purpose → Nat) (held wanted : Purpose) : Bool := decide (planOrder wanted < planOrder held)

theorem town_supply_is_safe (order : Purpose → Nat) (h : planOrderLawful order = true) (p : Purpose) :
    expropriableFor order .townSupply p = false := by
  simp only [planOrderLawful, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at h
  cases p <;> simp [expropriableFor] <;> omega

/-- Term in years. [RDLEG:2001:1 art. 59] «con carácter temporal y plazo no superior a setenta y cinco años» «Su otorgamiento será discrecional, pero toda resolución será motivada y adoptada en función del interés público.» -/
def concessionTermValid (years : Nat) : Bool := decide (0 < years) && decide (years ≤ 75)

/-- What the concession does not give. [RDLEG:2001:1 art. 59] «sin que el título concesional garantice la disponibilidad de los caudales concedidos» [RDLEG:2001:1 art. 61] «Toda concesión se entenderá hecha sin perjuicio de tercero.» -/
def concessionGuaranteesWater : Bool := false

/-- Extension for necessary works that cannot be written off in the time left: as long as the works need, ten years at most, once. `none`: no extension.
    [RDLEG:2001:1 art. 59] «Cuando para la normal utilización de una concesión fuese absolutamente necesaria la realización de determinadas obras, cuyo coste no pueda ser amortizado dentro del tiempo que falta por transcurrir hasta el final del plazo de la concesión, éste podrá prorrogarse por el tiempo preciso para que las obras puedan amortizarse, con un límite máximo de diez años y por una sola vez, siempre que dichas obras no se opongan al Plan Hidrológico correspondiente y se acrediten por el concesionario los perjuicios que se le irrogarían en caso contrario.» -/
def maxExtension (yearsLeft yearsToWriteOff : Nat) (absolutelyNecessary againstPlan harmProved extendedBefore : Bool) : Option Nat :=
  if absolutelyNecessary && !againstPlan && harmProved && !extendedBefore && decide (yearsLeft < yearsToWriteOff) then
    some (min 10 (yearsToWriteOff - yearsLeft))
  else none

/-- No concession lasts more than 85 years, whatever the works. -/
theorem never_more_than_85 (term l w e : Nat) (n p h x : Bool) (ht : concessionTermValid term = true)
    (he : maxExtension l w n p h x = some e) : term + e ≤ 85 := by
  simp only [concessionTermValid, Bool.and_eq_true, decide_eq_true_eq] at ht
  simp only [maxExtension] at he
  split at he
  · simp only [Option.some.injEq] at he
    omega
  · simp at he

/-- The old holder may ask for a new concession for the same use only for irrigation and town supply, in the hearing on the extinction or in the last five years; there is then no competition of projects, if the plan allows it.
    [RDLEG:2001:1 art. 53] «Cuando el destino dado a las aguas concedidas fuese el riego o el abastecimiento de población, el titular de la concesión podrá obtener una nueva con el mismo uso y destino para las aguas, debiendo formular la solicitud en el trámite de audiencia previa en el expediente de declaración de extinción o durante los últimos cinco años de la vigencia de aquella.» «excluyendo el trámite de proyectos en competencia» -/
def mayAskNewConcession (p : Purpose) (inHearing : Bool) (asked expiry : Date) : Bool :=
  (decide (p = .townSupply) || decide (p = .irrigation)) &&
    (inHearing || (decide (expiry ≤ asked.addYears 5) && decide (asked ≤ expiry)))

/-- Irrigation, in the last five years: yes; a factory: no; irrigation six years before: too early. -/
theorem new_concession_examples :
    mayAskNewConcession .irrigation false ⟨2026, 6, 1⟩ ⟨2031, 6, 1⟩ = true ∧
    mayAskNewConcession .otherIndustry false ⟨2026, 6, 1⟩ ⟨2031, 6, 1⟩ = false ∧
    mayAskNewConcession .irrigation false ⟨2025, 5, 31⟩ ⟨2031, 6, 1⟩ = false := by decide

/-- Who may ask for the new concession of irrigation water. In the regime of public service it is the owners of the land, not the holder.
    [RDLEG:2001:1 art. 62] «El titular de una concesión para riego en régimen de servicio público, no podrá beneficiarse de lo previsto en el artículo 55.3, correspondiendo a los titulares de la superficie regada el derecho a instar una nueva concesión, en los términos de dicho apartado.» -/
inductive Claimant where
  | holder | ownersOfIrrigatedLand
  deriving DecidableEq, Repr
def newConcessionClaimant (publicService : Bool) : Claimant := if publicService then .ownersOfIrrigatedLand else .holder

/-- Article 55.3, by its present words. [RDLEG:2001:1 art. 55] «podrán otorgarse concesio nes a precario que no consolidarán derecho alguno» -/
inductive ParagraphSubject where
  | newConcessionAtTheEnd | precariousConcession
  deriving DecidableEq, Repr
def subjectOf : Nat × Nat → Option ParagraphSubject
  | (53, 3) => some .newConcessionAtTheEnd
  | (55, 3) => some .precariousConcession
  | _ => none

/-- FINDING: article 62.3 refers to article 55.3 for the right to a new concession, but 55.3 is on precarious concessions; the right stands in article 53.3. The reading above takes the reference as one to 53.3. -/
theorem reference_of_62_3_is_wrong : subjectOf (55, 3) ≠ some .newConcessionAtTheEnd ∧ subjectOf (53, 3) = some .newConcessionAtTheEnd := by decide

/-- Works inside the public water domain go to the administration without payment at the end. [RDLEG:2001:1 art. 53] «revertirán a la Administración competente gratuitamente y libres de cargas cuantas obras hubieran sido construidas dentro del dominio público hidráulico para la explotación del aprovechamiento, sin perjuicio del cumplimiento de las condiciones estipuladas en el documento concesional» -/
def worksRevertFree (insidePublicDomain : Bool) : Bool := insidePublicDomain

/-- Irrigation: the holder of the concession must own the land, but for user communities and public service. [RDLEG:2001:1 art. 61] «Cuando el destino de las aguas fuese el riego, el titular de la concesión deberá serlo también de las tierras a las que el agua vaya destinada, sin perjuicio de las concesiones otorgadas a las comunidades de usuarios y de lo que se establece en el artículo siguiente.» [RDLEG:2001:1 art. 62] «siempre que el peticionario acredite previamente que cuenta con la conformidad de los titulares que reunieran la mitad de la superficie de dichas tierras» -/
def irrigationHolderValid (ownsLand userCommunity publicService : Bool) (agreeingArea area : Nat) : Bool :=
  ownsLand || userCommunity || (publicService && decide (area ≤ 2 * agreeingArea))

/-- The water keeps its use and, in irrigation, its land; the lease of rights is the exception (`underLease`: an authorised one). [RDLEG:2001:1 art. 61] «El agua que se conceda quedará adscrita a los usos indicados en el título concesional, sin que pueda ser aplicada a otros distintos, ni a terrenos diferentes si se tratase de riegos, con la excepción de lo previsto en el artículo 67.» -/
def applicationLawful (sameUse irrigation sameLand underLease : Bool) : Bool :=
  underLease || (sameUse && (!irrigation || sameLand))

/-! ### Transfer, change, revision, lapse -/

inductive Requirement where
  | priorAuthorisation | proofOfTheTransfer
  deriving DecidableEq, Repr

/-- Sale of the right as a whole or in part, or a charge on it. [RDLEG:2001:1 art. 63] «La transmisión total o parcial de los aprovechamientos de agua que impliquen un servicio público o la constitución de gravámenes sobre los mismos requerirá autorización administrativa previa.» «En los demás casos sólo será necesario acreditar de modo fehaciente, en el plazo y forma que reglamentariamente se establezca, la transferencia o la constitución del gravamen.» -/
def transferRequirement (publicService : Bool) : Requirement :=
  if publicService then .priorAuthorisation else .proofOfTheTransfer

/-- Every change of volume, flow, intake, purpose or irrigated area needs leave of the body that granted the concession. [RDLEG:2001:1 art. 64] «Toda modificación de las características de una concesión requerirá previa autorización administrativa del mismo órgano otorgante.» -/
def changeNeedsLeave (changes : Nat) : Bool := decide (0 < changes)

inductive RevisionGround where
  | circumstancesChanged | forceMajeure | adaptationToPlan
  /-- town supply or irrigation that can do with less water -/
  | saving
  deriving DecidableEq, Repr

/-- [RDLEG:2001:1 art. 65] «Cuando de forma comprobada se hayan modificado los supuestos determinantes de su otorgamiento.» «En casos de fuerza mayor, a petición del concesionario.» «Cuando lo exija su adecuación a los Planes Hidrológicos.» «puede cumplirse con una menor dotación o una mejora de la técnica de utilización del recurso» «no otorgará al concesionario derecho a compensación económica alguna» «Sólo en el caso señalado en el párrafo c) del apartado 1, el concesionario perjudicado tendrá derecho a indemnización, de conformidad con lo dispuesto en la legislación general de expropiación forzosa.» -/
def revisionCompensated (g : RevisionGround) : Bool := decide (g = .adaptationToPlan)

def revisionOpen (g : RevisionGround) (p : Purpose) (askedByHolder : Bool) : Bool :=
  match g with
  | .forceMajeure => askedByHolder
  | .saving => decide (p = .townSupply) || decide (p = .irrigation)
  | _ => true

/-- The irrigator loses water without payment for saving, with payment for the plan; the factory is out of reach of the first ground. -/
theorem revision_examples :
    revisionOpen .saving .irrigation false = true ∧ revisionCompensated .saving = false ∧
    revisionCompensated .adaptationToPlan = true ∧ revisionOpen .saving .otherIndustry false = false := by decide

/-- The right may be declared lapsed (it does not lapse by itself): breach of an essential condition or term, or three years on end without use for which the holder answers. Water leased to another counts as used.
    [RDLEG:2001:1 art. 66] «Las concesiones podrán declararse caducadas por incumplimiento de cualquiera de condiciones esenciales o plazos en ella previstos.» «cualquiera que sea el título de su adquisición, podrá declararse caducado por la interrupción permanente de la explotación durante tres años consecutivos siempre que aquélla sea imputable al titular» [RDLEG:2001:1 art. 69] «Los caudales que sean objeto de cesión se computarán como de uso efectivo de la concesión a los efectos de evitar la posible caducidad del título concesional del cedente.» -/
def mayDeclareLapsed (essentialBreach : Bool) (yearsUnused : Nat) (holderAnswers leased : Bool) : Bool :=
  essentialBreach || (decide (3 ≤ yearsUnused) && holderAnswers && !leased)

theorem lapse_examples :
    mayDeclareLapsed false 3 true false = true ∧ mayDeclareLapsed false 2 true false = false ∧
    mayDeclareLapsed false 5 false false = false ∧ mayDeclareLapsed false 5 true true = false ∧
    mayDeclareLapsed true 0 false true = true := by decide

/-! ## Lease of rights (*cesión de derechos*) -/

/-- Right of the one who gives (`from`) or takes (`to`) the water. -/
structure LeaseRequest where
  temporary : Bool
  /-- the taker holds a concession or another right to private use -/
  takerHoldsRight : Bool
  /-- place of both uses in the order that applies; 1 comes first -/
  giverPlace : Nat
  takerPlace : Nat
  /-- expressly allowed by the minister, for a time, for reasons of general interest -/
  ministerException : Bool
  giverConsumptive : Bool
  takerConsumptive : Bool
  /-- precarious, special authorisation, extinction pending, or no lawful metering -/
  giverExcluded : Bool
  /-- each of the two has his right entered in the register of waters (*Registro de Aguas*) -/
  bothRegistered : Bool
  /-- the giver used the water at some time in the three years before the lease -/
  giverUsedInLastThreeYears : Bool
  /-- cubic metres each year -/
  volume : Nat
  /-- really used, as a mean -/
  usedVolume : Nat
  grantedVolume : Nat
  written : Bool
  /-- between irrigators the plots of both are named -/
  bothIrrigate : Bool
  plotsNamed : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2001:1 art. 67] «podrán ceder con carácter temporal a otro concesionario o titular de derecho de igual o mayor rango según el orden de preferencia establecido en el Plan Hidrológico de la cuenca correspondiente o, en su defecto, en el artículo 60 de la presente Ley, previa autorización administrativa, la totalidad o parte de los derechos de uso que les correspondan» «Los concesionarios o titulares de derechos de usos privativos de carácter no consuntivo no podrán ceder sus derechos para usos que no tengan tal consideración.» «el Ministro de Medio Ambiente podrá autorizar expresamente, con carácter temporal y excepcional, cesiones de derechos de uso del agua que no respeten las normas sobre prelación de usos»
    [RDLEG:2001:1 art. 68] «deberán ser formalizados por escrito» «deberá constar en el contrato la identificación expresa de los predios que el cedente renuncia a regar o se compromete a regar con menos dotación»
    [RDLEG:2001:1 art. 69] «en ningún caso podrá superar al realmente utilizado por el cedente» «sin que en ningún caso pueda cederse un caudal superior al concedido» [RD:1986:849 art. 345] «Se tendrán en cuenta los valores del volumen realmente utilizado durante los cinco últimos años.»
    [RD:1986:849 art. 343] «Los titulares de concesiones o autorizaciones concedidas a precario.» «Los titulares de concesiones que tengan un expediente de extinción del derecho en tramitación, hasta que se dicte la correspondiente resolución del citado expediente.»
    [RD:1986:849 art. 344] «del uso efectivo del agua en algún momento de los tres años anteriores a la fecha de la cesión de derechos» [RD:1986:849 art. 348] «denegará la autorización cuando el cedente o el cesionario no tengan debidamente inscrito su derecho legítimo al uso privativo del agua» -/
def LeaseRequest.lawful (r : LeaseRequest) : Bool :=
  r.temporary && r.takerHoldsRight && (decide (r.takerPlace ≤ r.giverPlace) || r.ministerException) &&
    (r.giverConsumptive || !r.takerConsumptive) && !r.giverExcluded &&
    r.bothRegistered && r.giverUsedInLastThreeYears && decide (r.volume ≤ r.usedVolume) && decide (r.volume ≤ r.grantedVolume) &&
    r.written && (!r.bothIrrigate || r.plotsNamed)

/-- Holders of old private waters in the catalogue must first turn their right into a concession. [RD:1986:849 art. 343] «Los titulares de derechos incluidos en el catálogo de aprovechamientos de aguas privadas no pueden acogerse a lo establecido en este capítulo, salvo que previamente transformen su derecho en una concesión de aguas públicas» -/
def catalogueHolderMayLease (turnedIntoConcession : Bool) : Bool := turnedIntoConcession

/-- Irrigator to town: yes. Town to irrigator: only by the minister. Hydropower to irrigation: never, not even by the minister. Water that was never used, or a right that is not in the register, cannot be leased. -/
def sampleLease : LeaseRequest :=
  ⟨true, true, 2, 1, false, true, true, false, true, true, 50000, 60000, 80000, true, false, false⟩
theorem lease_examples :
    sampleLease.lawful = true ∧
    ({ sampleLease with giverPlace := 1, takerPlace := 2 } : LeaseRequest).lawful = false ∧
    ({ sampleLease with giverPlace := 1, takerPlace := 2, ministerException := true } : LeaseRequest).lawful = true ∧
    ({ sampleLease with giverPlace := 4, takerPlace := 2, giverConsumptive := false, ministerException := true } : LeaseRequest).lawful = false ∧
    ({ sampleLease with volume := 70000 } : LeaseRequest).lawful = false ∧
    ({ sampleLease with bothRegistered := false } : LeaseRequest).lawful = false := by decide

/-- No lawful lease moves more water than the giver really used. -/
theorem lease_bounded_by_use (r : LeaseRequest) (h : r.lawful = true) : r.volume ≤ min r.usedVolume r.grantedVolume := by
  simp only [LeaseRequest.lawful, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The minister's exception lifts only the order of uses. -/
theorem minister_lifts_only_the_order (r : LeaseRequest) (h : r.ministerException = true)
    (k : ({ r with takerPlace := 0 } : LeaseRequest).lawful = false) : r.lawful = false := by
  cases hl : r.lawful with
  | false => rfl
  | true =>
      simp only [LeaseRequest.lawful, h, Bool.or_true, Bool.and_true] at hl k
      rw [hl] at k; exact absurd k (by simp)

/-- The copy goes to the basin body and to the user communities within fifteen days of the signature. Reading adopted: a term before the administration, so working days. [RDLEG:2001:1 art. 68] «mediante el traslado de la copia del contrato, en el plazo de quince días desde su firma» -/
def copyDue (p : Place) (signed : Date) : Date := adminDaysExpiry p signed 15

/-- Last day for the basin body to object. [RD:1986:849 art. 347] «Dicho plazo será de un mes cuando se trate de cesiones entre miembros de la misma comunidad de usuarios.» [RDLEG:2001:1 art. 68] «en el plazo de un mes a contar desde la notificación efectuada al Organismo de cuenca, si éste no formula oposición cuando se trate de cesiones entre miembros de la misma comunidad de usuarios, y en el plazo de dos meses en el resto de los casos» -/
def objectionUntil (p : Place) (told : Date) (sameCommunity : Bool) : Date :=
  adminExpiry p told (.months (if sameCommunity then 1 else 2))

inductive LeaseState where
  | pending | authorised | refused | takenByBasinBody
  deriving DecidableEq, Repr

inductive BasinAnswer where
  | authorises | refuses | preempts
  deriving DecidableEq, Repr

/-- State of the lease on a day, from what was decided and notified by then. Silence authorises, but refuses if the water passes between basins of different plans.
    [RDLEG:2001:1 art. 68] «Se entenderán autorizados, sin que hasta entonces produzcan efectos entre las partes» «mediante resolución motivada, dictada y notificada en el plazo señalado» «También podrá ejercer en ese plazo un derecho de adquisición preferente del aprovechamiento de los caudales a ceder» [RDLEG:2001:1 art. 72] «que implique el uso de infraestructuras que interconectan territorios de distintos Planes Hidrológicos de cuenca» «Se entenderán desestimadas las solicitudes de cesión una vez transcurridos los plazos previstos sin haberse notificado la resolución administrativa.» -/
def leaseState (p : Place) (told : Date) (sameCommunity betweenBasins : Bool) (answer : Option (BasinAnswer × Date)) (today : Date) : LeaseState :=
  let silence : LeaseState :=
    if today ≤ objectionUntil p told sameCommunity then .pending else if betweenBasins then .refused else .authorised
  match answer with
  | some (a, d) =>
      if d ≤ today ∧ (d ≤ objectionUntil p told sameCommunity) then
        (match a with | .authorises => .authorised | .refuses => .refused | .preempts => .takenByBasinBody)
      else silence
  | none => silence

/-- The parties are bound by their lease only from the authorisation on. -/
def leaseEffective (s : LeaseState) : Bool := decide (s = .authorised)

/-- Two farmers of one community, told on 2 March 2026: authorised after one month. Others wait two. A refusal that comes late does not count; between basins silence refuses. -/
theorem silence_examples :
    leaseState .plain ⟨2026, 3, 2⟩ true false none ⟨2026, 4, 10⟩ = .authorised ∧
    leaseState .plain ⟨2026, 3, 2⟩ false false none ⟨2026, 4, 10⟩ = .pending ∧
    leaseState .plain ⟨2026, 3, 2⟩ false false (some (.refuses, ⟨2026, 5, 20⟩)) ⟨2026, 6, 1⟩ = .authorised ∧
    leaseState .plain ⟨2026, 3, 2⟩ false false (some (.refuses, ⟨2026, 4, 20⟩)) ⟨2026, 6, 1⟩ = .refused ∧
    leaseState .plain ⟨2026, 3, 2⟩ false true none ⟨2026, 6, 1⟩ = .refused := by decide

/-- Pre-emption costs the compensation of the contract, paid within three months; a contract without one (0) leaves nothing to pay. [RD:1986:849 art. 349] «Si el contrato incluye una compensación económica, la adquisición queda condicionada al abono por el Organismo de cuenca al cedente de una cantidad igual, en un plazo de tres meses, a partir del acuerdo de adquisición» -/
def preemptionPrice (contractPrice : NatCents) : NatCents := contractPrice
def preemptionPaidUntil (p : Place) (decided : Date) : Date := adminExpiry p decided (.months 3)

/-- The lease ends with the term agreed or, by itself, with the right of the giver. [RDLEG:2001:1 art. 53] «En todo caso, la extinción del derecho al uso privativo del cedente implicará automáticamente la resolución del contrato de cesión.» -/
def leaseEnd (agreed giverRightEnds : Date) : Date := if agreed ≤ giverRightEnds then agreed else giverRightEnds

/-- A lease without leave or against these rules can cost the giver the concession itself, besides the fine. [RDLEG:2001:1 art. 67] «El incumplimiento de los requisitos establecidos en esta sección será causa para acordar la caducidad del derecho concesional del cedente.» «Los adquirentes de los derechos dimanantes de la cesión se subrogarán en las obligaciones que correspondan al cedente ante el Organismo de cuenca respecto al uso del agua.» [RD:1986:849 art. 343] «sin perjuicio de la caducidad del derecho concesional del cedente» -/
def giverMayLoseConcession (r : LeaseRequest) (authorised : Bool) : Bool := !(r.lawful && authorised)

/-! ## User communities -/

/-- Debts for upkeep and distribution follow the land: the new owner bears them and may be cut off until they are paid.
    [RDLEG:2001:1 art. 83] «gravarán la finca o industria en cuyo favor se realizaron, pudiendo la comunidad de usuarios exigir su importe por la vía administrativa de apremio, y prohibir el uso del agua mientras no se satisfagan, aun cuando la finca o industria hubiese cambiado de dueño» -/
def mayCutWater (unpaid : NatCents) (_ownerChanged : Bool) : Bool := decide (0 < unpaid)

theorem buyer_no_better_than_seller (u : NatCents) : mayCutWater u true = mayCutWater u false := rfl

/-! ## Discharge -/

inductive DischargeAuthority where
  | waterAdministration | regionOrTown
  deriving DecidableEq, Repr

/-- Whoever discharges into the domain without leave acts against the law; into the public sewer the region or the town decides.
    [RDLEG:2001:1 art. 100] «Queda prohibido, con carácter general, el vertido directo o indirecto de aguas y de productos residuales susceptibles de contaminar las aguas continentales o cualquier otro elemento del dominio público hidráulico, salvo que se cuente con la previa autorización administrativa.» [RDLEG:2001:1 art. 101] «salvo en los casos de vertidos efectuados en cualquier punto de la red de alcantarillado o de colectores gestionados por las Administraciones autonómicas o locales o por entidades dependientes de las mismas, en los que la autorización corresponderá al órgano autonómico o local competente» -/
def dischargeAuthority (intoPublicSewer : Bool) : DischargeAuthority :=
  if intoPublicSewer then .regionOrTown else .waterAdministration

/-- Five years at most, renewable while the quality rules are met. [RDLEG:2001:1 art. 101] «Las autorizaciones de vertido tendrán un plazo máximo de vigencia de cinco años, renovables sucesivamente, siempre que cumplan las normas de calidad y objetivos ambientales exigibles en cada momento.» -/
def dischargeTermValid (years : Nat) : Bool := decide (0 < years) && decide (years ≤ 5)

inductive WasteWater where
  | urban | industrial
  deriving DecidableEq, Repr

/-- Basic price in 1/100 000 of a euro for each cubic metre. [RDLEG:2001:1 art. 113] «El precio básico por metro cúbico se fija en 0,01751 euros para el agua residual urbana y en 0,04377 euros para el agua residual industrial.» «Estos precios básicos podrán revisarse periódicamente en las Leyes de Presupuestos Generales del Estado.» -/
def basicPrice : WasteWater → Nat
  | .urban => 1751 | .industrial => 4377

/-- Charge for a full year, exact, in 1/10 000 000 of a euro; the coefficient in hundredths, at most 500; the volume is the authorised one less the water really used again. `none`: coefficient not allowed.
    [RDLEG:2001:1 art. 113] «será el producto del volumen de vertido autorizado por el precio unitario de control de vertido» «Se descontará en el cálculo del importe del canon de control de vertidos el volumen de agua que haya sido efectivamente reutilizado durante el período impositivo.» «El coeficiente de mayoración del precio básico no podrá ser superior a 5.» -/
def dischargeCharge (w : WasteWater) (authorised reused coefficient : Nat) : Option Nat :=
  if coefficient ≤ 500 then some ((authorised - reused) * basicPrice w * coefficient) else none

/-- 100 000 m³ of industrial water, coefficient 1: 4 377 euros; half of it used again: 2 188,50. -/
theorem charge_examples :
    dischargeCharge .industrial 100000 0 100 = some (4377 * 10000000) ∧
    dischargeCharge .industrial 100000 50000 100 = some (218850 * 100000) ∧
    dischargeCharge .urban 100000 0 501 = none := by decide

/-- Water used again never raises the charge. -/
theorem reuse_lowers_charge (w : WasteWater) (v a b c x y : Nat) (h : a ≤ b)
    (hx : dischargeCharge w v a c = some x) (hy : dischargeCharge w v b c = some y) : y ≤ x := by
  simp only [dischargeCharge] at hx hy
  split at hx
  · rename_i hc
    rw [ite_eq_left hc] at hy
    simp only [Option.some.injEq] at hx hy
    subst hx; subst hy
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · simp at hx

/-- Discharge without leave: the sanction procedure and the charge for the years not barred by time are compulsory. The basin body may besides open the revocation of a leave whose conditions are broken, the legalisation of a discharge without leave, or, for especially grave cases, the loss of the concession.
    [RDLEG:2001:1 art. 105] «Incoar un procedimiento sancionador y de determinación del daño causado a la calidad de las aguas.» «Liquidará el canon de control de vertido, de conformidad con lo establecido en el artículo 113.» «Complementariamente, el Organismo de cuenca podrá acordar la iniciación de los siguientes procedimientos» «De autorización del vertido, si no la hubiera, cuando éste sea susceptible de legalización.» «De declaración de caducidad de la concesión de aguas en los casos especialmente cualificados de incumplimiento de las condiciones o de inexistencia de autorización, de los que resulten daños muy graves en el dominio público hidráulico.» «no darán derecho a indemnización» [RDLEG:2001:1 art. 113] «con independencia de la sanción que corresponda, el Organismo de cuenca liquidará el canon de control de vertidos por los ejercicios no prescritos» -/
inductive Measure where
  | sanctionProcedure | charge | revocation | legalisation | lapseOfConcession
  deriving DecidableEq, Repr
/-- Must the basin body take it, or may it? -/
def Measure.compulsory : Measure → Bool
  | .sanctionProcedure | .charge => true
  | _ => false
/-- Measures open against the discharge, the compulsory ones first. -/
def unlawfulDischarge (hasLeave canBeLegalised especiallyGrave veryGraveDamage : Bool) : List Measure :=
  [.sanctionProcedure, .charge] ++ (if hasLeave then [.revocation] else if canBeLegalised then [.legalisation] else []) ++
    (if especiallyGrave && veryGraveDamage then [.lapseOfConcession] else [])

/-- What is compulsory does not hang on the case. -/
theorem compulsory_in_every_case (a b c d : Bool) :
    (unlawfulDischarge a b c d).filter Measure.compulsory = [.sanctionProcedure, .charge] := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Paying the charge does not make the discharge lawful: the procedure is opened in every case. -/
theorem charge_and_sanction_together (a b c d : Bool) :
    Measure.charge ∈ unlawfulDischarge a b c d ∧ Measure.sanctionProcedure ∈ unlawfulDischarge a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## Infringements -/

inductive Grade where
  | minor | lessSerious | serious | verySerious
  deriving DecidableEq, Repr

/-- Grade of taking or discharging water without title or against its conditions, by the damage to the domain. `sanctionedBefore`: already fined for the same conduct, or work goes on against an order of the basin body; for abstraction only. `none`: no grade in the words.
    [RD:1986:849 art. 315] «cuando los daños derivados para el dominio público hidráulico no sean superiores a 3.000,00 euros» [RD:1986:849 art. 316] «siempre que los daños derivados para el dominio público hidráulico estén comprendidos entre 3.000,01 y 15.000,00 euros o hubiera sido previamente sancionado por esta conducta» «exista requerimiento previo del organismo de cuenca en contrario» [RD:1986:849 art. 317] «daños cuya valoración supere los 15.000,01 y los 150.000,00 euros, respectivamente» -/
def gradeOf (damage : NatCents) (abstraction sanctionedBefore : Bool) : Option Grade :=
  if euros 150000 < damage then some .verySerious
  else if euros 15000 + 1 < damage then some .serious
  else if damage ≤ euros 15000 ∧ (euros 3000 < damage ∨ (abstraction = true ∧ sanctionedBefore = true)) then some .lessSerious
  else if damage ≤ euros 3000 then some .minor
  else none

/-- FINDING: less serious damage ends at 15 000,00 euros and serious damage must exceed 15 000,01: damage of exactly 15 000,01 euros has no grade in the regulation. -/
theorem one_cent_without_grade : gradeOf (euros 15000 + 1) false false = none ∧
    gradeOf (euros 15000) false false = some .lessSerious ∧ gradeOf (euros 15000 + 2) false false = some .serious := by decide

/-- It is the only gap. -/
theorem only_gap (d : Nat) (a s : Bool) (h : gradeOf d a s = none) : d = 1500001 := by
  have e1 : euros 150000 = 15000000 := rfl
  have e2 : euros 15000 = 1500000 := rfl
  have e3 : euros 3000 = 300000 := rfl
  simp only [gradeOf, e1, e2, e3] at h
  by_cases h1 : (15000000 : Nat) < d
  · rw [ite_eq_left h1] at h; simp at h
  · rw [ite_eq_right h1] at h
    by_cases h2 : (1500000 + 1 : Nat) < d
    · rw [ite_eq_left h2] at h; simp at h
    · rw [ite_eq_right h2] at h
      split at h
      · simp at h
      · rename_i h3
        split at h
        · simp at h
        · rename_i h4
          have h4' : ¬ d ≤ (300000 : Nat) := h4
          have h3' : ¬ (d ≤ (1500000 : Nat) ∧ ((300000 : Nat) < d ∨ (a = true ∧ s = true))) := h3
          have : ¬ d ≤ (1500000 : Nat) := fun k => h3' ⟨k, Or.inl (by omega)⟩
          have h2' : ¬ (1500001 : Nat) < d := h2
          omega

inductive SanctioningBody where
  | basinBody | minister | councilOfMinisters
  deriving DecidableEq, Repr

/-- Lowest and highest fine. The act grades nothing itself: it leaves that to the regulation.
    [RDLEG:2001:1 art. 117] «Infracciones leves, multa de hasta 10.000,00 euros.» «Infracciones menos graves, multa de 10.000,01 a 50.000,00 euros.» «Infracciones graves, multa de 50.000,01 a 500.000,00 euros.» «Infracciones muy graves, multa de 500.000,01 a 1.000.000,00 euros.» [RD:1986:849 art. 318] «Infracciones leves, multa de hasta 10.000,00 euros.» -/
def Grade.fine : Grade → NatCents × NatCents
  | .minor => (0, euros 10000)
  | .lessSerious => (euros 10000 + 1, euros 50000)
  | .serious => (euros 50000 + 1, euros 500000)
  | .verySerious => (euros 500000 + 1, euros 1000000)

/-- [RDLEG:2001:1 art. 117] «La sanción de las infracciones leves y menos graves corresponderá al Organismo de cuenca.» «Será competencia del Ministro de Medio Ambiente la sanción de las infracciones graves y quedará reservada al Consejo de Ministros la imposición de multas por infracciones muy graves.» -/
def Grade.body : Grade → SanctioningBody
  | .minor | .lessSerious => .basinBody
  | .serious => .minister
  | .verySerious => .councilOfMinisters

/-- Accomplices: one to two thirds of the fine of the author. [RD:1986:849 art. 318] «Los cómplices y encubridores podrán ser sancionados con multas que oscilarán entre el tercio y los dos tercios de las que correspondan a los autores de la infracción.» -/
def accompliceFine (author : NatCents) : NatCents × NatCents := (author / 3, 2 * author / 3)

/-- A second unlawful abstraction without any damage is already fined from 10 000,01 euros; a second discharge is not. -/
theorem repeated_abstraction :
    (gradeOf 0 true true).map (·.fine) = some (euros 10000 + 1, euros 50000) ∧
    (gradeOf 0 false true).map (·.fine) = some (0, euros 10000) := by decide

/-- An illegal well or abstraction: four persons answer, the owner of the land also when he drilled nothing. Jointly, if their shares cannot be told apart.
    [RDLEG:2001:1 art. 116] «El titular del terreno, el promotor de la captación, el empresario que ejecuta la obra y el técnico director de la misma.» «La responsabilidad será solidaria cuando sean varios los responsables y no sea posible determinar el grado de participación de cada uno de ellos en la comisión de la infracción.» «La apertura de pozos y la instalación en los mismos de instrumentos para la extracción de aguas subterráneas sin disponer previamente de concesión o autorización del Organismo de cuenca para la extracción de las aguas.» -/
inductive WellRole where
  | landowner | promoter | contractor | technicalDirector | neighbour
  deriving DecidableEq, Repr
def WellRole.liable : WellRole → Bool
  | .neighbour => false
  | _ => true
def jointlyLiable (persons : Nat) (sharesKnown : Bool) : Bool := decide (2 ≤ persons) && !sharesKnown

/-- The duty to restore outlives the fine: fifteen years. [RD:1986:849 art. 327] «La obligación de reponer las cosas a su estado primitivo o de reparar los daños causados al dominio público prescribirá a los quince años.» -/
def restorationUntil (damage : Date) : Date := civilExpiry damage (.years 15)

/-! ## Old rights -/

/-- Rights of before the act of 1985.
    [RDLEG:2001:1 art. dt-1] «durante un plazo máximo de setenta y cinco años a partir de la entrada en vigor de la misma, de no fijarse en su título otro menor»
    [RDLEG:2001:1 art. dt-2] «les será respetado dicho régimen por un plazo máximo de cincuenta años, a contar desde el 1 de enero de 1986» «tendrán derecho preferente para la obtención de la correspondiente concesión administrativa»
    [RDLEG:2001:1 art. dt-3] «durante un plazo de cincuenta años a contar desde el 1 de enero de 1986» «mantendrán su titularidad en la misma forma que hasta ahora, pero no podrán gozar de la protección administrativa que se deriva de la inscripción en el Registro de Aguas» -/
inductive OldRight where
  /-- public water by concession or long use; its own shorter term, if any -/
  | publicWater (ownEnd : Option Date)
  /-- private water in the register, as a temporary use -/
  | privateRegistered
  /-- private water that was not registered (catalogue) -/
  | privateUnregistered
  deriving DecidableEq, Repr

/-- End of the old right; `inForce1985` is the day the act of 1985 entered into force. `none`: the text sets no end. Reading adopted: last day by the count from date to date, so 1 January 2036 and not 31 December 2035. -/
def oldRightEnd (inForce1985 : Date) : OldRight → Option Date
  | .publicWater own =>
      let last := civilExpiry inForce1985 (.years 75)
      some (match own with | some d => if d ≤ last then d else last | none => last)
  | .privateRegistered => some (civilExpiry ⟨1986, 1, 1⟩ (.years 50))
  | .privateUnregistered => none

/-- Who registered private water loses it in 2036, with a preference for a concession; who did not keeps it without an end in the text, but without the protection of the register. -/
theorem registered_ends_unregistered_does_not (e : Date) :
    oldRightEnd e .privateRegistered = some ⟨2036, 1, 1⟩ ∧ oldRightEnd e .privateUnregistered = none := by
  have h : civilExpiry ⟨1986, 1, 1⟩ (.years 50) = ⟨2036, 1, 1⟩ := by decide
  exact ⟨by simp only [oldRightEnd, h], rfl⟩

/-- More water, a deeper or wider well, another place, another use or other irrigated land: a concession for the whole is needed, and with it the private right ends.
    [RDLEG:2001:1 art. dt-3] «el incremento de los caudales totales utilizados, así como la modificación de las condiciones o régimen de aprovechamiento, requerirán la oportuna concesión que ampare la totalidad de la explotación» [RDLEG:2001:1 art. dt-3-bis] «las actuaciones que supongan la variación de la profundidad, diámetro o localización del pozo, así como cualquier cambio en el uso, ubicación o variación de superficie sobre la que se aplica el recurso en el caso de aprovechamientos de regadío» «El otorgamiento de la concesión comportará la extinción simultánea del derecho sobre aguas privadas reconocido hasta ese momento.» -/
def oldWellNeedsConcession (moreWater depth diameter location use irrigatedArea : Bool) : Bool :=
  moreWater || depth || diameter || location || use || irrigatedArea

end SpanishLaw.Public.Water
