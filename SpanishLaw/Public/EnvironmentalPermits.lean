import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Integrated environmental permit, and some duties of shops and producers on waste

The integrated environmental permit (*autorización ambiental integrada*) of large industry: Texto refundido of the act on integrated prevention and control of pollution (Real Decreto Legislativo 1/2016) and its regulation (Real Decreto 815/2013). The list of activities and capacities (annex 1) is not in the texts of this project: whether an installation reaches it is an input. The regions decide on the permit and may add rules.
The second part has the duties of Ley 7/2022 that `Public/Waste.lean` leaves out: unsold goods, own containers, tap water, bottles.

COVERS RDLEG:2016:1 2, 5, 7, 9-12, 15, 16, 18-23, 25, 26, 28-36
COVERS RD:2013:815 12-16, 22-24
COVERS L:2022:7 18, 57, 59
LEFT OUT RDLEG:2016:1 1, 3, 4, 6, 8, 13, 14, 17, 24, 27, da-unica: aims, definitions, cooperation, publicity, effects across borders
LEFT OUT RDLEG:2016:1 dt-1, dt-2, dt-3, df-1, df-2, df-3, df-4: bringing old permits up to the directive before 2014
LEFT OUT RDLEG:2016:1 7, 22: how emission limits are set in detail, contents of the permit
LEFT OUT RDLEG:2016:1 11, 12: permits for use of public land and water, papers
LEFT OUT RDLEG:2016:1 26, 28: procedure where the State assesses the project or the river basin body asks for revision
LEFT OUT RDLEG:2016:1 30: powers of State and regions
LEFT OUT RD:2013:815 1-11, 17-21, 25-54: procedure of the first permit, burning of waste, large combustion plants
LEFT OUT RD:2013:815 15: papers, joint procedure with an industrial authorisation, reuse of water
LEFT OUT RD:2013:815 12, 24: environmental liability, sanction proceedings opened apart, counter-proof against the record
LEFT OUT RDLEG:2016:1 23: rules on pesticide residues, groundwater and soil that stay beside it
LEFT OUT RD:2013:815 23: risk criteria
LEFT OUT L:2022:7 18: aims and plans of the administrations, repairability index, ban of phthalates and bisphenol A in packaging, information on dangerous substances
-/

namespace SpanishLaw.Public.EnvironmentalPermits

open SpanishLaw.Core

/-! ## Who needs the permit -/

/-- [RDLEG:2016:1 art. 2] «que, en su caso, alcancen los umbrales de capacidad establecidos en el mismo, con excepción de las instalaciones o partes de las mismas utilizadas para la investigación, desarrollo y experimentación de nuevos productos y procesos»
    [RDLEG:2016:1 art. 9] «Se somete a autorización ambiental integrada la explotación de las instalaciones en las que se desarrolle alguna de las actividades incluidas en el anejo 1. Esta autorización precederá, en todo caso, a la construcción, montaje o traslado de las instalaciones» -/
structure Installation where
  listedActivity : Bool
  /-- `none`: annex 1 gives no capacity for the activity. -/
  threshold : Option Nat
  capacity : Nat
  onlyResearch : Bool
  deriving DecidableEq, Repr
def Installation.needsPermit (i : Installation) : Bool :=
  i.listedActivity && !i.onlyResearch && (match i.threshold with | none => true | some t => decide (t ≤ i.capacity))

/-- Falling below the threshold ends the duty. [RDLEG:2016:1 art. 10] «Cuando la modificación de una instalación suponga una disminución de su capacidad de producción hasta quedar por debajo de los umbrales del anejo 1, dejará de ser exigible la autorización ambiental integrada» -/
theorem shrinking_ends_the_duty (t c : Nat) (h : c < t) : (Installation.mk true (some t) c false).needsPermit = false := by
  simp [Installation.needsPermit, Nat.not_le.mpr h]

/-- The permit goes before the others, stands beside those for public land, and binds the town where it refuses or sets corrective measures. [RDLEG:2016:1 art. 11] «precederá, en su caso, a los demás medios de intervención administrativa en la actividad de los ciudadanos» «se otorgará sin perjuicio de las autorizaciones o concesiones que deban exigirse para la ocupación o utilización del dominio público» [RDLEG:2016:1 art. 29] «la autorización ambiental integrada será, en su caso, vinculante para la autoridad local cuando implique la denegación del ejercicio de las actividades o la imposición de medidas correctoras» -/
def townMayLicense (permit : Option Bool) : Bool := permit.getD false

/-! ## Procedure -/

/-- Report of the town on its plan: 30 days, on failure the copy of the request stands in for it; a negative one received before the grant ends the case.
    [RDLEG:2016:1 art. 15] «en el plazo máximo de treinta días. En caso de no hacerlo, dicho informe se suplirá con una copia de la solicitud del mismo» «si el informe urbanístico regulado en este artículo fuera negativo, con independencia del momento en que se haya emitido, pero siempre que se haya recibido en la comunidad autónoma con anterioridad al otorgamiento de la autorización ambiental integrada, el órgano competente para otorgar dicha autorización dictará resolución motivada poniendo fin al procedimiento»
    [RDLEG:2016:1 art. 12] «acreditativo de la compatibilidad del proyecto con el planeamiento urbanístico» -/
inductive TownPlanReport where
  | none | favourable | negative (receivedBeforeGrant : Bool)
  deriving DecidableEq, Repr
def TownPlanReport.endsCase : TownPlanReport → Bool
  | .negative r => r
  | _ => false

theorem late_negative_report_still_counts : (TownPlanReport.negative true).endsCase = true ∧ TownPlanReport.none.endsCase = false := by decide

/-- The river basin body, where the discharge goes to waters of a basin run by the State: binding, four months (three for a substantial change); only when the term is over may the permit be granted without it; a report against the discharge refuses the whole permit; one that comes late but before the grant is to be considered.
    [RDLEG:2016:1 art. 19] «Este informe deberá emitirse en el plazo máximo de cuatro meses desde la fecha de entrada en el registro del organismo de cuenca de la documentación preceptiva sobre vertidos» «se podrá otorgar la autorización ambiental integrada, contemplando en la misma las características del vertido» «No obstante, el informe recibido fuera del plazo señalado y antes del otorgamiento de la autorización ambiental integrada deberá ser tenido en consideración» «Si el informe vinculante regulado en este artículo considerase que es inadmisible el vertido» «dictará resolución motivada denegatoria»
    `inTime`: the report came in the term, or, if there is none, the term still runs.
    `none`: the late negative report must be "considered", which the text does not equate with binding. -/
def basinAllowsGrant (dischargeAdmissible : Option Bool) (inTime : Bool) : Option Bool :=
  match dischargeAdmissible, inTime with
  | none, true => some false
  | none, false | some true, _ => some true
  | some false, true => some false
  | some false, false => none

theorem basin_must_be_waited_for : basinAllowsGrant none true = some false ∧ basinAllowsGrant none false = some true := by decide

/-- Which decision is asked for. `reviewLeavingEmissions`: review begun by the authority itself that changes neither emissions nor controls. -/
inductive Request where | newPermit | substantialChange | review | reviewLeavingEmissions deriving DecidableEq, Repr

/-- Public information: thirty days at least, working days; twenty for a substantial change or a review; none is asked for in the shortest review, only a hearing of the holder. [RD:2013:815 art. 15] «La someterá a información pública por un plazo no inferior a veinte días» [RD:2013:815 art. 16] «se proseguirá con los trámites previstos en el artículo 15, apartados 3 a 8 y 10» [RDLEG:2016:1 art. 16] «que no será inferior a treinta días» «Se exceptuarán del trámite de información pública aquellos datos de la solicitud que, de acuerdo con las disposiciones vigentes, gocen de confidencialidad.» [RDLEG:2016:1 art. 18] «De no emitirse el informe en el plazo señalado se proseguirán las actuaciones. No obstante, el informe emitido fuera de plazo pero recibido antes de dictar resolución deberá ser valorado» -/
def publicInformationUntilAtLeast (r : Request) (p : Place) (published : Date) : Option Date :=
  match r with
  | .newPermit => some (adminDaysExpiry p published 30)
  | .substantialChange | .review => some (adminDaysExpiry p published 20)
  | .reviewLeavingEmissions => none

/-- Longest time to decide, in months. The wording since 2021 is shorter than before.
    [RDLEG:2016:1 art. 21] «dictará la resolución que ponga fin al procedimiento en el plazo máximo de seis meses» [RD:2013:815 art. 15] «dictará la resolución que ponga fin al procedimiento en el plazo máximo de cuatro meses» [RD:2013:815 art. 16] «En caso de transcurrir el plazo máximo de cinco meses sin haberse notificado resolución expresa, podrá entenderse caducado el procedimiento» «cuando el órgano competente para otorgar la autorización compruebe que no se van a modificar las emisiones ni los controles de la instalación, dará trámite de audiencia al titular de la autorización, y dictará la resolución que ponga fin al procedimiento en el plazo de tres meses» -/
def Request.months : Request → Nat
  | .newPermit => 6
  | .substantialChange => 4
  | .review => 5
  | .reviewLeavingEmissions => 3

inductive Silence where | refused | proceedingsLapse deriving DecidableEq, Repr
/-- `none`: for the shortest review the text does not say what silence means. [RDLEG:2016:1 art. 21] «podrá entenderse desestimada la solicitud presentada» [RD:2013:815 art. 15] «Transcurrido el plazo máximo de cuatro meses sin haberse notificado resolución expresa, podrá entenderse desestimada la solicitud presentada.» -/
def Request.silence : Request → Option Silence
  | .newPermit | .substantialChange => some .refused
  | .review => some .proceedingsLapse
  | .reviewLeavingEmissions => none

def Request.decisionBy (r : Request) (p : Place) (start : Date) : Date := adminExpiry p start (.months r.months)

/-- The river basin body may take four of the six months for a new permit, and three of the four for a substantial change; what is left must hold the hearing and the decision, and a late decision counts as a refusal.
    [RD:2013:815 art. 15] «en el plazo máximo de tres meses, desde la fecha de entrada en el registro de la correspondiente confederación» -/
theorem little_time_left : Request.newPermit.months - 4 = 2 ∧ Request.substantialChange.months - 3 = 1 := by decide

/-- Where the State makes the statement on environmental impact, no permit without it. [RDLEG:2016:1 art. 28] «no podrá otorgarse la autorización ambiental integrada ni, en su caso, las autorizaciones sustantivas de las industrias señaladas en el artículo 3.3, sin que previamente se haya dictado dicha declaración» -/
def impactStatementMissing (stateAssesses statementMade : Bool) : Bool := stateAssesses && !statementMade

/-- After the grant: five years to begin, unless the permit says otherwise; a responsible declaration before beginning; inspection within a year of it.
    [RD:2013:815 art. 12] «el titular dispondrá de un plazo de cinco años para iniciar la actividad, salvo que en la autorización se establezca un plazo distinto» «Sin perjuicio de las normas adicionales de protección ambiental que establezcan las comunidades autónomas, la instalación no podrá iniciar su actividad sin que el titular presente una declaración responsable» -/
def beginBy (granted : Date) (otherTerm : Option Date) : Date := otherTerm.getD (civilExpiry granted (.years 5))

/-- Who may be attacked: the final decision, or the binding report itself if it bars the grant. [RDLEG:2016:1 art. 25] «bien mediante la impugnación de los citados informes vinculantes, cuando éstos impidiesen el otorgamiento de dicha autorización» [RDLEG:2016:1 art. 20] «que igualmente tendrá carácter vinculante en los aspectos referidos a materias de su competencia» -/
def reportDirectlyOpenToAppeal (binding barsGrant : Bool) : Bool := binding && barsGrant

/-! ## Change of the installation -/

/-- Increases against what the permit allows, in basis points; new installations of the list, dangerous substances and others as plain facts. -/
structure ChangeOfPlant where
  /-- The change neither alters nor raises the emissions. -/
  emissionsNotRaised : Bool
  /-- Greater effect on safety, health or environment. -/
  greaterEffect : Bool
  reachesThresholdAlone : Bool
  needsOrdinaryImpactAssessment : Bool
  production : BasisPoints
  /-- Largest rise among water, raw materials and energy. -/
  consumption : BasisPoints
  /-- Largest rise in mass of one pollutant, or of the total of one source. -/
  airEmission : BasisPoints
  /-- In significant amounts. -/
  newAirPollutants : Bool
  /-- Any rise of pollutants or flow, or new pollutants in significant amounts, discharged to rivers, lakes or groundwater. -/
  riverDischargeRises : Bool
  /-- Rise in mass of priority substances discharged elsewhere (sewer, sea). -/
  otherDischarge : BasisPoints
  /-- Rise in concentration of those substances, or in flow, there. -/
  otherConcentrationOrFlow : BasisPoints
  hazardousWasteTonnes : Nat
  hazardousWaste : BasisPoints
  structuralChange : Bool
  otherWasteTonnes : Nat
  otherWaste : BasisPoints
  /-- Waste burning turned to hazardous waste, discharge to another water body, new priority substances sent to sewer or sea, dangerous substances that ask for a safety report or are being phased out by treaty. -/
  otherListedCase : Bool
  deriving DecidableEq, Repr

/-- The list is not closed, so `false` here only says that none of the listed measures is met. For discharges outside rivers the text says more than 25 % for the mass, but 25 % for concentration and flow: there exactly 25 % is enough.
    [RD:2013:815 art. 14] «Un incremento de más del 50 % de la capacidad de producción de la instalación en unidades de producto.» «Un incremento superior al 50 % de las cantidades autorizadas en el consumo de agua, materias primas o energía.» «Un incremento superior al 25 % de la emisión másica de cualquiera de los contaminantes atmosféricos que figuren en la autorización ambiental integrada» «Un incremento de la emisión másica o de la concentración de vertidos, al dominio público hidráulico, de cualquiera de los contaminantes o del caudal de vertido» «Un incremento de la emisión másica superior al 25% o del 25% de la concentración de vertidos» «o del 25% del caudal de vertido» «Un incremento en la generación de residuos peligrosos de más de 10 toneladas al año siempre que se produzca una modificación estructural del proceso y un incremento de más del 25 % del total de residuos peligrosos generados» «Un incremento en la generación de residuos no peligrosos de más de 50 toneladas al año siempre que represente más del 50 % de residuos no peligrosos» -/
def ChangeOfPlant.meetsCriterion (c : ChangeOfPlant) : Bool :=
  c.reachesThresholdAlone || c.needsOrdinaryImpactAssessment || 5000 < c.production || 5000 < c.consumption ||
  2500 < c.airEmission || c.newAirPollutants || c.riverDischargeRises || 2500 < c.otherDischarge || 2500 ≤ c.otherConcentrationOrFlow ||
  (10 < c.hazardousWasteTonnes && c.structuralChange && 2500 < c.hazardousWaste) ||
  (50 < c.otherWasteTonnes && 5000 < c.otherWaste) || c.otherListedCase

/-- Whether the change is substantial. `none`: the authority must weigh it.
    [RD:2013:815 art. 14] «Cuando la modificación establecida no modifique o reduzca las emisiones se considerará la modificación como no sustancial.» «represente una mayor incidencia sobre la seguridad, la salud de las personas y el medio ambiente y concurra cualquiera de los siguientes criterios» «tiene carácter no limitativo»
    [RDLEG:2016:1 art. 10] «se considerará sustancial si la modificación o la ampliación alcanza por sí sola los umbrales de capacidad establecidos, cuando estos existan, en el anejo 1, o si ha de ser sometida al procedimiento de evaluación de impacto ambiental ordinario» -/
def ChangeOfPlant.substantial (c : ChangeOfPlant) : Option Bool :=
  if c.reachesThresholdAlone || c.needsOrdinaryImpactAssessment then some true
  else if c.emissionsNotRaised then some false
  else if c.greaterEffect && c.meetsCriterion then some true
  else none

/-- FINDING: by the act any enlargement that reaches the threshold of annex 1 by itself is substantial; by the regulation a change that leaves the emissions as they are is not substantial, and the threshold counts only if there is also a greater effect. For a large enlargement with clean technique the two texts answer differently. The act goes first: `substantial` follows it. -/
theorem act_before_regulation (c : ChangeOfPlant) (h : c.reachesThresholdAlone = true) : c.substantial = some true := by
  simp [ChangeOfPlant.substantial, h]

/-- What the holder must do and when he may begin. A change that he calls not substantial may be made if the authority does not object within one month; a substantial one waits for the changed permit.
    [RDLEG:2016:1 art. 10] «El titular podrá llevar a cabo la modificación siempre que el órgano competente para otorgar la autorización ambiental integrada no manifieste lo contrario en el plazo de un mes.» «esta no podrá llevarse a cabo hasta que la autorización ambiental integrada no sea modificada por el procedimiento simplificado»
    [RDLEG:2016:1 art. 5] «Comunicar al órgano competente para otorgar la autorización ambiental integrada cualquier modificación, sustancial o no, que se proponga realizar en la instalación.» «sin perjuicio de la Ley 26/2007, de 23 de octubre, de Responsabilidad Medioambiental» -/
def minorChangeFrom (p : Place) (notified : Date) (objected : Bool) : Option Date :=
  if objected then none else some ((adminExpiry p notified (.months 1)).addDays 1)

/-- Silence works in opposite ways: for a small change it lets the plant go on, for a substantial one it refuses. -/
theorem opposite_silence (p : Place) (d : Date) : (minorChangeFrom p d false).isSome = true ∧ Request.substantialChange.silence = some .refused := ⟨rfl, rfl⟩

/-- Small changes add up between two reviews. [RD:2013:815 art. 14] «se considerará como modificación sustancial la suma de dos o más no sustanciales que cumplan alguno de los criterios del apartado 1» -/
def sumOfProduction (steps : List BasisPoints) : Bool := 5000 < steps.sum
theorem two_thirds_steps : sumOfProduction [3000] = false ∧ sumOfProduction [3000, 3000] = true := by decide

/-! ## Emission limits, review, stop and closure -/

/-- Limits keep the emissions within the levels of the best available techniques; a laxer one only on proof of costs out of proportion, by place or technique, and never above the limits of the regulations; stricter ones if environmental quality asks for them (`qualityNeeds`: the level it asks for). `disproportionate` also takes in that no significant pollution arises. Not modelled: up to nine months of freedom for the trial of emerging techniques, and limits set in other terms with a yearly check.
    [RDLEG:2016:1 art. 7] «No obstante el apartado 4, y sin perjuicio del artículo 22.3, el órgano competente para otorgar la autorización ambiental integrada podrá fijar, en determinados casos, valores límite de emisión menos estrictos.» «daría lugar a unos costes desproporcionadamente más elevados en comparación con el beneficio ambiental» «Sin embargo, los valores establecidos de conformidad con el párrafo primero de este apartado no superarán los valores límite de emisión establecidos en la normativa de desarrollo de la presente ley» «sin prescribir la utilización de una técnica o tecnología específica»
    [RDLEG:2016:1 art. 22] «sea necesario la aplicación de condiciones más rigurosas que las que se puedan alcanzar mediante el empleo de las mejores técnicas disponibles» -/
def limitAllowed (limit bestTechniqueLevel : Nat) (regulationLimit qualityNeeds : Option Nat) (disproportionate : Finding) : Option Bool :=
  if qualityNeeds.any (· < limit) then some false
  else if limit ≤ bestTechniqueLevel then some true
  else if regulationLimit.any (· < limit) then some false
  else disproportionate.decide true false

theorem regulation_is_the_roof (l b r : Nat) (q : Option Nat) (f : Finding) (h1 : b < l) (h2 : r < l) : limitAllowed l b (some r) q f = some false := by
  simp [limitAllowed, Nat.not_le.mpr h1, h2]

/-- The best technique is not enough where the quality of the place asks for more. -/
theorem quality_goes_first (l b q : Nat) (r : Option Nat) (f : Finding) (h : q < l) : limitAllowed l b r (some q) f = some false := by
  simp [limitAllowed, h]

/-- Review within four years of the publication of the conclusions on the main activity; no compensation. [RDLEG:2016:1 art. 26] «En un plazo de cuatro años a partir de la publicación de las conclusiones relativas a las MTD en cuanto a la principal actividad de una instalación» «La revisión de la autorización ambiental integrada no dará derecho a indemnización» -/
def reviewBy (conclusionsPublished : Date) : Date := civilExpiry conclusionsPublished (.years 4)

/-- Stop for a time: two years from the notice, then a month to show that work has begun again; otherwise the permit is changed or the plant closed.
    [RD:2013:815 art. 13] «no podrá superar los dos años desde su comunicación» «dispone de un mes para acreditar el reinicio de la actividad» «el nuevo titular continuará en las mismas condiciones de la autorización ambiental integrada en vigor, de manera que no será considerada como nueva instalación» -/
def longestStop (notified : Date) : Date := civilExpiry notified (.years 2)

inductive AfterStop where | runs | permitCutDown | closed deriving DecidableEq, Repr
def afterStop (restartedWithinMonth allActivitiesStopped : Bool) : AfterStop :=
  if restartedWithinMonth then .runs else if allActivitiesStopped then .closed else .permitCutDown

/-- FINDING: the regulation speaks of plants with several activities, some or all stopped; for a plant with one activity that has stood still for more than two years it gives no consequence. `afterStop` treats it as "all stopped". -/
theorem single_activity_by_analogy : afterStop false true = .closed := rfl

/-- At the final stop the holder compares ground and groundwater with the base report and puts back the difference; the significant risk from his activities he removes in any case (with a base report: from those before the permit was brought up to date), so both duties can meet. Technical feasibility may be weighed. [RDLEG:2016:1 art. 23] «el titular tomará las medidas adecuadas para hacer frente a dicha contaminación con objeto de restablecer el emplazamiento de la instalación a aquel estado» «Cuando no se exija al titular que elabore el informe base» «el emplazamiento ya no cree un riesgo significativo para la salud humana ni para el medio ambiente» «Sin perjuicio de lo dispuesto en el párrafo anterior» [RDLEG:2016:1 art. 12] «se requerirá un informe base antes de comenzar la explotación de la instalación» -/
inductive GroundDuty where | restoreToBase | removeRisk deriving DecidableEq, Repr
def groundDuties (baseReport significantWorsening significantRisk : Bool) : List GroundDuty :=
  (if baseReport && significantWorsening then [.restoreToBase] else []) ++ (if significantRisk then [.removeRisk] else [])

theorem both_ground_duties : groundDuties true true true = [.restoreToBase, .removeRisk] ∧ groundDuties false true false = [] := by decide

/-! ## Inspection -/

/-- Longest time between two visits, in months: a year for the highest risk, three for the lower; six months after a grave breach.
    [RD:2013:815 art. 23] «no superará un año en las instalaciones que planteen los riesgos más altos y tres años en las instalaciones que planteen riesgos menores» «sin perjuicio del régimen sancionador previsto en la Ley 16/2002, de 1 de julio, en un plazo no superior a seis meses se realizará una visita adicional a la instalación» -/
def monthsToNextVisit (highestRisk graveBreach : Bool) : Nat := if graveBreach then 6 else if highestRisk then 12 else 36

/-- Report to the holder within two months, to the public within four. Entry without notice for inspectors; a private body alone only if the holder does not object.
    [RD:2013:815 art. 24] «El informe se notificará al titular en un plazo máximo de dos meses a partir de la fecha en que finalice la visita, para que realice las alegaciones que estimen convenientes, por un plazo de quince días.» «en un plazo máximo de cuatro meses» «salvo que aquél quisiera hacer voluntariamente manifestación de lo contrario» signing the record admits nothing
    [RD:2013:815 art. 22] «Permitir el acceso, aun sin previo aviso y debidamente identificados, a los inspectores ambientales, a los asesores técnicos y a las entidades designadas» «cuando vayan acompañados de los inspectores o cuando el titular de la instalación no se oponga»
    [RDLEG:2016:1 art. 30] «Los resultados de estas actuaciones deberán ponerse a disposición del público en el plazo de cuatro meses» -/
def mustAdmit (inspector withInspector holderObjects : Bool) : Bool := inspector || withInspector || !holderObjects

/-! ## Sanctions -/

inductive Gravity where | minor | grave | veryGrave deriving DecidableEq, Repr

/-- Working or making a substantial change without the permit, or against its conditions: the classes the text gives, by whether grave harm to the environment was done and whether safety or health was gravely endangered.
    [RDLEG:2016:1 art. 31] «siempre que se haya producido un daño o deterioro grave para el medio ambiente o se haya puesto en peligro grave la seguridad o salud de las personas» «sin que se haya producido un daño o deterioro grave para el medio ambiente o sin que se haya puesto en peligro grave la seguridad o salud de las personas» «Sin perjuicio de lo que, en su caso, establezcan la legislación sectorial y las comunidades autónomas» -/
def withoutPermit (graveHarm graveDanger : Bool) : List Gravity :=
  (if graveHarm || graveDanger then [.veryGrave] else []) ++ (if !graveHarm || !graveDanger then [.grave] else [])

/-- FINDING: both classes are written with "or". If there was grave harm to nature but no danger to people (or the reverse), the same act is very grave and grave at once. The rule that the heavier sanction applies is written for the meeting of this act with others. -/
theorem harm_without_danger_is_both : withoutPermit true false = [.veryGrave, .grave] ∧ withoutPermit true true = [.veryGrave] ∧ withoutPermit false false = [.grave] := by decide

/-- Fine in euro cents, least and most. Beside or instead of it the plant may be closed, the holder barred, and the permit withdrawn or suspended: [RDLEG:2016:1 art. 32] «Revocación de la autorización o suspensión de la misma por un tiempo no inferior a un año ni superior a cinco.» (very grave) «Revocación de la autorización o suspensión de la misma por un período máximo de un año.» (grave). [RDLEG:2016:1 art. 32] «Multa desde 200.001 hasta 2.000.000 de euros.» «Multa desde 20.001 hasta 200.000 euros.» «Se sancionará con una multa de hasta 20.000 euros.» -/
def Gravity.fine : Gravity → NatCents × NatCents
  | .veryGrave => (euros 200001, euros 2000000)
  | .grave => (euros 20001, euros 200000)
  | .minor => (0, euros 20000)

/-- Highest fine with the gain counted: where the fine is below the gain it may rise to twice the gain. [RDLEG:2016:1 art. 32] «Cuando la cuantía de la multa resultare inferior al beneficio obtenido por la comisión de la infracción, la sanción será aumentada, como máximo, hasta el doble del importe del beneficio» -/
def highestFine (set gain : NatCents) : NatCents := if set < gain then 2 * gain else set

theorem fine_reaches_the_gain (s g : Nat) : g ≤ highestFine s g := by
  show g ≤ if s < g then 2 * g else s
  split <;> omega

/-- One fact, two acts: the heavier sanction. Beside it the holder restores and pays damages; penalty payments up to a third of the fine. Provisional measures even before proceedings open.
    [RDLEG:2016:1 art. 34] «de las posibles sanciones se le impondrá la de mayor gravedad» [RDLEG:2016:1 art. 36] «Sin perjuicio de la sanción penal o administrativa que se imponga, el infractor estará obligado a la reposición o restauración de las cosas al estado anterior» «cuya cuantía no superará un tercio de la multa prevista para el tipo de infracción cometida» [RDLEG:2016:1 art. 35] «podrán ser acordadas antes del acuerdo de inicio del procedimiento administrativo sancionador» [RDLEG:2016:1 art. 33] «se deberá guardar la debida adecuación entre la gravedad del hecho constitutivo de la infracción y la sanción aplicada» -/
def highestPenaltyPayment (g : Gravity) : NatCents := g.fine.2 / 3

/-! ## Goods, containers and bottles (Ley 7/2022) -/

/-- Unsold goods that do not perish may not be destroyed or dumped, unless other rules or safety require it.
    [L:2022:7 art. 18] «Queda prohibida la destrucción o su eliminación mediante depósito en vertedero de excedentes no vendidos de productos no perecederos tales como textiles, juguetes o aparatos eléctricos, entre otros, salvo que dichos productos deban destruirse conforme a otra normativa o por protección del consumidor y seguridad.» «se destinarán en primer lugar a canales de reutilización, incluyendo su donación» -/
def mayDestroyUnsold (perishable otherRuleOrSafety : Bool) : Bool := perishable || otherRuleOrSafety

/-- Bars and restaurants must always offer tap water free of charge. Food shops that sell fresh or cooked food and drinks must take the customer's clean and fitting container; those of 400 m² or more must further loose goods.
    [L:2022:7 art. 18] «se tendrá que ofrecer siempre a los consumidores, clientes o usuarios de sus servicios, la posibilidad de consumo de agua no envasada de manera gratuita y complementaria a la oferta del mismo establecimiento» «Tales recipientes podrán ser rechazados por el comerciante para el servicio si están manifiestamente sucios o no son adecuados.» «cuya superficie sea igual o mayor a 400 metros cuadrados» «sin perjuicio de que en los centros sanitarios se permita la comercialización en envases de un solo uso» «sin perjuicio de los derechos de propiedad intelectual» -/
def mayRefuseContainer (manifestlyDirty unfit : Bool) : Bool := manifestlyDirty || unfit

/-- Plan to lessen hazardous waste: for initial producers since July 2022, unless under ten tonnes a year in the centre, installers, or certified with such measures.
    [L:2022:7 art. 18] «Quedan exentos de esta obligación los productores iniciales de residuos peligrosos que generen menos de 10 toneladas al año en cada centro productor, las empresas de instalación y mantenimiento, y los productores iniciales que dispongan de certificación» «sin perjuicio de que estos programas sean obligatorios de conformidad con la normativa de desarrollo para determinados flujos de residuos» -/
def needsMinimisationPlan (tonnesAYear : Nat) (installer certified : Bool) : Bool := decide (10 ≤ tonnesAYear) && !installer && !certified

/-- What is asked of plastic drink bottles placed on the market: caps that stay on (since 3 July 2024) and recycled plastic, as an average of all bottles: 25 % of PET bottles since 2025, 30 % of all since 2030. Basis points.
    [L:2022:7 art. 57] «A partir del 3 de julio de 2024, solo se podrán introducir en el mercado» «cuyas tapas y tapones permanezcan unidos al recipiente durante la fase de utilización prevista» «A partir de 1 de enero de 2025» «que contengan al menos un 25% de plástico reciclado, calculado como una media de todas las botellas PET introducidas en el mercado» «A partir de 1 de enero de 2030» «que contengan al menos un 30% de plástico reciclado» -/
def recycledShareNeeded (day : Date) (pet : Bool) : BasisPoints :=
  if ⟨2030, 1, 1⟩ ≤ day then 3000 else if ⟨2025, 1, 1⟩ ≤ day && pet then 2500 else 0
def capMustStay (day : Date) : Bool := decide (⟨2024, 7, 3⟩ ≤ day)

/-- Share of plastic bottles to be collected apart, by year, basis points. [L:2022:7 art. 59] «A más tardar en 2023, el 70 % en peso respecto al introducido en el mercado;» «A más tardar en 2025, el 77 % en peso» «A más tardar en 2027, el 85 % en peso» «A más tardar en 2029, el 90 % en peso» -/
def collectionTarget (year : Nat) : BasisPoints :=
  if 2029 ≤ year then 9000 else if 2027 ≤ year then 8500 else if 2025 ≤ year then 7700 else if 2023 ≤ year then 7000 else 0

/-- Whether a deposit system must be set up in two years. [L:2022:7 art. 59] «En el caso de que no se cumplan los objetivos fijados en 2023 o en 2027, a nivel nacional, se implantará en todo el territorio en el plazo de dos años un sistema de depósito, devolución y retorno» -/
def depositSystemTriggered (collected2023 : BasisPoints) (collected2027 : Option BasisPoints) : Bool :=
  collected2023 < collectionTarget 2023 || collected2027.any (· < collectionTarget 2027)

/-- FINDING: only the years 2023 and 2027 are tied to the deposit; missing the 77 % of 2025 or the 90 % of 2029 sets off nothing in this article, though the system is to secure the aims of 2025 and 2029. -/
theorem other_years_without_consequence : collectionTarget 2025 = 7700 ∧ depositSystemTriggered 7000 none = false := by decide

end SpanishLaw.Public.EnvironmentalPermits
