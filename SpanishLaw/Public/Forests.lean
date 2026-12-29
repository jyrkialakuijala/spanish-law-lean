import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Forests: burnt land, change of use, felling, public forests, sanctions

Ley 43/2003, the basic rules of the State; the communities regulate most of the detail and can be stricter. The right of pre-emption
of the administration on the sale of forest land (article 25) is in `Civil/Preemption.lean`.

COVERS L:2003:43 2, 5, 11-12, 14-15, 19, 23, 26, 36-37, 39-40, 45, 50, 67-68, 71, 74, 76-78, 80
LEFT OUT L:2003:43 2: mixed farm and forest land, drove roads
LEFT OUT L:2003:43 5: abandoned farm land, short-rotation plantations on farm land
LEFT OUT L:2003:43 11: what the act on forests held in common by neighbours (Ley 55/1980) adds
LEFT OUT L:2003:43 15: free public uses, competition between applicants
LEFT OUT L:2003:43 36: sale of products by the administration, contracts for improvement works, register of the trade in products
LEFT OUT L:2003:43 37: environmental assessment beforehand
LEFT OUT L:2003:43 40: temporary plantations, change of the plant cover without change of use
LEFT OUT L:2003:43 50: crimes of the Penal Code
LEFT OUT L:2003:43 67: grazing, tracks, access of persons, reforestation material, duties of information
LEFT OUT L:2003:43 77: criminal and administrative sanctions that go beside the repair
-/

namespace SpanishLaw.Public.Forests

open SpanishLaw.Core

/-! ## What is forest, and whose -/

inductive Ground where
  | wildOrPlantedForestSpecies | barrenRockOrSand | cropland | urban | excludedByRegion
  deriving DecidableEq, Repr

/-- Scrub and grass count as much as trees. [L:2003:43 art. 5] «todo terreno en el que vegetan especies forestales arbóreas, arbustivas, de matorral o herbáceas, sea espontáneamente o procedan de siembra o plantación, que cumplan o puedan cumplir funciones ambientales, protectoras, productoras, culturales, paisajísticas o recreativas» «Los terrenos yermos, roquedos y arenales.» «Sin perjuicio de lo dispuesto en los demás apartados de este artículo, no tienen la consideración de monte» «Los terrenos dedicados al cultivo agrícola.» «Los terrenos urbanos.» «Los terrenos que excluya la comunidad autónoma en su normativa forestal y urbanística.» Within protected natural areas and commons their own acts go first: [L:2003:43 art. 2] «se rigen por su legislación específica, así como por las disposiciones de esta ley en lo que no sea contrario a aquélla» «sin perjuicio de lo establecido en su legislación especial» «sin perjuicio de la aplicación de la normativa que les corresponda por sus características agropecuarias» -/
def Ground.forest : Ground → Bool
  | .wildOrPlantedForestSpecies | .barrenRockOrSand => true
  | _ => false

inductive Ownership where
  /-- In the catalogue of public utility. -/
  | publicCatalogued
  /-- Commons that belong to a local body while its people use them (*montes comunales*), or forest in public service otherwise. -/
  | publicDomainOther
  /-- Public property that is no public domain. -/
  | patrimonial
  /-- Private, declared protective or not. -/
  | privateLand
  /-- *Monte vecinal en mano común*: private, held by the neighbours as a group without shares. Not to be mixed up with the commons of a town. -/
  | neighboursInCommon
  deriving DecidableEq, Repr

/-- [L:2003:43 art. 12] «los montes incluidos en el Catálogo de Montes de Utilidad Pública» «Los montes comunales, pertenecientes a las entidades locales, en tanto su aprovechamiento corresponda al común de los vecinos.» «Son montes patrimoniales los de propiedad pública que no sean demaniales.» [L:2003:43 art. 11] «Los montes vecinales en mano común son montes privados que tienen naturaleza especial» -/
def Ownership.publicDomain : Ownership → Bool
  | .publicCatalogued | .publicDomainOther => true
  | _ => false

/-- A private person can become owner by long possession only of patrimonial public forest, after thirty years; of public domain never, nor of a forest that neighbours hold in common, though it is private. `none`: other private land, for which the Civil Code decides.
    [L:2003:43 art. 14] «Los montes del dominio público forestal son inalienables, imprescriptibles e inembargables y no están sujetos a tributo alguno que grave su titularidad.» [L:2003:43 art. 19] «sólo se dará mediante la posesión en concepto de dueño, pública, pacífica y no interrumpida durante 30 años» «Se entenderá interrumpida la posesión a efectos de la prescripción por la realización de aprovechamientos forestales, por la iniciación de expedientes sancionadores o por cualquier acto posesorio realizado por la administración titular o gestora del monte.»
    [L:2003:43 art. 11] «sujetos a las limitaciones de indivisibilidad, inalienabilidad, imprescriptibilidad e inembargabilidad» «Sin perjuicio de lo previsto en la Ley 55/1980, de 11 de noviembre, de Montes Vecinales en Mano Común, se les aplicará lo dispuesto para los montes privados.» -/
def acquiredByPossession (o : Ownership) (yearsAsOwnerUninterrupted : Nat) : Option Bool :=
  match o with
  | .publicCatalogued | .publicDomainOther | .neighboursInCommon => some false
  | .patrimonial => some (decide (30 ≤ yearsAsOwnerUninterrupted))
  | .privateLand => none

theorem public_domain_never_acquired (o : Ownership) (h : o.publicDomain = true) (y : Nat) : acquiredByPossession o y = some false := by
  cases o <;> simp_all [Ownership.publicDomain, acquiredByPossession]

/-- Can the forest be sold, divided among its holders or attached for debt? `none`: this act sets no such bar (patrimonial and other private forest); other rules may.
    [L:2003:43 art. 14] «Los montes del dominio público forestal son inalienables, imprescriptibles e inembargables» -/
def saleOrAttachmentPossible (o : Ownership) : Option Bool :=
  match o with
  | .publicCatalogued | .publicDomainOther | .neighboursInCommon => some false
  | .patrimonial | .privateLand => none

/-- Private is not the same as for sale: no neighbour can sell or lose his part. -/
theorem neighbours_forest_private_but_bound (y : Nat) :
    Ownership.neighboursInCommon.publicDomain = false ∧ saleOrAttachmentPossible .neighboursInCommon = some false ∧
    acquiredByPossession .neighboursInCommon y = some false := ⟨rfl, rfl, rfl⟩

/-- Title for exclusive use of public-domain forest: a concession of at most seventy-five years, without automatic renewal or advantage for the former holder; in catalogued forest with a favourable report of the forest office of the region.
    [L:2003:43 art. 15] «someterá a otorgamiento de concesión todas aquellas actividades que impliquen una utilización privativa del dominio público forestal. En los montes catalogados, esta concesión requerirá el informe favorable de compatibilidad con la persistencia de los valores naturales del monte por parte del órgano forestal de la comunidad autónoma.» «sin perjuicio de lo dispuesto en la regulación de los montes comunales» «La duración de dichas autorizaciones y concesiones será como máximo de 75 años, de acuerdo con sus características, y no dará lugar a renovación automática ni a ventajas a favor del anterior titular o personas vinculadas con él.» -/
def concessionLawful (o : Ownership) (years : Nat) (automaticRenewal favourableReport : Bool) : Bool :=
  o.publicDomain && decide (years ≤ 75) && !automaticRenewal && (favourableReport || decide (o ≠ .publicCatalogued))

/-- A plot under the least size set by the region cannot be divided. On the size of the pieces that come from a bigger plot the article is silent. A forest held in common by neighbours is indivisible whatever its size. [L:2003:43 art. 26] «Serán indivisibles, salvo por causa no imputable al propietario, las parcelas forestales de superficie inferior al mínimo que establecerán las comunidades autónomas.» -/
def divisionLawful (plotArea regionalMinimum : Nat) (causeNotTheOwners : Bool) : Bool := decide (regionalMinimum ≤ plotArea) || causeNotTheOwners

/-! ## Change of use -/

/-- Forest that has not burnt: change of use is an exception and needs a favourable report of the forest office and the consent of the owner; reasons of general interest take it out of this rule.
    [L:2003:43 art. 40] «El cambio del uso forestal de un monte cuando no venga motivado por razones de interés general, y sin perjuicio de lo dispuesto en el artículo 18.4 y de la normativa ambiental aplicable, tendrá carácter excepcional y requerirá informe favorable del órgano forestal competente y, en su caso, del titular del monte.» -/
def changeOfUsePossible (generalInterest forestOfficeFavourable ownerFavourable : Bool) : Bool :=
  generalInterest || (forestOfficeFavourable && ownerFavourable)

structure BurntLand where
  fire : Date
  /-- Years of the ban in regional law, if more than the thirty of the State. -/
  regionalYears : Option Nat
  catalogued : Bool
  /-- The change was foreseen before the fire in a plan already approved, in a plan pending with favourable environmental assessment (or public information, where no assessment is due), or in a farm and forest policy for extensive use of abandoned treeless land; and the region has granted the exception. -/
  foreseenBeforeFireAndExcepted : Bool
  /-- An act of parliament finds overriding reasons of public interest of the first order and names beforehand the measures that win back an equal area. -/
  actWithCompensation : Bool
  deriving DecidableEq, Repr

/-- End of the ban: at least thirty years. Reading adopted: from the fire; the text names no first day. -/
def BurntLand.banEnd (b : BurntLand) : Date := b.fire.addYears (max 30 (b.regionalYears.getD 30))

/-- Burnt land keeps its forest use for at least thirty years, whoever owns it and whoever lit the fire. `none`: fire before 30 April 2006, when the act forbade the change because of the fire but left the terms to the regions. A licence, a plan made after the fire, or the consent of the owner lifts nothing. Reading adopted: "this exception", closed for catalogued forest, is that of the act of parliament, the last one named before.
    [L:2003:43 art. 50] «El cambio de uso forestal al menos durante 30 años.» «Con carácter singular, las comunidades autónomas podrán acordar excepciones a estas prohibiciones siempre que, con anterioridad al incendio forestal, el cambio de uso estuviera previsto en» «Un instrumento de planeamiento previamente aprobado.» «Un instrumento de planeamiento pendiente de aprobación, si ya hubiera sido objeto de evaluación ambiental favorable o, de no ser esta exigible, si ya hubiera sido sometido al trámite de información pública.» «Una directriz de política agroforestal que contemple el uso agrario o ganadero extensivo de montes no arbolados en estado de abandono.» «con carácter excepcional las comunidades autónomas podrán acordar el cambio de uso forestal cuando concurran razones imperiosas de interés público de primer orden que deberán ser apreciadas mediante ley, siempre que se adopten las medidas compensatorias necesarias que permitan recuperar una superficie forestal equivalente a la quemada» «En ningún caso procederá apreciar esta excepción respecto de montes catalogados.»
    [L:2003:43@2006-04-29 art. 50] «quedando prohibido el cambio del uso forestal por razón del incendio. Igualmente, determinarán los plazos y procedimientos para hacer efectiva esta prohibición.» -/
def BurntLand.changePossible (b : BurntLand) (day : Date) : Option Bool :=
  if b.fire < ⟨2006, 4, 30⟩ then none
  else some (decide (b.banEnd ≤ day) || b.foreseenBeforeFireAndExcepted || (b.actWithCompensation && !b.catalogued))

/-- A regional act can lengthen the ban, never shorten it. -/
theorem region_only_lengthens (b : BurntLand) : 30 ≤ max 30 (b.regionalYears.getD 30) := by omega

theorem burnt_examples :
    BurntLand.changePossible ⟨⟨2012, 7, 2⟩, none, false, false, false⟩ ⟨2041, 12, 31⟩ = some false ∧
    BurntLand.changePossible ⟨⟨2012, 7, 2⟩, none, false, false, false⟩ ⟨2042, 7, 2⟩ = some true ∧
    BurntLand.changePossible ⟨⟨2012, 7, 2⟩, none, true, false, true⟩ ⟨2026, 1, 1⟩ = some false ∧
    BurntLand.changePossible ⟨⟨2012, 7, 2⟩, some 20, false, false, false⟩ ⟨2033, 1, 1⟩ = some false ∧
    BurntLand.changePossible ⟨⟨2005, 8, 1⟩, none, false, false, false⟩ ⟨2027, 1, 1⟩ = none := by decide

/-- Uses that hinder regrowth are shut out for more than a year, unless the region lifts it. Reading adopted: the year runs from the fire; the text sets the length and no first day. [L:2003:43 art. 50] «incluirán el acotamiento temporal de aquellos aprovechamientos o actividades incompatibles con su regeneración por un plazo que deberá ser superior a un año, salvo levantamiento del acotado por autorización expresa de dicho órgano» «Lo dispuesto en este artículo se entiende sin perjuicio de lo previsto en el capítulo II del título XVII de la Ley Orgánica 10/1995» -/
def grazingAfterFireLawful (fire day regionalEnd : Date) (expresslyLifted : Bool) : Bool :=
  expresslyLifted || (decide (fire.addYears 1 < day) && decide (regionalEnd ≤ day))

/-- Town plans: report of the forest office, binding for catalogued or protective forest; forest of the public domain may not be urbanised at all.
    [L:2003:43 art. 39] «Los instrumentos de planeamiento urbanístico, cuando afecten a la calificación de terrenos forestales, requerirán el informe de la Administración competente en gestión forestal. Dicho informe será vinculante si se trata de montes catalogados o protectores.» «deberán quedar preservados por la ordenación territorial y urbanística, de su transformación mediante la urbanización» -/
def urbanisationByPlanPossible (o : Ownership) (protective reportAsked reportFavourable : Bool) : Bool :=
  !o.publicDomain && reportAsked && (reportFavourable || !protective)

/-! ## Felling -/

/-- The owner of the land owns what grows on it, wild fruit included. [L:2003:43 art. 36] «El titular del monte será en todos los casos el propietario de los recursos forestales producidos en su monte, incluidos frutos espontáneos, y tendrá derecho a su aprovechamiento conforme a lo establecido en esta ley y en la normativa autonómica.» So a third person who picks or fells needs his leave. -/
def pickingNeedsOwner (pickerIsOwner : Bool) : Bool := !pickerIsOwner

structure Felling where
  managedByRegion : Bool
  /-- A management plan covers the forest and foresees this felling. -/
  foreseenInPlan : Bool
  rotationYears : Nat
  /-- Cubic metres of timber. -/
  timber : Nat
  /-- Steres of firewood. -/
  firewood : Nat
  forOwnHousehold : Bool
  /-- Lower limits of the region for small fellings, if it has set any. -/
  regionalTimberLimit : Option Nat
  regionalFirewoodLimit : Option Nat
  deriving DecidableEq, Repr

inductive Title where
  | responsibleStatement | priorAuthorisation
  deriving DecidableEq, Repr

/-- Under ten cubic metres of timber or twenty steres of firewood; the region can set less, not more. Reading adopted: when both are cut, both must stay under.
    [L:2003:43 art. 37] «Se considerarán aprovechamientos de menor cuantía los inferiores a 10 metros cúbicos de madera o a 20 estéreos de leñas, salvo que las comunidades autónomas establezcan para su territorio cuantías menores.» -/
def Felling.small (f : Felling) : Bool :=
  decide (f.timber < min 10 (f.regionalTimberLimit.getD 10)) && decide (f.firewood < min 20 (f.regionalFirewoodLimit.getD 20))

/-- What the owner needs before felling. With a plan that foresees it, a statement; without one, leave, except for short rotations (under twenty years, or species named by the region) and small household fellings, for which a statement is enough. Reading adopted: a plan that does not foresee the felling is no plan for it. Nothing is ever felled without a word to the forest office. `none` in forests that the region manages, for which its own rules decide.
    [L:2003:43 art. 37] «En los montes no gestionados por dicho órgano forestal, estos aprovechamientos estarán sometidos a las siguientes condiciones básicas» «el titular de la explotación del monte deberá remitir la declaración responsable del aprovechamiento al órgano forestal de la comunidad autónoma» «En caso de no existir dichos instrumentos, estos aprovechamientos requerirán autorización administrativa previa, salvo que se trate de aprovechamientos maderables o leñosos a turno corto o domésticos de menor cuantía, en cuyo caso deberá comunicar, mediante una nueva declaración responsable, que concurren las circunstancias por las que no es necesaria dicha autorización.» «aquéllos cuyo turno sea inferior a 20 años» «Lo dispuesto en los párrafos anteriores se entiende sin perjuicio de lo establecido en la disposición adicional undécima» [L:2003:43 art. 23] «A falta de dicho instrumento, la gestión del titular conllevará la necesaria autorización previa para los aprovechamientos forestales en los términos que la comunidad autónoma establezca conforme a lo dispuesto en los artículos 36 y 37 de esta ley.» «Los montes privados se gestionan en la forma que disponga su titular, sin perjuicio de lo dispuesto en la legislación específica y en el Código Civil.» -/
def Felling.title (f : Felling) (shortRotationSpeciesOfRegion : Bool) : Option Title :=
  if f.managedByRegion then none
  else if f.foreseenInPlan || decide (f.rotationYears < 20) || shortRotationSpeciesOfRegion || (f.forOwnHousehold && f.small) then some .responsibleStatement
  else some .priorAuthorisation

/-- Eucalyptus on a rotation of fifteen years: a statement. Oaks for sale, or ten cubic metres for the own hearth: leave. -/
theorem felling_examples :
    Felling.title ⟨false, false, 15, 300, 0, false, none, none⟩ false = some .responsibleStatement ∧
    Felling.title ⟨false, false, 80, 9, 0, false, none, none⟩ false = some .priorAuthorisation ∧
    Felling.title ⟨false, false, 80, 9, 0, true, none, none⟩ false = some .responsibleStatement ∧
    Felling.title ⟨false, false, 80, 10, 0, true, none, none⟩ false = some .priorAuthorisation ∧
    Felling.title ⟨false, false, 80, 9, 0, true, some 5, none⟩ false = some .priorAuthorisation := by decide

/-- A plan never makes the owner's path harder. -/
theorem plan_helps (f : Felling) (s : Bool) (h : f.title s = some .responsibleStatement) :
    ({ f with foreseenInPlan := true } : Felling).title s = some .responsibleStatement := by
  simp only [Felling.title] at h ⊢
  split at h
  · simp at h
  · rename_i hm
    simp [hm]

/-- Quantity really cut, for timber or wood that is sold: told within a month of the end. [L:2003:43 art. 37] «deberá comunicar la cuantía realmente obtenida al órgano forestal autonómico en el plazo máximo de un mes desde su finalización» -/
def quantityToldUntil (p : Place) (ended : Date) : Date := adminExpiry p ended (.months 1)

/-! ## Fire -/

/-- Everyone who sees a forest fire must call. [L:2003:43 art. 45] «Toda persona que advierta la existencia o iniciación de un incendio forestal estará obligada a avisar a la autoridad competente o a los servicios de emergencia y, en su caso, a colaborar, dentro de sus posibilidades, en la extinción del incendio.» -/
def mustReport (seesFire : Bool) : Bool := seesFire

/-! ## Infringements -/

inductive Grade where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Grades that the words of article 68 fit, for the infringements of letters a) to n) of article 67: change of use without leave, felling without title, fire, dumping, driving off the roads and others. Costs of replacement in cents, time of repair in months.
    [L:2003:43 art. 67] «El cambio de uso forestal o la realización de actividades en contra del uso forestal, sin autorización.» «La corta, quema, arranque o inutilización de ejemplares arbóreos o arbustivos de especies forestales, salvo casos excepcionales autorizados singularmente» «El empleo de fuego en los montes y áreas colindantes en las condiciones, épocas, lugares o para actividades no autorizadas.» «La realización de aprovechamientos forestales sin autorización administrativa o declaración responsable del titular» «El vertido o el abandono no autorizados de residuos, materiales o productos de cualquier naturaleza en terrenos forestales.» «así como la circulación con vehículos a motor atravesando terrenos fuera de carreteras, caminos, pistas o cualquier infraestructura utilizable a tal fin, excepto cuando haya sido expresamente autorizada» «sin perjuicio de lo que disponga al respecto la legislación autonómica»
    [L:2003:43 art. 68] «daños con unos costes de reposición iguales o superiores a 1.000.000 euros o cuyo plazo de reparación o restauración sea superior a 10 años» «daños con unos costes de reposición iguales o superiores a 10.000 euros e inferiores a 1.000.000 euros o cuyo plazo de reparación o restauración sea inferior a 10 años y superior a seis meses» «cuando los hechos constitutivos de la infracción no hayan causado daños al monte o cuando, habiendo daño, tenga unos costes de reposición inferiores a 10.000 euros o el plazo para su reparación o restauración no exceda de seis meses» -/
def fits (g : Grade) (cost : NatCents) (months : Nat) : Bool :=
  match g with
  | .verySerious => decide (euros 1000000 ≤ cost) || decide (120 < months)
  | .serious => (decide (euros 10000 ≤ cost) && decide (cost < euros 1000000)) || (decide (months < 120) && decide (6 < months))
  | .minor => decide (cost < euros 10000) || decide (months ≤ 6)

/-- Every damage falls under some grade. -/
theorem some_grade_fits (c m : Nat) : fits .minor c m = true ∨ fits .serious c m = true ∨ fits .verySerious c m = true := by
  have key : c < 1000000 ∨ (1000000 ≤ c ∧ c < 100000000) ∨ 100000000 ≤ c := by omega
  rcases key with h | ⟨h, k⟩ | h
  · have e : decide (c < euros 10000) = true := decide_eq_true h
    exact Or.inl (by simp only [fits, e, Bool.true_or])
  · have e : decide (euros 10000 ≤ c) = true := decide_eq_true h
    have e' : decide (c < euros 1000000) = true := decide_eq_true k
    exact Or.inr (Or.inl (by simp only [fits, e, e', Bool.true_and, Bool.true_or]))
  · have e : decide (euros 1000000 ≤ c) = true := decide_eq_true h
    exact Or.inr (Or.inr (by simp only [fits, e, Bool.true_or]))

/-- FINDING: the grades overlap, since each is met by the cost or by the time alone. Damage of 5 000 euros that takes eleven years to heal is minor and very serious by the words of the article; a loss of a million repaired within six months too. The fines are 100 and 1 000 000 euros apart. -/
theorem grades_overlap :
    fits .minor (euros 5000) 132 = true ∧ fits .verySerious (euros 5000) 132 = true ∧
    fits .minor (euros 1000000) 6 = true ∧ fits .verySerious (euros 1000000) 6 = true := by decide

/-- Relapse: a new infringement within one, two or five years of the final decision, by the grade of which the text speaks.
    [L:2003:43 art. 68] «La reincidencia, entendiendo por ésta que el infractor haya cometido una infracción leve, grave o muy grave en el plazo de un año si es leve, dos años si es grave y cinco años si es muy grave, contados desde que recaiga la resolución sancionadora firme.» -/
def Grade.relapseYears : Grade → Nat
  | .minor => 1 | .serious => 2 | .verySerious => 5

def relapse (g : Grade) (finalDecision committed : Date) : Bool :=
  decide (finalDecision ≤ committed) && decide (committed ≤ finalDecision.addYears g.relapseYears)

/-- Letter 1.d and letter 2.f. -/
def relapseGrades (isRelapse : Bool) : List Grade := if isRelapse then [.verySerious, .serious] else []

/-- FINDING: relapse stands with the same words in the list of the very serious (1.d) and in that of the serious infringements (2.f): one and the same act has two grades and the act does not say which. -/
theorem relapse_has_two_grades : relapseGrades (relapse .minor ⟨2026, 1, 10⟩ ⟨2026, 9, 1⟩) = [.verySerious, .serious] := by decide

/-- Sale of illegally cut timber, by its value. [L:2003:43 art. 68] «cuando el valor de la madera objeto de incumplimiento superare los 200.000 euros» «sea igual o menor que 200.000 euros pero mayor que 50.000 euros» «no supere los 50.000 euros» «será sanción accesoria el comiso de los bienes comercializados que constituyen el objeto de la infracción» -/
def illegalTimberGrade (value : NatCents) : Grade :=
  if euros 200000 < value then .verySerious else if euros 50000 < value then .serious else .minor

/-- [L:2003:43 art. 74] «Las infracciones leves, de 100 a 1.000 euros.» «Las infracciones graves, de 1.001 a 100.000 euros.» «Las infracciones muy graves, de 100.001 a 1.000.000 euros, salvo que el importe de la madera indebidamente comercializada, o el doble del coste de reposición del daño causado, fueran superiores al millón de euros. En este caso, la sanción será equivalente al importe mayor.» -/
def fineRange (g : Grade) (timberValue replacementCost : NatCents) : NatCents × NatCents :=
  match g with
  | .minor => (euros 100, euros 1000)
  | .serious => (euros 1001, euros 100000)
  | .verySerious =>
      let m := max timberValue (2 * replacementCost)
      if euros 1000000 < m then (m, m) else (euros 100001, euros 1000000)

/-- Above half a million of damage the fine is no longer a range but twice the damage. -/
theorem fine_follows_damage (c : Nat) (h : euros 500000 < c) : fineRange .verySerious 0 c = (2 * c, 2 * c) := by
  have h' : (50000000 : Nat) < c := h
  have e : max 0 (2 * c) = 2 * c := by omega
  have h2 : euros 1000000 < 2 * c := by show (100000000 : Nat) < 2 * c; omega
  simp [fineRange, e, h2]

/-- Limitation of the infringement, from the day it was committed, and of the sanction, from the day after it became final. The duty to repair damage to forest of the public domain never lapses.
    [L:2003:43 art. 71] «será de cinco años para las muy graves, tres años para las graves y un año para las leves» [L:2003:43 art. 80] «Las sanciones impuestas por la comisión de faltas muy graves prescribirán a los cinco años, en tanto que las impuestas por faltas graves o leves lo harán a los dos años y al año, respectivamente.» [L:2003:43 art. 77] «Sin perjuicio de las sanciones penales o administrativas que en cada caso procedan, el infractor deberá reparar el daño causado» «Esta obligación es imprescriptible en el caso de daños al dominio público forestal.» -/
def Grade.limitationYears : Grade → Nat
  | .minor => 1 | .serious => 3 | .verySerious => 5
def Grade.sanctionYears : Grade → Nat
  | .minor => 1 | .serious => 2 | .verySerious => 5
def repairNeverLapses (o : Ownership) : Bool := o.publicDomain

/-- If the offender gained more than the highest fine, he can be asked for up to twice the gain besides. [L:2003:43 art. 77] «Podrá requerirse asimismo indemnización en los casos en que el beneficio económico del infractor sea superior a la máxima sanción prevista. Esta indemnización será como máximo el doble de la cuantía de dicho beneficio» -/
def gainIndemnityMax (gain highestFine : NatCents) : NatCents := if highestFine < gain then 2 * gain else 0

/-- Each coercive fine. [L:2003:43 art. 78] «no superará el 20 por ciento de la multa fijada por la infracción cometida» A sanction can be cut if the harm is put right in the time given: [L:2003:43 art. 76] «Podrá reducirse la sanción o su cuantía, siempre y cuando el infractor haya procedido a corregir la situación creada por la comisión de la infracción en el plazo que se señale en el correspondiente requerimiento.» -/
def coerciveFineMax (fine : NatCents) : NatCents := fine / 5

end SpanishLaw.Public.Forests
