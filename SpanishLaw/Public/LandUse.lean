import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Land and town planning: sale of land, duties of the owner, permits, agreements, valuation

Real Decreto Legislativo 7/2015. Planning itself, building licences and their sanctions are matters of the communities; the coast is in `Coasts`. The articles used here are State law for the whole territory, as basic conditions of property or as civil, expropriation, procedural and economic law: [RDLEG:2015:7 art. df-2] «sobre legislación civil, procedimiento administrativo común y expropiación forzosa y sistema de responsabilidad de las Administraciones Públicas». The laws of the communities add to them; where the State act leaves a point to them, it is an input or `none`.

COVERS RDLEG:2015:7 11, 13, 15-16, 18-19, 21, 25-28, 34-38, 47-50, 52, 55, 61-63, dt-3, df-2
LEFT OUT RDLEG:2015:7 13: ordinary use of rural land, rights before the works, protected areas
LEFT OUT RDLEG:2015:7 df-2: Ceuta and Melilla, civil law of the communities, further titles of competence
LEFT OUT RDLEG:2015:7 11: use without licence, declaration of first occupation
LEFT OUT RDLEG:2015:7 16: links to the networks
LEFT OUT RDLEG:2015:7 18: other duties of the developer and their substitutes
LEFT OUT RDLEG:2015:7 19: rehousing after expropriation
LEFT OUT RDLEG:2015:7 21: villages in the country
LEFT OUT RDLEG:2015:7 25: approval by silence
LEFT OUT RDLEG:2015:7 26: building complexes
LEFT OUT RDLEG:2015:7 28: finished works in detail
LEFT OUT RDLEG:2015:7 35, 36: valuation of crops, leases and concessions
LEFT OUT RDLEG:2015:7 47: other exceptions to reversion
LEFT OUT RDLEG:2015:7 48: buildings outside the plan, occupied land
LEFT OUT RDLEG:2015:7 52: other uses of public land, reduction of debt
LEFT OUT RDLEG:2015:7 dt-3: land valued by the act of 1998
-/

namespace SpanishLaw.Public.LandUse

open SpanishLaw.Core

/-! ## Sale of land -/

structure LandSale where
  /-- Not open to private use or building, or with buildings outside the plan, or meant for price-controlled dwellings. -/
  planningBurden : Bool
  planningBurdenStated : Bool
  /-- In an operation of urban development with duties still to perform. -/
  pendingDuties : Bool
  pendingDutiesStated : Bool
  deriving DecidableEq, Repr

/-- What the deed must state, and the remedy: rescission within four years and damages. The text does not say from when the four years run: the start is an input.
    [RDLEG:2015:7 art. 27] «En las enajenaciones de terrenos, debe hacerse constar en el correspondiente título» «La situación urbanística de los terrenos, cuando no sean susceptibles de uso privado o edificación, cuenten con edificaciones fuera de ordenación o estén destinados a la construcción de viviendas sujetas a algún régimen de protección pública que permita tasar su precio máximo de venta, alquiler u otras formas de acceso a la vivienda.» «Los deberes legales y las obligaciones pendientes de cumplir, cuando los terrenos estén sujetos a una de las actuaciones a que se refiere el apartado 1 del artículo 7.»
    «faculta al adquirente para rescindir el contrato en el plazo de cuatro años y exigir la indemnización que proceda conforme a la legislación civil» -/
def LandSale.complete (s : LandSale) : Bool := (!s.planningBurden || s.planningBurdenStated) && (!s.pendingDuties || s.pendingDutiesStated)

def buyerMayRescind (s : LandSale) (termStarts today : Date) : Bool := !s.complete && decide (today ≤ civilExpiry termStarts (.years 4))

/-- A deed that states both leaves no rescission under this article. -/
theorem stated_no_rescission (b d : Bool) (x y : Date) : buyerMayRescind ⟨b, true, d, true⟩ x y = false := by
  cases b <;> cases d <;> simp [buyerMayRescind, LandSale.complete]

theorem unbuildable_not_said : buyerMayRescind ⟨true, false, false, false⟩ ⟨2024, 5, 20⟩ ⟨2028, 5, 20⟩ = true := by decide

/-- The buyer takes the duties over; promises of the seller to the administration only if registered and able to change real rights.
    [RDLEG:2015:7 art. 27] «El nuevo titular queda subrogado en los derechos y deberes del anterior propietario, así como en las obligaciones por éste asumidas frente a la Administración competente y que hayan sido objeto de inscripción registral, siempre que tales obligaciones se refieran a un posible efecto de mutación jurídico-real.» -/
inductive Burden where
  | dutyByLaw
  | promiseToAdministration (registered affectsRealRights : Bool)
  deriving DecidableEq, Repr

def Burden.bindsBuyer : Burden → Bool
  | .dutyByLaw => true
  | .promiseToAdministration r a => r && a

/-- The duties of the law pass whatever the deed says; an unregistered promise of the seller does not. -/
theorem law_binds_buyer : Burden.bindsBuyer .dutyByLaw = true ∧ Burden.bindsBuyer (.promiseToAdministration false true) = false := by decide

/-! ## Division of land -/

inductive Transfer where
  | wholeProperty | plainShare | shareWithExclusivePiece | splitPlot | companyShareWithPiece
  deriving DecidableEq, Repr

/-- Division only if each part meets the rules; the sale of shares with exclusive use of a piece counts as division; on country land outside an operation of urban development plots for building are forbidden. `partsMeetRules`: also the leave that the law of the community asks for, without which the notary may not draw the deed.
    [RDLEG:2015:7 art. 26] «sólo es posible si cada una de las resultantes reúne las características exigidas por la legislación aplicable y la ordenación territorial y urbanística» «Esta regla es también aplicable a la enajenación, sin división ni segregación, de participaciones indivisas a las que se atribuya el derecho de utilización exclusiva de porción o porciones concretas de la finca, así como a la constitución de asociaciones o sociedades en las que la cualidad de socio incorpore dicho derecho de utilización exclusiva.»
    [RDLEG:2015:7 art. 16] «En este suelo quedan prohibidas las parcelaciones urbanísticas» -/
def Transfer.countsAsDivision : Transfer → Bool
  | .wholeProperty | .plainShare => false
  | _ => true

def Transfer.lawful (t : Transfer) (partsMeetRules rural forBuildingPlots : Bool) : Bool :=
  !t.countsAsDivision || (partsMeetRules && !(rural && forBuildingPlots))

theorem hidden_plots (a : Bool) : Transfer.lawful .shareWithExclusivePiece a true true = false := by cases a <;> rfl

/-! ## Permits -/

inductive BuildingWork where
  | newBuilding | earthMovement | prefabricatedHouse
  /-- Construction and installations that are not a building. -/
  | otherNewInstallation
  | otherWork
  deriving DecidableEq, Repr

/-- Building needs an express act; silence means no for new buildings and earth movements, and nobody gains by silence what the plan forbids. For other works the law of the community decides: `none`. The Constitutional Court (judgments 143/2017 and 75/2018) annulled the same rule for divisions of land and for the felling of trees in development. For prefabricated houses and other new installations it upheld the rule only in the terms of its ground 23, which is not in the text here: `none` as well.
    [RDLEG:2015:7 art. 11] «En ningún caso podrán entenderse adquiridas por silencio administrativo facultades o derechos que contravengan la ordenación territorial o urbanística.» «serán expresos, con silencio administrativo negativo, los actos que autoricen» «Movimientos de tierras, explanaciones» «Las obras de edificación» «La ubicación de casas prefabricadas e instalaciones similares, ya sean provisionales o permanentes.» -/
def permitBySilence (w : BuildingWork) (contraryToPlan : Bool) : Option Bool :=
  if contraryToPlan then some false
  else match w with
    | .newBuilding | .earthMovement => some false
    | .prefabricatedHouse | .otherNewInstallation | .otherWork => none

/-- Lease or right of superficies of provisional works on land waiting for development: it ends by itself with the order to demolish or clear, outside the acts on leases, with no right to a new home or to return.
    [RDLEG:2015:7 art. 13] «estarán excluidos del régimen especial de arrendamientos rústicos y urbanos, y, en todo caso, finalizarán automáticamente con la orden de la Administración urbanística acordando la demolición o desalojo para ejecutar los proyectos de urbanización. En estos supuestos no existirá derecho de realojamiento, ni de retorno.» -/
def provisionalLeaseRuns (orderToClear : Option Date) (day : Date) : Bool := match orderToClear with
  | none => true
  | some d => decide (day < d)

/-- Building rights foreseen by the plan are not yet property. [RDLEG:2015:7 art. 11] «La patrimonialización de la edificabilidad se produce únicamente con su realización efectiva» [RDLEG:2015:7 art. 28] «la aportación del acto de conformidad, aprobación o autorización administrativa que requiera la obra» -/
def buildingRightOwned (built dutiesMet : Bool) : Bool := built && dutiesMet

/-- An act against the plan for green zones is void. [RDLEG:2015:7 art. 55] «Serán nulos de pleno derecho los actos administrativos de intervención que se dicten con infracción de la ordenación de las zonas verdes o espacios libres previstos en los instrumentos de ordenación urbanística.» -/
def permitVoid (againstGreenZone : Bool) : Bool := againstGreenZone

/-! ## Upkeep of buildings -/

/-- What the owner must bear, in cents: half the present cost of an equal new building; up to three quarters if he left the ordered works undone without cause and the law of the community says so. Beyond it the administration that orders pays.
    [RDLEG:2015:7 art. 15] «El deber legal de conservación constituye el límite de las obras que deban ejecutarse a costa de los propietarios. Cuando se supere dicho límite, correrán a cargo de los fondos de la Administración» «se establece en la mitad del valor actual de construcción de un inmueble de nueva planta, equivalente al original» «podrá elevarse, si así lo dispone la legislación autonómica, hasta el 75% del coste de reposición» -/
def ownersShare (cost replacement : Nat) (unjustifiedDefault regionalLawRaises : Bool) : Nat :=
  min cost (if unjustifiedDefault && regionalLawRaises then replacement * 3 / 4 else replacement / 2)

theorem share_within_cost (c r : Nat) (a b : Bool) : ownersShare c r a b ≤ c := Nat.min_le_left _ _

theorem share_example : ownersShare 30000000 40000000 false true = 20000000 ∧ ownersShare 30000000 40000000 true true = 30000000 := by decide

/-- The tenant put out by works on a single building: provisional lodging and return, for the rest of the contract, against the owner. The new home, in square metres: at least half of the old one and at least ninety; as large as the old one if that was below ninety.
    [RDLEG:2015:7 art. 19] «tendrán el derecho a un alojamiento provisional, así como a retornar cuando sea posible, siendo ambos derechos ejercitables frente al dueño de la nueva edificación, y por el tiempo que reste hasta la finalización del contrato» «cuya superficie no sea inferior al cincuenta por ciento de la anterior y siempre que tenga, al menos, noventa metros cuadrados, o no inferior a la que tuviere, si no alcanzaba dicha superficie» -/
def returnHomeLeast (oldSquareMetres : Nat) : Nat := if oldSquareMetres < 90 then oldSquareMetres else max 90 ((oldSquareMetres + 1) / 2)

theorem return_examples : returnHomeLeast 70 = 70 ∧ returnHomeLeast 120 = 90 ∧ returnHomeLeast 200 = 100 := by decide

/-! ## Developers and agreements with the administration -/

/-- Share of the building volume to be given to the administration, in basis points: 5 to 15 per cent, by exception down or up to 20 where the law of the community allows it. Where only the building volume in town is raised, the share counts on the increase alone.
    [RDLEG:2015:7 art. 18] «Con carácter general, el porcentaje a que se refiere el párrafo anterior no podrá ser inferior al 5 por ciento ni superior al 15 por ciento.» «hasta alcanzar un máximo del 20 por ciento en el caso de su incremento» -/
def cessionLawful (bps : Nat) (exceptionReasoned : Bool) : Bool := if exceptionReasoned then decide (bps ≤ 2000) else decide (500 ≤ bps) && decide (bps ≤ 1500)

/-- An agreement on planning goes to public information and is published.
    [RDLEG:2015:7 art. 25] «los convenios que con dicho objeto vayan a ser suscritos por la Administración competente, deben ser sometidos al trámite de información pública» «y deben publicarse en la forma y con el contenido que determinen las leyes» -/
def agreementProcedureKept (publicInformation published : Bool) : Bool := publicInformation && published

inductive Court where
  | administrative | civil
  deriving DecidableEq, Repr

inductive Dispute where
  | planningAgreement | breachOfPlanByAnyone | distanceBetweenNeighbours
  deriving DecidableEq, Repr

/-- Agreements with the administration go to the administrative courts, also on land given for building; anyone may sue there for the plan; neighbours can go to the civil court for distances, wells and nuisance.
    [RDLEG:2015:7 art. 61] «Tendrán carácter jurídico administrativo todas las cuestiones que se suscitaren con ocasión o como consecuencia de los actos y convenios regulados en la legislación urbanística aplicable entre los órganos competentes de las Administraciones Públicas y los propietarios, individuales o asociados, o promotores de actuaciones de transformación urbanística»
    [RDLEG:2015:7 art. 62] «Será pública la acción para exigir ante los órganos administrativos y los Tribunales Contencioso-Administrativos la observancia de la legislación y demás instrumentos de ordenación territorial y urbanística.» [RDLEG:2015:7 art. 63] «podrán exigir ante los tribunales ordinarios la demolición de las obras e instalaciones que vulneren lo dispuesto respecto a la distancia entre construcciones, pozos, cisternas, o fosas» -/
def Dispute.court : Dispute → Court
  | .planningAgreement | .breachOfPlanByAnyone => .administrative
  | .distanceBetweenNeighbours => .civil

/-- Land given over by developers and meant for price-controlled dwellings may never be sold, nor resold, above the legal price of the land. [RDLEG:2015:7 art. 52] «no podrán ser adjudicados, ni en dicha transmisión ni en las sucesivas, por un precio superior al valor máximo de repercusión del suelo sobre el tipo de vivienda de que se trate» -/
def resaleLawful (publicLandForProtectedDwellings : Bool) (price ceiling : Nat) : Bool := !publicLandForProtectedDwellings || decide (price ≤ ceiling)

/-! ## Valuation and expropriation -/

inductive Occasion where
  | expropriation | forcedSale | publicLiability | sharingOfBurdensWithoutAgreement | freeSale
  deriving DecidableEq, Repr

/-- Where the rules of value apply; a price between private persons is free. [RDLEG:2015:7 art. 34] «La fijación del justiprecio en la expropiación, cualquiera que sea la finalidad de ésta y la legislación que la motive.» «La fijación del precio a pagar al propietario en la venta o sustitución forzosas.» «La determinación de la responsabilidad patrimonial de la Administración Pública.» -/
def Occasion.valuedByAct : Occasion → Bool
  | .freeSale => false
  | _ => true

inductive Land where
  | rural | urbanised
  deriving DecidableEq, Repr

/-- What the plan promises does not count: land classed for building is rural until the works are finished. In town: urbanised under the plan, or served by the networks, or built up in the share that the law of the community fixes (`oneOfThree`); a ring road next to the land is not enough. Old villages in the country count as urbanised when that law treats them so (`recognisedVillage`).
    [RDLEG:2015:7 art. 21] «Estar ocupado por la edificación, en el porcentaje de los espacios aptos para ella que determine la legislación de ordenación territorial o urbanística» «el incluido en los núcleos rurales tradicionales legalmente asentados en el medio rural» «hasta que termine la correspondiente actuación de urbanización» «estando legalmente integrado en una malla urbana» «Haber sido urbanizado en ejecución del correspondiente instrumento de ordenación.» «Tener instaladas y operativas» -/
def situation (lawfullyInTownNetwork oneOfThree recognisedVillage : Bool) : Land :=
  if (lawfullyInTownNetwork && oneOfThree) || recognisedVillage then .urbanised else .rural

/-- Values in cents. Rural land: the yearly rent, real or possible, the higher, capitalised (it can be corrected upwards for its location: put the corrected sum). Built land in town: the higher of the comparison (land with lawful building) and the residual value of the land alone, less the duties still pending; a building in ruins counts as none. Lawful buildings and crops on rural land are valued apart and added. `_expectation`: what the building rights of the plan would add.
    [RDLEG:2015:7 art. 36] «mediante la capitalización de la renta anual real o potencial, la que sea superior» «En ninguno de los casos previstos en el apartado anterior podrán considerarse expectativas derivadas de la asignación de edificabilidades y usos por la ordenación territorial o urbanística que no hayan sido aún plenamente realizados.» [RDLEG:2015:7 art. 37] «el valor de la tasación será el superior de los siguientes» «por el método de comparación» «por el método residual del apartado 1 de este artículo, aplicado exclusivamente al suelo» [RDLEG:2015:7 art. 35] «El valor del suelo corresponde a su pleno dominio, libre de toda carga, gravamen o derecho limitativo de la propiedad.» -/
def valueOf (l : Land) (capitalisedRent _expectation comparison residual : Nat) (lawfullyBuilt : Bool) : Nat :=
  match l with
  | .rural => capitalisedRent
  | .urbanised => if lawfullyBuilt then max comparison residual else residual

/-- A farmer whose field the plan has already classed for dwellings is paid for the land as for a field. Apart from it he may have a claim for the lost right to take part in the development, on the conditions of article 38, not worked out here (the Constitutional Court annulled the equal rule of the former act on the case of prevented exercise, judgment 218/2015): [RDLEG:2015:7 art. 38] «Procederá valorar la facultad de participar en la ejecución de una actuación de nueva urbanización cuando concurran los siguientes requisitos» -/
theorem expectations_ignored (r e1 e2 c s : Nat) (b : Bool) : valueOf .rural r e1 c s b = valueOf .rural r e2 c s b := rfl

/-- An unlawful building adds nothing to the value of the plot. -/
theorem unlawful_building_worthless (r e c1 c2 s : Nat) : valueOf .urbanised r e c1 s false = valueOf .urbanised r e c2 s false := rfl

/-- Return to the owner when the use changes: not once the public use was there for eight years, or the new use is also public. For delay, only where the land was expropriated for urbanisation: ten years without finished works.
    [RDLEG:2015:7 art. 47] «hubiera sido efectivamente implantado y mantenido durante ocho años, o bien que el nuevo uso asignado al suelo sea igualmente dotacional público» «cuando hayan transcurrido diez años desde la expropiación sin que la urbanización se haya concluido» -/
def reversionOnChange (yearsOfPublicUse : Nat) (newUsePublic otherException : Bool) : Bool := decide (yearsOfPublicUse < 8) && !newUsePublic && !otherException
def reversionForDelay (expropriated today : Date) (finished : Bool) : Bool := !finished && decide (expropriated.addYears 10 < today)

/-- Expropriation or forced sale for breach of the duty to build or to keep up: at least half the value stays with the owner. [RDLEG:2015:7 art. 49] «nunca podrá ser minorado por la legislación reguladora de la ordenación territorial y urbanística en un porcentaje superior al 50 por ciento de su valor» [RDLEG:2015:7 art. 50] «se adjudicará mediante procedimiento con publicidad y concurrencia» -/
def leastForOwner (value : Nat) : Nat := value - value / 2

/-- Compensation when a permit is annulled, late without reason or wrongly refused; never with intent or grave fault of the one harmed. [RDLEG:2015:7 art. 48] «La anulación de los títulos administrativos habilitantes de obras y actividades, así como la demora injustificada en su otorgamiento y su denegación improcedente. En ningún caso habrá lugar a indemnización si existe dolo, culpa o negligencia graves imputables al perjudicado.» -/
def compensationForPermit (annulledOrLateOrWronglyRefused graveFaultOfVictim : Bool) : Bool := annulledOrLateOrWronglyRefused && !graveFaultOfVictim

end SpanishLaw.Public.LandUse
