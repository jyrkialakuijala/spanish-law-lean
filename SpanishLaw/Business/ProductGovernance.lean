import SpanishLaw.Business.ClientClassification

/-!
# Product governance: making, approving and distributing financial instruments

What the maker of an instrument must do before it is sold, how the target market is set, what the distributor may sell to whom, warnings, reviews and the ban of
professional-only complex instruments for retail clients.

COVERS L:2023:6 199
COVERS RD:2023:813 87, 123-139
LEFT OUT L:2023:6 199: power of the securities commission to detail the target market
LEFT OUT L:2023:6 176, 196: used for the exemptions, see `ConflictsAndControl` and `ClientClassification`
LEFT OUT RD:2023:813 87: continuity of the services and safety of services at a distance
LEFT OUT RD:2023:813 123, 129, 131, 135: general duty of proportion, extent of the information between maker and distributor, choice of the range
LEFT OUT RD:2023:813 134: how far a seller must search for public information on products of makers who are not under the directive
Scope: articles 87 and 123 to 139 of the decree bind investment firms and, through its article 5, national advice firms; they are not in the lists for banks (22.3) and fund managers (23), who have articles 176.2.c) and d) and 199 of the law.
READING: the exemptions of articles 199.3 and 87.4 name articles 199.1-2 and 87.1-3; articles 123 to 139, which carry those out, are taken to fall away with them, but not the ban of article 128.2 nor the information of article 87.5.
What a client needs and whether a cost undermines the return is a finding, not computed here.
-/

namespace SpanishLaw.Business.ProductGovernance

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ClientClass Service ProviderKind)

/-! ## Scope -/

/-- The instrument, as far as the rules on products look at it. -/
structure Instrument where
  complex : Bool
  /-- Bond without structure, or with no embedded derivative but a make-whole clause (*cláusula de reintegración*). -/
  plainBond : Bool
  /-- Marketed or distributed only to eligible counterparties. -/
  onlyEligibleCounterparties : Bool
  /-- The terms of the issue say that it is only for professionals or eligible counterparties. -/
  termsExcludeRetail : Bool
  tradedOnVenue : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 199] «Se exceptúa del cumplimiento de lo dispuesto en los dos apartados anteriores a las empresas de servicios de inversión cuando los instrumentos financieros se comercialicen o distribuyan exclusivamente entre contrapartes elegibles o cuando el servicio de inversión que presten las
    empresas de servicios de inversión se refiera a bonos no estructurados o sin más derivados implícitos que una cláusula de reintegración» [RD:2023:813 art. 87] «Las obligaciones establecidas en los tres apartados anteriores no serán de aplicación a las entidades que presten servicios en relación a los
    bonos sin más derivados implícitos que una cláusula de reintegración» -/
def Instrument.governed (i : Instrument) : Bool := !(i.plainBond || i.onlyEligibleCounterparties)

/-! ## The maker -/

/-- The five points of the target market. [RD:2023:813 art. 128] «contemplará, al menos, las siguientes categorías: i) Tipo de cliente, ii) conocimiento y experiencia, iii) situación financiera en especial en relación a la capacidad para soportar pérdidas, iv) tolerancia al riesgo y compatibilidad del perfil
    riesgo-beneficio del producto con el mercado objetivo definido; y v) objetivos y necesidades del cliente» -/
structure TargetMarket where
  clientType : Bool
  knowledgeAndExperience : Bool
  financialSituation : Bool
  riskTolerance : Bool
  objectivesAndNeeds : Bool
  /-- The clients with whom the instrument does not agree. [RD:2023:813 art. 128] «como los tipos que son incompatibles con el instrumento financiero, salvo en el caso de que los instrumentos financieros tengan en cuenta factores de sostenibilidad» and for distributors [RD:2023:813 art. 133] «salvo en el caso de que los instrumentos financieros tengan en cuenta factores de sostenibilidad» -/
  incompatibleClients : Bool
  deriving DecidableEq, Repr

def TargetMarket.complete (t : TargetMarket) (sustainabilityFactors : Bool) : Bool :=
  t.clientType && t.knowledgeAndExperience && t.financialSituation && t.riskTolerance && t.objectivesAndNeeds && (t.incompatibleClients || sustainabilityFactors)

/-- What the maker did before the launch of a product. -/
structure Approval where
  /-- [RD:2023:813 art. 87] «un proceso para la aprobación de cada uno de los instrumentos y las adaptaciones significativas de los instrumentos existentes antes de su comercialización o distribución a la clientela» -/
  approvedBeforeMarketing : Bool
  /-- [RD:2023:813 art. 124] «analizarán los posibles conflictos de intereses cada vez que se produzca un instrumento financiero» -/
  conflictsAnalysed : Bool
  /-- The design lets the firm shed its own risk in assets it already holds, to the harm of the final clients. [RD:2023:813 art. 124] «al permitir a la empresa atenuar o eludir sus propios riesgos o exposición respecto a los activos subyacentes del producto, cuando la empresa de servicios de inversión ya mantenga tales activos por
      cuenta propia» -/
  shiftsOwnRiskToClients : Bool
  /-- [RD:2023:813 art. 125] «una amenaza para el funcionamiento ordenado o la estabilidad de los mercados financieros antes de lanzar el producto» -/
  marketThreatAssessed : Bool
  targetMarket : TargetMarket
  sustainabilityFactors : Bool
  /-- [RD:2023:813 art. 128] «Las empresas de servicios de inversión evaluarán el instrumento financiero en condiciones negativas» -/
  scenarioAnalysis : Bool
  /-- [RD:2023:813 art. 128] «No será necesario realizar el análisis previsto en este apartado en caso de que la información a suministrar por el productor del instrumento financiero ya incluya, en cumplimiento de la normativa que le resulte de aplicación, la elaboración de escenarios de rentabilidad.» -/
  scenariosAlreadyRequired : Bool
  /-- [RD:2023:813 art. 128] «Que el perfil de riesgo/retribución del instrumento financiero sea conforme con el mercado destinatario» «que el diseño del instrumento financiero obedezca a características que beneficien al cliente, y no a un modelo empresarial cuya rentabilidad se base en unos resultados adversos para los clientes» -/
  fitsTargetMarket : Bool
  /-- [RD:2023:813 art. 87] «garantizará que se evalúen todos los riesgos pertinentes para tal mercado destinatario y que la estrategia de distribución prevista sea coherente con dicho mercado» -/
  risksAssessedAndDistributionFits : Bool
  /-- Sold through other firms. -/
  throughDistributors : Bool
  /-- [RD:2023:813 art. 87] «pondrá a disposición de los distribuidores toda la información adecuada sobre estos y sobre el proceso de aprobación del producto» -/
  distributorsInformed : Bool
  /-- [RD:2023:813 art. 130] «Que los costes y cargos del instrumento financiero sean compatibles con las necesidades, objetivos y características del mercado destinatario, b) que los cargos no minen las expectativas de rendimiento» and «que no oculte los cargos ni sea demasiado compleja para su comprensión» -/
  costsExamined : Bool
  /-- Made together with others. -/
  coProducers : Bool
  /-- [RD:2023:813 art. 127] «definirán sus responsabilidades mutuas en un acuerdo escrito» -/
  writtenAgreement : Bool
  deriving DecidableEq, Repr

def Approval.lawful (a : Approval) : Bool :=
  a.approvedBeforeMarketing && a.conflictsAnalysed && !a.shiftsOwnRiskToClients && a.marketThreatAssessed && a.targetMarket.complete a.sustainabilityFactors &&
    (a.scenarioAnalysis || a.scenariosAlreadyRequired) && a.fitsTargetMarket && a.risksAssessedAndDistributionFits &&
    a.costsExamined && (!a.throughDistributors || a.distributorsInformed) && (!a.coProducers || a.writtenAgreement)

/-- Whether a maker may put the product on sale. For a bank or fund manager only the law speaks: without an approval beforehand, a design and a distribution for the target market the answer is no, with them the rest is `none`. -/
def mayLaunch (k : ProviderKind) (i : Instrument) (a : Approval) : Option Bool :=
  if !i.governed then some true
  else if k.decreeBinds 128 then some a.lawful
  else if !(a.approvedBeforeMarketing && a.fitsTargetMarket && a.risksAssessedAndDistributionFits) then some false
  else none

/-! ## Sales to clients -/

/-- The ban, which holds also on a trading venue. [RD:2023:813 art. 128] «Cuando se estén prestando servicios de inversión distintos de la gestión discrecional e individualizada de carteras, se prohíbe la venta a minoristas de instrumentos financieros complejos cuyas condiciones de emisión señalen que se dirigen solo a clientes
    profesionales o contrapartes elegibles, incluso aunque dichos instrumentos financieros se negocien en un centro de negociación.» `none` for banks and fund managers: a gap shown as a finding in `SuitabilityAppropriateness`. -/
def retailSaleBarred (k : ProviderKind) (i : Instrument) (c : ClientClass) (s : Service) : Option Bool :=
  if k.decreeBinds 128 then some (decide (c = .retail) && decide (s ≠ .portfolioManagement) && i.complex && i.termsExcludeRetail) else none

/-- One sale by a distributor. -/
structure Sale where
  client : ClientClass
  service : Service
  /-- The distributor set a target market of its own, or took over that of the maker. -/
  targetMarketSet : Bool
  /-- The distributor has what it needs to compare the client with the whole target market. -/
  canAssessMarket : Bool
  /-- [RD:2023:813 art. 136] «advertirá al cliente de que la empresa de servicios de inversión no puede garantizar la compatibilidad del cliente con el producto» -/
  warned : Bool
  deriving DecidableEq, Repr

/-- The warning is due outside advice and portfolio management; within them it is no way out, because the suitability test applies. [RD:2023:813 art. 136] «En tal caso, y siempre que se trate de un servicio distinto al asesoramiento o la gestión discrecional de carteras, advertirá al cliente» -/
def warningDue (s : Sale) : Bool := !s.canAssessMarket && decide (s.service ≠ .advice) && decide (s.service ≠ .portfolioManagement)

/-- [RD:2023:813 art. 136] «Las empresas de servicios de inversión determinarán el mercado destinatario para el instrumento financiero respectivo, aun cuando dicho mercado no haya sido definido por el productor.» With an eligible counterparty article 199 falls away by article 196.3. `none` where the decree does not bind the seller. -/
def Sale.lawful (s : Sale) (k : ProviderKind) (i : Instrument) : Option Bool :=
  match retailSaleBarred k i s.client s.service with
  | none => none
  | some true => some false
  | some false => some (!i.governed || s.client == .eligibleCounterparty || (s.targetMarketSet && (!warningDue s || s.warned)))

/-- How a distributor leaves the recommendations of the maker. -/
structure Deviation where
  justified : Bool
  /-- A service with more protection, or a narrower target market. -/
  moreProtective : Bool
  narrowerMarket : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 136] «El distribuidor podrá desviarse de las recomendaciones de distribución de la entidad que haya diseñado el producto si lo justifica convenientemente y en todo caso si ello implica proporcionar un servicio con mayor protección para el cliente o se restringe más el mercado objetivo definido por el
    productor.» -/
def Deviation.lawful (d : Deviation) : Bool := d.justified || d.moreProtective || d.narrowerMarket

/-- Who answers first when several firms distribute. [RD:2023:813 art. 139] «la empresa de servicios de inversión que mantenga la relación directa con el cliente será la responsable principal» «No obstante, las empresas de servicios de inversión intermediarias» pass the information on in both directions. -/
def mainResponsible (hasDirectRelation : Bool) : Bool := hasDirectRelation

/-- What a firm in the middle of the chain still owes. [RD:2023:813 art. 139] «la información de los productos pertinente se traslade del productor al distribuidor final en la cadena» «si el productor requiere información sobre las ventas de productos» «le permitirán que la obtenga» -/
def intermediaryDutiesMet (informationPassedDown producerAsked salesInformationPassedUp : Bool) : Bool := informationPassedDown && (!producerAsked || salesInformationPassedUp)

/-- Whether the seller must also meet the rules for makers. [RD:2023:813 art. 133] «también cumplirán los requisitos previstos en el artículo 199 de la Ley 6/2023, de 17 de marzo, y la sección 1.ª de este capítulo, cuando ofrezcan o recomienden instrumentos financieros producidos por entidades no sujetas a la Ley 6/2023» nor to the law of another Member State that carries out the directive. -/
def sellerBoundAsMaker (k : ProviderKind) (makerUnderDirective : Bool) : Option Bool := if k.decreeBinds 133 then some !makerUnderDirective else none

/-- Product made by others: the seller, a national advice firm too, must get and understand the information. [RD:2023:813 art. 87] «Cuando la empresa de servicios de inversión recomiende, ofrezca o comercialice instrumentos financieros no diseñados por ella misma, contará con los mecanismos adecuados para obtener la información adecuada
    sobre estos» «Tales requisitos serán también de aplicación a empresas de asesoramiento financiero nacional» [RD:2023:813 art. 133] «dispondrán de mecanismos efectivos para asegurarse de obtener información suficiente sobre esos instrumentos financieros de tales productores» The exemptions for plain bonds and counterparties do not name this duty. A bank or fund manager has the same duty by [L:2023:6 art. 176] «mecanismos adecuados para obtener la información adecuada sobre los instrumentos financieros». -/
def maySellForeignProduct (informationObtained characteristicsUnderstood : Bool) : Bool := informationObtained && characteristicsUnderstood

/-- [RD:2023:813 art. 134] «Los distribuidores facilitarán a los productores información sobre las ventas» [RD:2023:813 art. 134] «Cuando una empresa de servicios de inversión actúe como productor y distribuidor, solo se exigirá una única evaluación del mercado destinatario.» -/
def assessmentsNeeded (makerIsDistributor : Bool) : Nat := if makerIsDistributor then 1 else 2

/-- A governed product is offered only when that is in the interest of the clients; `none` while nobody has judged it. [L:2023:6 art. 199] «garantizar que los instrumentos se ofrezcan o comercialicen únicamente cuando ello redunde en interés de la clientela» -/
def mayOffer (i : Instrument) (inClientsInterest : Finding) : Option Bool := if i.governed then inClientsInterest.decide true false else some true

/-! ## Reviews -/

inductive Occasion where
  /-- New issue or relaunch. -/
  | relaunch
  /-- Knowledge of an event that can change the risk for the investors. -/
  | materialEvent
  /-- The interval that the firm fixed itself is over. -/
  | intervalOver
  /-- Nothing of these. -/
  | none
  deriving DecidableEq, Repr

/-- When the maker reviews a product. [RD:2023:813 art. 132] «revisarán los instrumentos financieros antes de cualquier relanzamiento o emisión adicional, si tienen conocimiento de cualquier evento que pueda afectar sustancialmente al riesgo potencial para los inversores, y cada cierto tiempo» No interval is fixed: «determinarán con
    qué periodicidad revisarán sus instrumentos financieros con arreglo a factores relevantes» -/
def reviewDue : Occasion → Bool
  | .none => false
  | _ => true

/-- What the maker may do after a crucial event; the list is open to choice but doing nothing is not on it. [RD:2023:813 art. 132] «Cuando ocurran tales eventos, las empresas de servicios de inversión adoptarán las medidas adecuadas, que podrán consistir en: a) La provisión de toda la información pertinente sobre el evento» -/
def eventHandled (measuresTaken : Nat) : Bool := decide (0 < measuresTaken)

/-- The distributor reviews too. [RD:2023:813 art. 137] «Las empresas reconsiderarán el mercado destinatario o actualizarán los mecanismos de vigilancia y control de los productos si pasan a tener conocimiento de que han identificado erróneamente dicho mercado» -/
def mustReconsider (wronglyIdentified productNoLongerFits : Bool) : Bool := wronglyIdentified || productNoLongerFits

/-- People and control behind the products, for makers [RD:2023:813 art. 126] «el órgano de administración mantenga un control efectivo sobre el proceso de vigilancia y control de los productos de la empresa» and for distributors [RD:2023:813 art. 138] «los informes de cumplimiento destinados al órgano de administración incluyan sistemáticamente
    información sobre los productos que ofrecen o recomiendan y los servicios prestados» -/
structure Governance where
  staffUnderstandsProducts : Bool
  boardControls : Bool
  complianceReportsOnProducts : Bool
  complianceMonitorsProcess : Bool
  deriving DecidableEq, Repr

def Governance.lawful (g : Governance) : Bool := g.staffUnderstandsProducts && g.boardControls && g.complianceReportsOnProducts && g.complianceMonitorsProcess

/-! ## Theorems -/

/-- The ban for retail clients cannot be lifted by a warning, by a target market or by advice. -/
theorem no_warning_lifts_ban (i : Instrument) (s : Sale) (hc : s.client = .retail) (hs : s.service ≠ .portfolioManagement) (h1 : i.complex = true) (h2 : i.termsExcludeRetail = true) :
    s.lawful .securitiesCompany i = some false := by
  simp [Sale.lawful, retailSaleBarred, hc, hs, h1, h2, ProviderKind.decreeBinds]

/-- That the instrument is traded on a venue changes nothing. -/
theorem venue_irrelevant (k : ProviderKind) (i : Instrument) (b : Bool) (c : ClientClass) (s : Service) : retailSaleBarred k { i with tradedOnVenue := b } c s = retailSaleBarred k i c s := rfl

/-- The exemption of plain bonds is, by its letter, one from the duties of approval and target market (articles 199 and 87.1-3), not from the ban of article 128.2, so a bond that is plain but complex and reserved to professionals stays barred. -/
theorem exemption_does_not_lift_ban (i : Instrument) (h1 : i.complex = true) (h2 : i.termsExcludeRetail = true) :
    retailSaleBarred .securitiesCompany { i with plainBond := true } .retail .execution = some true := by simp [retailSaleBarred, h1, h2, ProviderKind.decreeBinds]

/-- A product that lets the firm unload its own position cannot be approved, whatever else was done. -/
theorem unloading_barred (i : Instrument) (a : Approval) (hg : i.governed = true) (h : a.shiftsOwnRiskToClients = true) : mayLaunch .securitiesCompany i a = some false := by
  simp [mayLaunch, hg, Approval.lawful, h, ProviderKind.decreeBinds]

/-- Without a target market no distributor may sell a governed product to a retail or professional client, also when the maker gave none. -/
theorem no_market_no_sale (i : Instrument) (s : Sale) (hg : i.governed = true) (hc : s.client ≠ .eligibleCounterparty) (h : s.targetMarketSet = false) : s.lawful .securitiesCompany i = some false := by
  unfold Sale.lawful
  split <;> simp_all [retailSaleBarred, ProviderKind.decreeBinds]

/-- Narrowing the market never needs a reason. -/
theorem narrowing_free (d : Deviation) (h : d.narrowerMarket = true) : d.lawful = true := by simp [Deviation.lawful, h]

/-! ## Worked cases -/

/-- A subordinated complex note whose terms say "professional and eligible counterparties only", sold on a client's own order to a retail client: barred. In his discretionary portfolio the ban does not reach. -/
example : retailSaleBarred .securitiesAgency ⟨true, false, false, true, true⟩ .retail .execution = some true ∧ retailSaleBarred .securitiesAgency ⟨true, false, false, true, true⟩ .retail .portfolioManagement = some false := by decide

/-- Execution for a client of whom only knowledge and experience are known, without the warning. -/
example : (Sale.mk .retail .execution true false false).lawful .securitiesAgency ⟨true, false, false, false, true⟩ = some false ∧ (Sale.mk .retail .execution true false true).lawful .securitiesAgency ⟨true, false, false, false, true⟩ = some true := by decide

/-- A target market without the capacity to bear losses is not complete. -/
example : (TargetMarket.mk true true false true true true).complete false = false := by decide

end SpanishLaw.Business.ProductGovernance
