import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.ClientClassification

/-!
# Conflicts of interest and internal control of investment firms

Preventing, managing and disclosing conflicts, compliance, risk and audit units and who may join them, outsourcing, internal reports of infringements.
Complaints are in `ComplaintsHandling`, products in `ProductGovernance`.

COVERS L:2023:6 175, 176, 181, 198
COVERS RD:2023:813 83-85, 89, 103, 115
COVERS BOE-A-2014-3559 norma-primera, norma-segunda, norma-tercera, norma-cuarta, norma-quinta, norma-sexta, norma-septima, norma-octava, norma-novena, norma-decima
LEFT OUT L:2023:6 175: which firms are small and not interconnected, by Regulation (EU) 2019/2033
LEFT OUT RD:2023:813 83, 103: articles of the EU regulation, matters that the board and the committee look at
Scope: articles 84, 85, 89, 103 and 115 of the decree are not in its lists for banks (22.3) and fund managers (23), who keep articles 176.3 and 198 of the law; the circular binds investment firms, and banks for rules two, three, five and ten only.
LEFT OUT L:2023:6 176: product approval (see ProductGovernance), client assets (see ClientAssets), recovery plan, equality plans, transfer in insolvency
LEFT OUT RD:2023:813 84: only refers to the EU regulation
LEFT OUT RD:2023:813 85: accounting and information technology safeguards
LEFT OUT BOE-A-2014-3559 norma-primera: scope for foreign firms and branches
LEFT OUT BOE-A-2014-3559 norma-tercera: general duties of the senior management
LEFT OUT BOE-A-2014-3559 norma-sexta: the list of matters that the risk unit watches
LEFT OUT BOE-A-2014-3559 norma-octava, norma-decima: conditions of delegation that stand only in EU law, manuals
The circular was rewritten with effect from 25 December 2026. The kinds of conflict, the barriers to information and the register are detailed only in the EU regulation 2017/565, arts. 33-35.
-/

namespace SpanishLaw.Business.ConflictsAndControl

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ProviderKind)

/-- Whether a rule (1 to 10) of the circular binds the provider. [BOE-A-2014-3559 art. norma-primera] «Las empresas de servicios de inversión españolas» «así como en lo previsto en la norma segunda, en la norma tercera, en la norma quinta excepto los apartados 1.3, 2.3 en lo relativo a los fondos de efectivo, 2.7 y 3.1, en la norma décima y en la disposición final quinta» for banks.
    `none`: national advice firms and fund managers are not named. -/
def circularBinds (k : ProviderKind) (rule : Nat) : Option Bool :=
  match k with
  | .creditInstitution => some ([2, 3, 5, 10].contains rule)
  | .nationalAdviceFirm | .fundManager => none
  | _ => some (decide (1 ≤ rule) && decide (rule ≤ 10))

/-! ## Conflicts -/

/-- Between whom a conflict counts. [RD:2023:813 art. 115] «entre su clientela y la propia empresa o su grupo, incluidos su personal de alta dirección, personal empleado, agentes o personas vinculadas con ella, directa o indirectamente, por una relación de control; o entre los diferentes intereses de dos o más de sus clientes, frente a cada uno
    de los cuales la empresa mantenga obligaciones» -/
inductive Opposite where
  | firmOrGroup
  | managersOrEmployees
  | agents
  | controllingPersons
  | anotherClient (dutiesTowardsBoth : Bool)
  /-- Two outsiders. -/
  | strangers
  deriving DecidableEq, Repr

def Opposite.relevant : Opposite → Bool
  | .anotherClient b => b
  | .strangers => false
  | _ => true

/-- The state of one conflict with a client. -/
structure Conflict where
  opposite : Opposite
  identified : Bool
  /-- Organisational measures exist to keep it from harming the client. -/
  measuresTaken : Bool
  /-- The measures give reasonable certainty that the risk of harm is prevented. -/
  measuresSuffice : Finding
  /-- Nature and origin of the conflict and the measures that mitigate the risk told to the client. -/
  naturesOriginAndMeasuresTold : Bool
  beforeActing : Bool
  durableMedium : Bool
  /-- Enough detail for this client to decide with knowledge. -/
  enoughDetail : Bool
  /-- On the register; its lack breaks the circular but no text makes the service to the client depend on it, see `registerKept`. [BOE-A-2014-3559 art. norma-quinta] «la existencia de un registro regularmente actualizado de aquellas operaciones y actividades en las que haya surgido o pueda surgir un conflicto de interés» -/
  registered : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 115] «no sean suficientes para garantizar, con razonable certeza, que se prevendrán los riesgos de perjuicio para los intereses del cliente, la empresa de servicios de inversión deberá revelar la naturaleza y origen del conflicto al cliente antes de actuar por cuenta del mismo, así como las medidas adoptadas para mitigar el
    riesgo» «Esta información se proporcionará en un soporte duradero y con suficiente detalle» -/
def Conflict.disclosed (c : Conflict) : Bool := c.naturesOriginAndMeasuresTold && c.beforeActing && c.durableMedium && c.enoughDetail

/-- Disclosure is the last means: it never replaces the measures. [L:2023:6 art. 198] «deberán organizarse y adoptar medidas para prevenir, detectar y gestionar posibles conflictos de interés» `none`: nobody has judged whether the measures suffice. The duty to disclose what the
    measures cannot prevent stands in article 115, which is not in the lists for banks and fund managers: for them measures that do not suffice give `none`; between two clients article 198 of the law says nothing of its own. -/
def Conflict.mayAct (c : Conflict) (k : ProviderKind) : Option Bool :=
  if !c.opposite.relevant then some true
  else if !k.decreeBinds 115 && (match c.opposite with | .anotherClient _ => true | _ => false) then none
  else if !(c.identified && c.measuresTaken) then some false
  else if c.measuresSuffice.isEstablished then some true
  else if !k.decreeBinds 115 then none
  else if c.disclosed then some true
  else c.measuresSuffice.decide true false

/-- The register of conflicts, for whom the circular demands it. -/
def Conflict.registerKept (c : Conflict) (k : ProviderKind) : Option Bool :=
  if circularBinds k 5 == some true then some (!c.opposite.relevant || c.registered) else none

/-! ## Units of control -/

/-- The firm, as far as the units of control depend on it. -/
structure Firm where
  kind : ProviderKind
  /-- The programme of activities holds only advice and reception and transmission of orders. -/
  onlyAdviceAndTransmission : Bool
  /-- Mandates give it power over instruments or funds of clients. -/
  powerOverClientAssets : Bool
  /-- Nature, scale and complexity make it proportionate to do without an audit unit. -/
  proportionateWithoutAudit : Finding
  /-- Nature, scale and complexity demand that compliance and risk be apart. -/
  proportionalityDemandsTwoUnits : Finding
  deriving DecidableEq, Repr

/-- [BOE-A-2014-3559 art. norma-cuarta] «No obstante lo dispuesto en el apartado 2 de la norma segunda de esta Circular, no será obligatorio que las empresas de servicios de inversión cuenten con una unidad que desempeñe la función de auditoría interna, cuando los únicos servicios de inversión incluidos en su declaración de actividades sean el asesoramiento en materia de inversión y la recepción y transmisión de órdenes de
    clientes en relación con uno o más instrumentos financieros, siempre que el mandato conferido por los clientes no les otorgue poder de disposición sobre los instrumentos financieros o fondos de aquellos y siempre que se demuestre proporcionado» The relief of rule four is not given to banks, whom rule two binds. `none` for those whom the circular does not name. -/
def Firm.auditUnitRequired (f : Firm) : Option Bool :=
  if circularBinds f.kind 2 != some true then none
  else some !(circularBinds f.kind 4 == some true && f.onlyAdviceAndTransmission && !f.powerOverClientAssets && f.proportionateWithoutAudit.isEstablished)

/-- How the units are set up. -/
structure Units where
  complianceUnit : Bool
  riskUnit : Bool
  auditUnit : Bool
  /-- Compliance and risk are one unit. -/
  complianceAndRiskJoined : Bool
  /-- The audit is in the same unit as one of the controls that it audits. -/
  auditJoinedToControls : Bool
  deriving DecidableEq, Repr

/-- [BOE-A-2014-3559 art. norma-segunda] «una unidad que desarrolle la función de cumplimiento normativo, una unidad que realice la función de gestión de riesgos y una unidad que desempeñe la función de auditoría interna» [BOE-A-2014-3559 art. norma-cuarta] «podrán crear y mantener una única unidad, que funcione de manera independiente, que desempeñe
    las funciones de cumplimiento normativo y gestión de riesgos» «No obstante, cuando se demuestre proporcionado» two units are needed. So the joint unit is the rule and the separation must be shown to be proportionate; a bank with a joint unit gives `none`, because
    rule four does not speak to it. -/
def Units.lawful (u : Units) (f : Firm) : Option Bool :=
  match f.auditUnitRequired with
  | none => none
  | some audit =>
    if !(u.complianceUnit && u.riskUnit && (!audit || (u.auditUnit && !u.auditJoinedToControls))) then some false
    else if !u.complianceAndRiskJoined then some true
    else if circularBinds f.kind 4 != some true then none
    else f.proportionalityDemandsTwoUnits.decide false true

/-- People of the compliance unit. [BOE-A-2014-3559 art. norma-quinta] «no podrán participar en la prestación de los servicios y actividades que controlan» «en caso de que perciban una remuneración variable, esta deberá basarse, principalmente, en la consecución de objetivos relacionados con sus funciones, con independencia de los resultados
    del área de negocio que controlen» -/
structure ComplianceOfficer where
  takesPartInControlledServices : Bool
  variablePay : Bool
  variablePayFollowsBusinessResults : Bool
  hasAccessToProcesses : Bool
  /-- [BOE-A-2014-3559 art. norma-quinta] «con suficiente formación y autoridad para promover su independencia» -/
  trainedAndWithAuthority : Bool
  deriving DecidableEq, Repr

/-- [BOE-A-2014-3559 art. norma-quinta] «No obstante, cuando se trate de entidades que de acuerdo al apartado 3 de la norma cuarta, cumplan con las condiciones para disponer de una unidad que desempeñe las funciones de cumplimiento normativo, gestión de riesgos y auditoría interna, no estarán obligadas a cumplir los requisitos señalados en el
    apartado 1.2 anterior.» `singleUnit`: all three functions lawfully in one unit. -/
def ComplianceOfficer.independent (o : ComplianceOfficer) (singleUnit : Bool) : Bool :=
  o.hasAccessToProcesses && o.trainedAndWithAuthority && (singleUnit || (!o.takesPartInControlledServices && !(o.variablePay && o.variablePayFollowsBusinessResults)))

/-- Head of risk. [RD:2023:813 art. 89] «será una persona de alta dirección independiente, que no desempeñará funciones operativas y que asumirá específicamente la responsabilidad de la función de gestión de riesgos y no podrá ser revocado de su cargo sin la aprobación previa del órgano de administración» «Cuando la naturaleza, escala y complejidad
    de las actividades de la empresa no justifique que se nombre específicamente a una persona, podrá desempeñar dicha función otra persona de alta dirección de la empresa, siempre que no exista conflicto de intereses.» -/
structure RiskHead where
  senior : Bool
  /-- Has executive or management duties in a line of business. -/
  operational : Bool
  /-- A person of its own is not justified by nature, scale and complexity. -/
  ownPersonNotJustified : Finding
  conflicted : Bool
  directAccessToBoard : Bool
  deriving DecidableEq, Repr

/-- `none` where article 89 of the decree does not bind. -/
def RiskHead.lawful (r : RiskHead) (k : ProviderKind) : Option Bool :=
  if !k.decreeBinds 89 then none
  else some (r.senior && r.directAccessToBoard && (!r.operational || (r.ownPersonNotJustified.isEstablished && !r.conflicted)))

/-- Dismissal of the head of risk; what a dismissal without the approval is worth, the text does not say. -/
def riskHeadDismissalLawful (k : ProviderKind) (approvedByBoardBefore : Bool) : Option Bool := if k.decreeBinds 89 then some approvedByBoardBefore else none

/-- Whether a committee on risks is compulsory. [L:2023:6 art. 175] «Las empresas de servicios de inversión que no cumplan las condiciones para considerarse empresas de servicios de inversión pequeñas y no interconectadas» «deberán constituir un comité de riesgos» [RD:2023:813 art. 103] «no serán de aplicación a las empresas de servicios de inversión
    cuando activos dentro y fuera del balance tengan un valor medio igual o inferior a 100 millones de euros durante el período de cuatro años inmediatamente anterior al ejercicio dado» Only for investment firms; `none` for the others. -/
def riskCommitteeRequired (k : ProviderKind) (smallNotInterconnected : Bool) (averageAssetsFourYears : NatCents) : Option Bool :=
  if k.isInvestmentFirm then some (!smallNotInterconnected && decide (euros 100000000 < averageAssetsFourYears)) else none

/-- Members of that committee. [RD:2023:813 art. 103] «estará compuesto por miembros del órgano de dirección que no desempeñen función ejecutiva alguna» «poseerán los oportunos conocimientos, competencias y experiencia» -/
def riskCommitteeMemberFit (onManagementBody executive knowledgeable : Bool) : Bool := onManagementBody && !executive && knowledgeable

/-- The board stays responsible for the risks, with or without committee and unit. [L:2023:6 art. 175] «El órgano de administración es el responsable de los riesgos que asuma una empresa de servicios de inversión.» -/
def boardAnswersForRisks (_committee _unit : Bool) : Bool := true

/-- Fewest reports a year of each unit: compliance and risk to the senior management, audit to the board. [BOE-A-2014-3559 art. norma-quinta] «elaborar y elevar a la alta dirección, al menos anualmente, un informe que firmará el responsable de dicha unidad» «No obstante, deberá informar, con carácter inmediato» of matters of special relevance.
    [BOE-A-2014-3559 art. norma-sexta] «No obstante, deberá informar, con carácter inmediato, a la alta dirección, de cualquier incidencia o incumplimiento que revista una especial relevancia.» [BOE-A-2014-3559 art. norma-septima] «deberá elaborar y firmar, al menos anualmente, un informe que será remitido al órgano de administración o al comité de auditoría» -/
def reportsEnough (inTheYear : Nat) (graveIncident reportedAtOnce : Bool) : Bool := decide (1 ≤ inTheYear) && (!graveIncident || reportedAtOnce)

/-! ## Outsourcing -/

/-- An outsourced function. -/
structure Outsourcing where
  /-- Of importance for the continuous and satisfactory service. -/
  crucial : Bool
  operationalRiskControlled : Bool
  /-- [RD:2023:813 art. 85] «no podrá afectar sensiblemente a la calidad del control interno ni a la capacidad del supervisor de controlar que la empresa de servicios de inversión cumple todas sus obligaciones» -/
  impairsInternalControl : Bool
  impairsSupervisor : Bool
  /-- [BOE-A-2014-3559 art. norma-octava] «las entidades deberán supervisar eficazmente las funciones delegadas y gestionar los riesgos asociados a la delegación» -/
  supervised : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 176] «cuando confíen a un tercero el ejercicio de funciones operativas cruciales para la prestación de un servicio continuado y satisfactorio a sus clientes y la realización de actividades de inversión de modo continuo y satisfactorio, adoptarán medidas razonables para evitar que exista un riesgo operativo adicional indebido» That holds for every provider; the limits of article 85 only for those whom the decree binds. The effective supervision
    of rule eight is asked for functions of control and of those bound by it. -/
def Outsourcing.lawful (o : Outsourcing) (k : ProviderKind) (functionOfControl : Bool) : Bool :=
  (!o.crucial || (o.operationalRiskControlled && (!k.decreeBinds 85 || (!o.impairsInternalControl && !o.impairsSupervisor)))) &&
    (!functionOfControl || circularBinds k 8 != some true || o.supervised)

/-- To whom the internal audit is delegated. -/
inductive AuditDelegate where
  /-- The firm that audits the annual accounts. -/
  | statutoryAuditor
  /-- The firm that already does compliance or risk for the entity. -/
  | complianceOrRiskDelegate
  | otherWithConflict
  /-- The audit unit of the group; `alsoComplianceOrRisk`: it takes over those functions too; `apart`: the department is separate from compliance and risk, stands above them enough and has a pay system without conflict. -/
  | groupAuditUnit (alsoComplianceOrRisk apart : Bool)
  | independentFirm
  deriving DecidableEq, Repr

/-- [BOE-A-2014-3559 art. norma-novena] «Sin perjuicio de lo establecido en el apartado 3 de la norma cuarta de esta Circular, las entidades no podrán delegar la función de auditoría interna a la que hace referencia la norma séptima, en la entidad que audita sus cuentas anuales ni en aquellas entidades en las que se haya delegado la función de cumplimiento normativo
    o gestión de riesgos, ni en ninguna otra cuyos intereses puedan entrar en conflicto» «siempre que se cumplan determinadas condiciones orientadas a evitar conflictos de interés» [BOE-A-2014-3559 art. norma-cuarta] «o delegarse en la entidad en la que también se haya delegado la función de cumplimiento normativo y gestión de riesgos» for a firm that needs no audit unit. `none` for a bank and
    for those whom the circular does not name. READING: the conditions of the group are asked when the group's audit unit takes over compliance and risk as well. -/
def auditDelegationLawful (f : Firm) (d : AuditDelegate) : Option Bool :=
  if circularBinds f.kind 9 != some true then none
  else some <| match d with
    | .statutoryAuditor => false
    | .complianceOrRiskDelegate => f.auditUnitRequired == some false
    | .otherWithConflict => false
    | .groupAuditUnit alsoComplianceOrRisk apart => !alsoComplianceOrRisk || apart
    | .independentFirm => true

/-! ## Reports from within -/

/-- [L:2023:6 art. 181] «deberán disponer de procedimientos adecuados para que sus empleados puedan notificar infracciones potenciales o efectivas a nivel interno a través de un canal específico, independiente y autónomo» «la confidencialidad tanto de la persona que informa de las infracciones como de las personas físicas presuntamente responsables»
    «sean protegidos frente a represalias, discriminaciones y cualquier otro tipo de trato injusto» -/
structure InternalChannel where
  specificAndIndependent : Bool
  confidentialForReporter : Bool
  confidentialForAccused : Bool
  noReprisals : Bool
  deriving DecidableEq, Repr

/-- Who must have such a channel. [L:2023:6 art. 181] «Las empresas de servicios de inversión, así como las empresas de asesoramiento financiero nacionales, los organismos rectores del mercado» «entidades de crédito en relación con servicios y actividades de inversión o con servicios auxiliares y sucursales de empresas de terceros países» A fund manager is not named: `none`. -/
def channelRequired (k : ProviderKind) : Option Bool := if k == .fundManager then none else some true

def InternalChannel.lawful (c : InternalChannel) : Bool := c.specificAndIndependent && c.confidentialForReporter && c.confidentialForAccused && c.noReprisals

/-! ## Theorems -/

/-- Disclosure without measures does not save the firm. -/
theorem disclosure_no_substitute (c : Conflict) (hr : c.opposite.relevant = true) (h : c.measuresTaken = false) : c.mayAct .securitiesCompany = some false := by
  simp [Conflict.mayAct, hr, h, ProviderKind.decreeBinds]

/-- Measures that do not suffice and a disclosure after the operation: unlawful. -/
theorem late_disclosure (c : Conflict) (hr : c.opposite.relevant = true) (hs : c.measuresSuffice = .denied) (h : c.beforeActing = false) : c.mayAct .securitiesCompany = some false := by
  simp [Conflict.mayAct, hr, hs, Conflict.disclosed, h, ProviderKind.decreeBinds, Finding.decide, Finding.isEstablished]

/-- A firm that manages portfolios, executes orders or keeps assets always needs its own audit unit, however small. -/
theorem audit_for_portfolio_managers (f : Firm) (hk : f.kind = .portfolioManager) (h : f.onlyAdviceAndTransmission = false) : f.auditUnitRequired = some true := by
  simp [Firm.auditUnitRequired, h, hk, circularBinds]

/-- FINDING: the circular as rewritten in 2026 keeps only two points in rule four, but rules five (1.3), seven (3) and nine (1) still speak of its point 3. The relief that rule five gives to small firms has thus no written condition any more; the old point 3 seems to be the present point 2. If the reference is read as empty, nobody is relieved: the officer of
    a lawful single unit would have to be independent of the services, which such a unit cannot offer. -/
theorem relief_matters : ∃ o : ComplianceOfficer, o.independent true = true ∧ o.independent false = false := ⟨⟨true, false, false, true, true⟩, by decide⟩

/-- The auditor of the accounts may not be the internal auditor of any firm. -/
theorem auditor_never (f : Firm) : auditDelegationLawful f .statutoryAuditor ≠ some true := by unfold auditDelegationLawful; split <;> simp

/-- Compliance and audit by the same delegate: only where no audit unit is required. -/
theorem same_delegate_iff (f : Firm) (hk : circularBinds f.kind 9 = some true) : auditDelegationLawful f .complianceOrRiskDelegate = some true ↔ f.auditUnitRequired = some false := by
  simp [auditDelegationLawful, hk]

/-- An investment firm of just 100 million euros needs no committee on risks; one cent more and it does. -/
theorem committee_threshold : riskCommitteeRequired .securitiesCompany false (euros 100000000) = some false ∧ riskCommitteeRequired .securitiesCompany false (euros 100000000 + 1) = some true := by decide

/-! ## Worked cases -/

/-- A placing bank recommends its own issue; the measures are not enough and the client reads of it in the yearly report. -/
example : (Conflict.mk .firmOrGroup true true .denied true false true true true).mayAct .securitiesCompany = some false := by decide

/-- Compliance officer paid by the sales of the desk that he controls. -/
example : (ComplianceOfficer.mk false true true true true).independent false = false := by decide

/-- Portfolio manager with a joint compliance and risk unit and a separate audit unit. -/
example : (Units.mk true true true true false).lawful ⟨.portfolioManager, false, true, .denied, .denied⟩ = some true ∧ (Units.mk true true true true false).lawful ⟨.portfolioManager, false, true, .denied, .established⟩ = some false := by decide

/-- The head of risk also leads the trading desk of a large firm. -/
example : (RiskHead.mk true true .denied true true).lawful .securitiesCompany = some false := by decide

end SpanishLaw.Business.ConflictsAndControl
