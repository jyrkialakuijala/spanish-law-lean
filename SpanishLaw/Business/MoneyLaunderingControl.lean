import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Business.MoneyLaundering

/-!
# Prevention of money laundering: papers, agents and internal procedures

How identity and beneficial ownership are proved, the use of third parties and agents, politicians behind a life insurance, the contents of the manual, alerts, the special examination, and the external examination with its dates.
Who has these duties and who is freed from them by size is in `Business/MoneyLaundering`.

COVERS L:2010:10 8, 14, 26, 26-bis
COVERS RD:2014:304 6, 9, 11, 13, 23, 25, 31-33, 37-40
LEFT OUT L:2010:10 14, 26: who is a politician (`Business/MoneyLaundering`), branches in other countries, orders to correct the manual
LEFT OUT L:2010:10 8, 26-bis: outsourcing and agents that count as part of the subject, measures taken by its own subsidiaries, exemptions by regulation from the internal channel
LEFT OUT RD:2014:304 23, 25, 32, 37: periodic revision of alerts and risk analysis, the register of examinations, the list of agents
LEFT OUT RD:2014:304 6, 9, 13, 31, 38, 39: entities without personality, trusts, subsidiaries abroad, central bodies of notaries, contents of the training
-/

namespace SpanishLaw.Business.MoneyLaunderingControl

open SpanishLaw.Core
open SpanishLaw.Business.MoneyLaundering (Firm Post Tie)

/-! ## Papers -/

inductive Paper where
  /-- *DNI* on paper. -/
  | spanishIdentityCard
  /-- *DNI* on the telephone (`MiDNI`). -/
  | digitalSpanishIdentityCard
  | foreignerIdentityCard | passport
  /-- *Tarjeta de Residencia*, which the new wording no longer names. -/
  | residenceCard
  /-- Official identity card of a state of the Union or the European Economic Area. -/
  | europeanIdentityCard
  /-- Other paper of a government with a photograph and guarantees of authenticity; the subject may accept it in exceptional cases. -/
  | otherWithPhotograph
  | withoutPhotograph
  deriving DecidableEq, Repr

/-- First day on which the new wording on identity papers applies: eighteen months after the publication of RD 813/2026 (its third transitional provision); until then the wording before it. -/
def digitalCardFrom : Date := ⟨2028, 4, 8⟩

/-- Whether a natural person can be identified with the paper on `today`; `none`: in exceptional cases, as the subject decides.
[RD:2014:304 art. 6] «el Documento Nacional de Identidad, en su versión física o digital» «la Tarjeta de Identidad de Extranjero, el Pasaporte o, en el caso de ciudadanos de la Unión Europea o del Espacio Económico Europeo, el documento, carta o tarjeta oficial de identidad personal expedido por las autoridades de origen.» «Excepcionalmente, los sujetos obligados podrán aceptar otros documentos de identidad personal expedidos por una autoridad gubernamental siempre que gocen de las adecuadas garantías de autenticidad e incorporen fotografía del titular.» «Los documentos de identificación deberán encontrarse en vigor en el momento de establecer relaciones de negocio o ejecutar operaciones ocasionales.»
Before that day the wording speaks of the *DNI* without its versions, and so leaves open whether the digital one will do. A paper that is not named for the person (a passport for a Spaniard) counts as one of the exceptional cases. -/
def Paper.accepted (p : Paper) (spanish : Bool) (expires : Option Date) (today : Date) : Option Bool :=
  let inForce := match expires with | none => true | some e => decide (today ≤ e)
  if !inForce then some false
  else match p with
    | .spanishIdentityCard => some spanish
    | .digitalSpanishIdentityCard => if !spanish then some false else if today < digitalCardFrom then none else some true
    | .foreignerIdentityCard | .passport | .europeanIdentityCard => if spanish then none else some true
    | .otherWithPhotograph => none
    | .residenceCard => if !spanish && today < digitalCardFrom then some true else none
    | .withoutPhotograph => some false

/-- An expired passport identifies nobody. -/
theorem expired_paper (p : Paper) (s : Bool) (e t : Date) (h : e < t) : p.accepted s (some e) t = some false := by
  have n : ¬ t ≤ e := fun k => Int.lt_irrefl _ (Int.lt_of_lt_of_le h k)
  simp [Paper.accepted, n]

/-! ## Proof of who the beneficial owner is -/

inductive OwnerProof where
  /-- A signed declaration of the client or of the representative of the company suffices. -/
  | declaration
  /-- Papers, or information from reliable independent sources. -/
  | documents
  deriving DecidableEq, Repr

/-- `doubtfulDeclaration`: signs that the declared owner is not the true one. `examined`: circumstances that call for the special examination or for a report. The central register must be consulted in each case.
[RD:2014:304 art. 9] «podrá realizarse, con carácter general, mediante una declaración responsable del cliente o de la persona que tenga atribuida la representación de la persona jurídica» «será preceptiva la obtención por el sujeto obligado de documentación adicional o de información de fuentes fiables independientes cuando el cliente, el titular real, la relación de negocios o la operación presenten riesgos superiores al promedio.» «Cuando existan indicios de que la identidad del titular real declarada por el cliente no es exacta o veraz.» «Cuando concurran circunstancias que determinen el examen especial» «los sujetos obligados deberán acceder a la información que consta al respecto en el Registro Central de Titularidades Reales» -/
def ownerProof (aboveAverageRisk doubtfulDeclaration examined : Bool) : OwnerProof :=
  if aboveAverageRisk || doubtfulDeclaration || examined then .documents else .declaration

/-- Whether the procedure on ownership was kept. -/
def ownerProved (needed : OwnerProof) (registerConsulted declared documented : Bool) : Bool :=
  registerConsulted && (documented || (declared && needed == .declaration))

/-- A declaration is not enough for a client of higher risk, nor is anything without a look at the register. -/
theorem declaration_not_always_enough (d x : Bool) :
    ownerProved (ownerProof true d x) true true false = false ∧ ownerProved .declaration false true true = false := by
  simp [ownerProved, ownerProof]

inductive Reaction where
  | goOn
  /-- Do not begin or go on, do not execute. -/
  | abstain
  /-- End the relationship and make the special examination. -/
  | endAndExamine
  deriving DecidableEq, Repr

/-- A client who will not explain the structure of ownership, and a trustee who hid that he is one.
[RD:2014:304 art. 9] «En caso de resistencia o negativa del cliente a proporcionar la información o documentación requerida, los sujetos obligados se abstendrán de establecer o mantener la relación de negocios o de ejecutar la operación.»
[RD:2014:304 art. 6] «En aquellos supuestos en que un fiduciario no declare su condición de tal y se determine esta circunstancia por el sujeto obligado, se pondrá fin a la relación de negocios, procediendo a realizar el examen especial» -/
def reaction (refusesInformation hiddenTrustee : Bool) : Reaction :=
  if hiddenTrustee then .endAndExamine else if refusesInformation then .abstain else .goOn

/-! ## Review of the clients -/

/-- Last day for the next review of the papers of a client; `chosen`: the time in months that the manual sets by risk. Above-average risk: at least every year.
[RD:2014:304 art. 11] «para los clientes de riesgo superior al promedio será, como mínimo, anual.» -/
def nextReviewBy (last : Date) (chosen : Nat) (aboveAverageRisk : Bool) : Date :=
  civilExpiry last (.months (if aboveAverageRisk then min chosen 12 else chosen))

/-- Politicians and their kin behind a life insurance: before payment, surrender, advance or pledge the next management level is told, the whole relationship is looked at, and the special examination is made.
[L:2010:10 art. 14] «con carácter previo al pago de la prestación derivada del contrato o al ejercicio de los derechos de rescate, anticipo o pignoración conferidos por la póliza» «Realizar el examen especial previsto en el artículo 17 a efectos de determinar si procede la comunicación por indicio» -/
def examineBeforePayingPolicy (beneficiary : Post) (tie : Tie) : Bool := beneficiary.isPublic && tie.reached

/-! ## Third parties and agents -/

inductive ThirdPartySeat where
  | spainOrUnionOrEquivalent
  /-- On the list of the Commission of countries with strategic deficiencies; `groupBranch`: branch or majority subsidiary of a subject of the Union that keeps the policies of the group. -/
  | highRiskCountry (groupBranch : Bool)
  | otherCountry
  deriving DecidableEq, Repr

/-- Whether the measures can be left to another. `bound`: he is himself bound by rules on money laundering and supervised.
[L:2010:10 art. 8] «con excepción del seguimiento continuo de la relación de negocios regulada en el artículo 6. Esta limitación no será aplicable en el caso de grupos.» «exigirá la previa conclusión de un acuerdo escrito entre el sujeto obligado y el tercero» «Queda prohibido el recurso a terceros domiciliados en países terceros con deficiencias estratégicas»
[RD:2014:304 art. 13] «Las respectivas obligaciones de las partes se incluirán en un acuerdo escrito» «el sujeto obligado deberá comprobar que el tercero se encuentra sometido a las obligaciones en materia de prevención de blanqueo de capitales y de financiación del terrorismo y es objeto de supervisión en estas materias» -/
def mayRelyOn (seat : ThirdPartySeat) (bound writtenAgreement continuousMonitoring sameGroup : Bool) : Bool :=
  bound && writtenAgreement && (!continuousMonitoring || sameGroup) &&
    match seat with
    | .spainOrUnionOrEquivalent => true
    | .highRiskCountry branch => branch
    | .otherCountry => false

/-- Who answers for a failure of the third party: the obliged subject in each case, and perhaps the third party too. No agreement between them changes this.
[L:2010:10 art. 8] «los sujetos obligados mantendrán la plena responsabilidad respecto de la relación de negocios u operación, aun cuando el incumplimiento sea imputable al tercero» -/
def subjectAnswersForThirdParty (_agreedOtherwise : Bool) : Bool := true

/-- What the subject must do with an agent. `newAgent` asks for closer monitoring.
[RD:2014:304 art. 37] «sin perjuicio de su responsabilidad directa, se asegurarán del efectivo cumplimiento por parte de sus agentes» «En aquellos supuestos en los que el sujeto obligado determine que un agente ha incumplido grave o sistemáticamente los procedimientos de control interno, deberá poner fin al contrato de agencia, procediendo a examinar la operativa del agente» «La operativa de los nuevos agentes será objeto de seguimiento reforzado por parte del sujeto obligado.» -/
inductive AgentDuty where
  | normalMonitoring | closerMonitoring | endContractAndExamine
  deriving DecidableEq, Repr

def agentDuty (newAgent graveBreach systematicBreach : Bool) : AgentDuty :=
  if graveBreach || systematicBreach then .endContractAndExamine else if newAgent then .closerMonitoring else .normalMonitoring

/-- Many small breaches cost an agent the contract as surely as one grave one. -/
theorem systematic_breach_ends_agency (n : Bool) : agentDuty n false true = .endContractAndExamine := rfl

/-- Whether somebody may be taken on as agent, employee or manager; a rule of the trade on fitness goes first. The two obstacles are not the only ones that the subject may weigh.
[RD:2014:304 art. 40] «Cuente con antecedentes penales no cancelados ni susceptibles de cancelación por delitos dolosos contra el patrimonio, y contra el orden socioeconómico, contra la Hacienda Pública y Seguridad Social, delitos contra la Administración Pública y falsedades.» «Haya sido sancionado mediante resolución administrativa firme con la suspensión o separación del cargo por infracción de la Ley 10/2010, de 28 de abril. Esta circunstancia se apreciará durante el tiempo que se prolongue la sanción.» -/
def barredFromPost (listedConviction : Bool) (suspendedUntil : Option Date) (today : Date) : Bool :=
  listedConviction || match suspendedUntil with
    | none => false
    | some d => decide (today ≤ d)

/-! ## Written procedures -/

/-- What the manual must contain at least, by the letters of article 33.1. -/
inductive ManualPart where
  | admissionPolicy | dueDiligence | existingClients | listOfRiskyOperations | internalFlowOfInformation | detection
  | specialExamination | controlBodies | knowledgeAndTraining | checksOnStaffAndAgents | hiringOfAgents | correspondents
  | periodicVerification | updating | keepingOfDocuments
  /-- Since 28 October 2026. -/
  | internationalSanctions
  deriving DecidableEq, Repr

def ManualPart.all : List ManualPart :=
  [.admissionPolicy, .dueDiligence, .existingClients, .listOfRiskyOperations, .internalFlowOfInformation, .detection, .specialExamination, .controlBodies,
   .knowledgeAndTraining, .checksOnStaffAndAgents, .hiringOfAgents, .correspondents, .periodicVerification, .updating, .keepingOfDocuments, .internationalSanctions]

/-- Parts that are missing in a manual.
[RD:2014:304 art. 33] «un manual de prevención del blanqueo de capitales y de la financiación del terrorismo que comprenderá, como mínimo, los siguientes aspectos» «Los requisitos y criterios de contratación de agentes, que deberán obedecer a lo dispuesto en el artículo 37.2.» «Un procedimiento estructurado de aplicación de sanciones y contramedidas financieras internacionales.» -/
def missingParts (manual : List ManualPart) : List ManualPart := ManualPart.all.filter fun p => !manual.contains p

/-- A complete manual written before the change of 2026 lacks one part. -/
theorem old_manual_incomplete : missingParts (ManualPart.all.filter (· != .internationalSanctions)) = [.internationalSanctions] := by decide

/-- Whether the procedures were set up as they must be.
[RD:2014:304 art. 32] «Los procedimientos de control interno se fundamentarán en un previo análisis de riesgo» «Asimismo, será preceptiva la realización y documentación de un análisis de riesgo específico con carácter previo al lanzamiento de un nuevo producto»
[RD:2014:304 art. 31] «serán aprobados por el órgano de administración del sujeto obligado» «los procedimientos a través de los cuales se implementen las políticas de prevención del blanqueo de capitales y la financiación del terrorismo podrán ser aprobados por el órgano de control interno»: only in the firms that need a technical unit, and not the policies themselves.
[L:2010:10 art. 26] «Los sujetos obligados aprobarán por escrito y aplicarán políticas y procedimientos adecuados» -/
structure Procedures where
  written : Bool
  riskAnalysisFirst : Bool
  /-- A new product, service, channel or technology came without an analysis of its own before. -/
  noveltyWithoutAnalysis : Bool
  policiesByAdministrators : Bool
  proceduresByAdministrators : Bool
  proceduresByControlBody : Bool
  manual : List ManualPart
  applied : Bool

def Procedures.proper (p : Procedures) (f : Firm) : Bool :=
  p.written && p.riskAnalysisFirst && !p.noveltyWithoutAnalysis && p.policiesByAdministrators &&
    (p.proceduresByAdministrators || (p.proceduresByControlBody && f.needsTechnicalUnit)) && (missingParts p.manual).isEmpty && p.applied

/-- A manual that lies in a drawer is no procedure. -/
theorem must_be_applied (p : Procedures) (f : Firm) (h : p.applied = false) : p.proper f = false := by simp [Procedures.proper, h]

/-- Automatic alerts: [RD:2014:304 art. 23] «En el caso de sujetos obligados cuyo número anual de operaciones exceda de 10.000, será preceptiva la implantación de modelos automatizados de generación y priorización de alertas.» -/
def automaticAlerts (operationsPerYear : Nat) : Bool := decide (10000 < operationsPerYear)

/-- Whether the way for staff and agents to tell of breaches is proper; it is needed besides the reports of suspicious operations.
[L:2010:10 art. 26-bis] «incluso anónimamente» «sean protegidos frente a represalias, discriminaciones y cualquier otro tipo de trato injusto.» «no sustituye la necesaria existencia de mecanismos específicos e independientes de comunicación interna de operaciones sospechosas» -/
def internalChannelProper (anonymousPossible protectedFromReprisals separateFromSuspicionReports : Bool) : Bool :=
  anonymousPossible && protectedFromReprisals && separateFromSuspicionReports

/-! ## Special examination -/

/-- Who decides on a report after the examination. [RD:2014:304 art. 25] «el representante ante el Servicio Ejecutivo de la Comisión adoptará, motivadamente y sin demora, la decisión» «podrá prever que la decisión sea sometida, previamente, a la consideración del órgano de control interno. En estos casos, el órgano de control interno adoptará la decisión por mayoría» -/
inductive Decider where
  | representative | controlBodyByMajority
  deriving DecidableEq, Repr

def decider (procedureSendsToBody : Bool) : Decider := if procedureSendsToBody then .controlBodyByMajority else .representative

/-- The person who raised the matter inside is told of the decision, and the file is kept ten years, also if nothing was reported.
[RD:2014:304 art. 25] «será puesta en conocimiento del comunicante.» «Los sujetos obligados conservarán los expedientes de examen especial durante el plazo de diez años.» Reading adopted: from the closing of the file. -/
def examinationFileUntil (closed : Date) : Date := civilExpiry closed (.years 10)

/-! ## External examination and training -/

/-- Last day for the report of the external expert. [RD:2014:304 art. 38] «Los informes deberán emitirse, en todo caso, dentro de los dos meses siguientes a la fecha de referencia.» -/
def expertReportBy (reference : Date) : Date := civilExpiry reference (.months 2)

/-- What cannot be put right at once needs a plan of the administrators with dates. [RD:2014:304 art. 38] «Dicho calendario no podrá exceder, con carácter general, de un año natural.» Reading adopted: a year from the day of the plan. -/
def remedyPlanUntil (planned : Date) : Date := civilExpiry planned (.years 1)

theorem expert_example : expertReportBy ⟨2026, 12, 31⟩ = ⟨2027, 2, 28⟩ := by decide

/-- Training: a yearly plan, or for the firms freed from it external training of the representative.
[RD:2014:304 art. 39] «Los sujetos obligados aprobarán un plan anual de formación» «deberán acreditar que el representante ante el Servicio Ejecutivo de la Comisión ha recibido formación externa adecuada para el ejercicio de sus funciones.» -/
def trainingProper (f : Firm) (yearlyPlan representativeTrained : Bool) : Bool :=
  if f.freedFromProcedures then representativeTrained else yearlyPlan

end SpanishLaw.Business.MoneyLaunderingControl
