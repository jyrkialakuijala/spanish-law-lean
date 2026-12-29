import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Sustainable mobility: plans of travel to work, follow-up, trials with the public, sanctions

Ley 9/2025. Article 26 gives way to what the region or the town lays down.

COVERS L:2025:9 24-27, 36, 70-72, 103-109, dt-1, dt-8, df-22
COVERS L:2021:7 14
COVERS RDL:2026:7 64
LEFT OUT L:2021:7 14: content of town plans, low-emission zones, vehicles, public fleets
LEFT OUT L:2025:9 24: extension by the regions, distribution of goods in towns
LEFT OUT L:2025:9 25: criteria of the ministries, regional measures
LEFT OUT L:2025:9 26: transport cards for staff, register of the plans, mobility manager by regulation
LEFT OUT L:2025:9 27: public access to the plans, financing
LEFT OUT L:2025:9 36: register of the carbon footprint, wider regional duties
LEFT OUT L:2025:9 70: information on personal data
LEFT OUT L:2025:9 72: joint liability for harm to strangers to the trial
LEFT OUT L:2025:9 105-106: data for the mobility data space, use of personal data
-/

namespace SpanishLaw.Public.SustainableMobility

open SpanishLaw.Core

/-- [L:2025:9 art. df-22] «La presente ley entrará en vigor el día siguiente al de su publicación en el «Boletín Oficial del Estado».» -/
def inForce : Date := ⟨2025, 12, 5⟩

/-! ## Who owes a plan of travel to work -/

structure Worksite where
  /-- Persons whose usual worksite is this one. -/
  persons : Nat
  /-- Persons of the fullest shift. -/
  largestShift : Nat
  /-- The competent transport administration or the town has rules of its own on these plans. -/
  localRules : Bool
  deriving DecidableEq, Repr

/-- Counted by worksite, not by firm: more than two hundred persons, or one hundred a shift. With exactly one hundred in the shift the text can be read both ways (the words "more than" may or may not govern the second figure): `none`. `none` too where local rules take the place of the article.
    [L:2025:9 art. 26] «las empresas y las entidades pertenecientes al sector público de acuerdo con lo establecido en el artículo 2 de la Ley 40/2015, de 1 de octubre, de Régimen Jurídico del Sector Público, deberán disponer de planes de movilidad sostenible al trabajo para aquellos centros de trabajo con más de 200 personas trabajadoras o 100 por turno cuyo centro de trabajo habitual sea dicho centro de actividad» «Lo recogido en este artículo será de aplicación supletoria a los dispuesto, al efecto, por la Administración competente en materia de transportes y movilidad o por la ordenación urbanística de cada municipio» «para la consideración de centro de trabajo será de aplicación la definición contenida en el artículo 1.5 del texto refundido de la Ley del Estatuto de los Trabajadores» -/
def Worksite.owesPlan (w : Worksite) : Option Bool :=
  if w.localRules then none
  else if 200 < w.persons ∨ 100 < w.largestShift then some true
  else if w.largestShift = 100 then none
  else some false

/-- Growth never takes the duty away. -/
theorem owesPlan_mono (a b : Worksite) (ha : a.owesPlan = some true) (hl : b.localRules = false)
    (hp : a.persons ≤ b.persons) (hs : a.largestShift ≤ b.largestShift) : b.owesPlan = some true := by
  unfold Worksite.owesPlan at *
  split at ha
  · simp at ha
  · split at ha
    · rename_i h
      have : 200 < b.persons ∨ 100 < b.largestShift := by omega
      simp [hl, this]
    · split at ha <;> simp at ha

/-- FINDING: the infringement names firms by their total staff, the duty goes by worksite. A firm of 750 persons in five sites of 150, none with a shift of a hundred, is named among those liable for the plans although no site owes one.
    [L:2025:9 art. 104] «En los supuestos de infracciones en materia de planes de movilidad sostenible, las empresas con más de 200 personas trabajadoras o 100 por turno.» -/
theorem firm_and_worksite_differ :
    200 < (List.replicate 5 150).sum ∧ Worksite.owesPlan ⟨150, 90, false⟩ = some false := by decide

theorem worksite_examples :
    Worksite.owesPlan ⟨200, 99, false⟩ = some false ∧ Worksite.owesPlan ⟨201, 70, false⟩ = some true ∧
    Worksite.owesPlan ⟨150, 101, false⟩ = some true ∧ Worksite.owesPlan ⟨150, 100, false⟩ = none := by decide

inductive Body where
  | firm | statePublicSector | otherPublicSector
  deriving DecidableEq, Repr

/-- Whom article 26 binds, by its first and by its second paragraph; `ordered`: the transport authority of the place has extended the duty.
    [L:2025:9 art. 26] «Dicha obligación será aplicable también a las entidades pertenecientes al sector público estatal de acuerdo con lo establecido en el artículo 2 de la Ley 40/2015, de 1 de octubre, de Régimen Jurídico del Sector Público» «Asimismo, podrá ser de aplicación a otras entidades pertenecientes al sector público si así lo establece la Administración competente en materia de transporte y movilidad en el ámbito territorial correspondiente.» -/
def Body.boundByFirstParagraph : Body → Bool := fun _ => true
def Body.boundBySecondParagraph (ordered : Bool) : Body → Bool
  | .otherPublicSector => ordered
  | _ => true

/-- FINDING: the first paragraph binds every body of the public sector, the second only the State's and the others if the authority of the place says so. For a town hall or a regional hospital the two contradict each other; for firms and the State they agree. -/
theorem public_sector_contradiction (b : Body) :
    b.boundByFirstParagraph ≠ b.boundBySecondParagraph false ↔ b = .otherPublicSector := by cases b <;> decide

/-- Last day to have the plan: twelve months from the entry into force. The first wording gave twenty-four; it was shortened with effect from 22 March 2026. For a site that passes the threshold later the act sets no term: `none`.
    [L:2025:9 art. 26] «En el plazo de doce meses desde la entrada en vigor de esta ley»
    [L:2025:9@2026-03-21 art. 26] «En el plazo de veinticuatro meses desde la entrada en vigor de esta ley» -/
def planDeadline (seenOn : Date) (thresholdPassedBefore : Bool) : Option Date :=
  if thresholdPassedBefore then
    some (civilExpiry inForce (.months (if seenOn < ⟨2026, 3, 22⟩ then 24 else 12)))
  else none

/-- A project plan drawn up in January 2026 for December 2027 is a year late since the change. -/
theorem deadline_brought_forward :
    planDeadline ⟨2026, 1, 15⟩ true = some ⟨2027, 12, 5⟩ ∧ planDeadline ⟨2026, 3, 22⟩ true = some ⟨2026, 12, 5⟩ := by decide

/-! ## How the plan is made and what it holds -/

inductive StaffSide where
  | legalRepresentatives
  /-- Committee of the most representative unions and those representative in the sector, for firms without representation. -/
  | unionCommittee
  /-- Workers chosen for the occasion, or the staff informed. -/
  | other
  deriving DecidableEq, Repr

inductive Employer where
  | firmWithRepresentatives | firmWithoutRepresentatives | cooperative
  deriving DecidableEq, Repr

/-- The plan is negotiated; the text asks for negotiation, not in so many words for agreement. In a cooperative the governing council approves it.
    [L:2025:9 art. 26] «Los planes de movilidad sostenible al trabajo serán objeto de negociación con la representación legal de las personas trabajadoras.» «En las empresas donde no exista representación legal, se creará una comisión negociadora constituida, de un lado, por la representación de la empresa y, de otro lado, por una representación de las personas trabajadoras, integrada por los sindicatos más representativos y por los sindicatos representativos del sector al que pertenezca la empresa» «En el caso de las cooperativas el Plan de Movilidad será aprobado por el Consejo Rector.» -/
def properlyMade (e : Employer) (negotiatedWith : Option StaffSide) (governingCouncilApproved : Bool) : Bool :=
  match e with
  | .firmWithRepresentatives => decide (negotiatedWith = some .legalRepresentatives)
  | .firmWithoutRepresentatives => decide (negotiatedWith = some .unionCommittee)
  | .cooperative => governingCouncilApproved

/-- Telling the staff, or a committee of workers picked by the firm, is not enough in any firm. -/
theorem informing_is_not_negotiating (e : Employer) (h : e ≠ .cooperative) (c : Bool) :
    properlyMade e (some .other) c = false ∧ properlyMade e none c = false := by
  cases e <;> simp_all [properlyMade]

structure PlanContent where
  /-- Active, collective, low-emission, shared mobility, charging, telework where possible: examples, not a list to be ticked off. -/
  mobilitySolutions : Bool
  roadSafetyAndAccidents : Bool
  visitorsAndSuppliersConsidered : Bool
  /-- Taken into account, or there is none. -/
  townPlanConsidered : Bool
  peakHourMeasures : Bool
  lowEmissionAndActiveMeasures : Bool
  deriving DecidableEq, Repr

/-- Sites of high occupation. [L:2025:9 art. 26] «aquellos que cuentan con más de 1.000 personas trabajadoras situados en municipios o áreas metropolitanas de más de 500.000 habitantes» -/
def highOccupation (persons inhabitants : Nat) : Bool := decide (1000 < persons) && decide (500000 < inhabitants)

/-- [L:2025:9 art. 26] «incluirán soluciones de movilidad sostenible que contemplen, por ejemplo, el impulso de la movilidad activa, el transporte colectivo, la movilidad de bajas emisiones, soluciones de movilidad tanto compartida como colaborativa, soluciones para facilitar el uso y recarga de vehículos cero emisiones, el teletrabajo en los casos en los que sea posible, entre otros» «se incluirán medidas relativas a la mejora de la seguridad vial y prevención de accidentes en los desplazamientos al centro de trabajo» «Se tendrán en cuenta no solamente a las personas trabajadoras del centro sino también a los visitantes, proveedores y a cualquier otra persona que requiera acceder al centro de trabajo.» «deberán tener en cuenta, cuando existan, el plan de movilidad sostenible de la entidad local» «deberán incluir medidas que permitan reducir la movilidad de las personas trabajadoras en las horas punta o durante la jornada laboral y promover el uso de medios de transporte de bajas o cero emisiones» -/
def PlanContent.sufficient (c : PlanContent) (persons inhabitants : Nat) : Bool :=
  c.mobilitySolutions && c.roadSafetyAndAccidents && c.visitorsAndSuppliersConsidered && c.townPlanConsidered
    && (!highOccupation persons inhabitants || (c.peakHourMeasures && c.lowEmissionAndActiveMeasures))

/-- Report number `n + 1` on the state of the plan: the first within two years of its approval, then every two years.
    [L:2025:9 art. 26] «en el plazo de dos años desde su aprobación, las entidades públicas y empresas deberán elaborar un informe de seguimiento sobre el nivel de implantación de las actuaciones y medidas del plan, que se repetirá cada dos años de vigencia del plan» -/
def reportDue (approved : Date) (n : Nat) : Date := civilExpiry approved (.years (2 * (n + 1)))

/-- Notice of the plan to the authority named by the region: three months from the approval; for plans that existed already, from the entry into force, and these must be brought into line with the act.
    [L:2025:9 art. 27] «dispondrán de un plazo de tres meses a contar desde la fecha de entrada en vigor o desde la de aprobación, respectivamente para comunicarlos a la autoridad competente que designe la correspondiente comunidad autónoma» «aquellos planes aprobados con anterioridad a la entrada en vigor de esta ley deberán ser actualizados siguiendo los criterios establecidos en ella» Regional law can say otherwise for the plans of towns and large centres: «Sin perjuicio de lo que establezca la normativa de las comunidades autónomas». -/
def noticeDue (approved : Date) : Date := civilExpiry (if approved < inForce then inForce else approved) (.months 3)

theorem old_plan_told_by_march : noticeDue ⟨2023, 6, 1⟩ = ⟨2026, 3, 5⟩ ∧ noticeDue ⟨2026, 11, 30⟩ = ⟨2027, 2, 28⟩ := by decide

/-- Collective bargaining must deal with the plans when the negotiating committee is formed from 5 December 2025 on. [L:2025:9 art. dt-1] «será de aplicación en la negociación de los convenios colectivos cuya comisión negociadora se constituya a partir de la fecha de entrada en vigor de la presente ley» -/
def bargainingDuty (committeeFormed : Date) : Bool := decide (inForce ≤ committeeFormed)

/-! ## Large centres of activity and towns -/

/-- A shopping centre, hospital or estate that meets the published criteria: plan within eighteen months of their publication, revision every five years, a mobility manager. Without published criteria there is no term. Regional or town rules come first.
    [L:2025:9 art. 25] «Dentro del plazo de dieciocho meses desde su publicación, los grandes centros de actividad obligados deberán aprobar el correspondiente Plan de movilidad sostenible, que deberá revisarse, al menos, cada cinco años y designar un gestor de movilidad del centro de actividad.» «Tales criterios serán de aplicación supletoria a los dispuestos, al efecto, por la administración competente en materia de transportes y movilidad» -/
def largeCentreDeadline (criteriaPublished : Option Date) (localRules : Bool) : Option Date :=
  if localRules then none else criteriaPublished.map (fun d => civilExpiry d (.months 18))

inductive TownPlan where
  | full | simplified | noneByStateLaw
  deriving DecidableEq, Repr

/-- [L:2025:9 art. 24] «sin perjuicio de lo establecido en el artículo 14 de la Ley 7/2021, de 20 de mayo, de Cambio Climático y Transición Energética, los municipios de más de 20.000 habitantes y menos de 50.000 habitantes deberán dotarse de un plan de movilidad sostenible simplificado de entidades locales, que deberá ser revisado, al menos, cada seis años salvo que la legislación autonómica establezca otra periodicidad»
    [L:2021:7 art. 14] «Los municipios de más de 50.000 habitantes y los territorios insulares» «Lo dispuesto en este apartado será aplicable a los municipios de más de 20.000 habitantes cuando se superen los valores límite de los contaminantes regulados en Real Decreto 102/2011»
    `island`: the body that answers for an island territory. `pollutionLimitsExceeded`: of the decree on the quality of the air; such a town owes the full plan from 20 001 inhabitants. -/
def townPlan (inhabitants : Nat) (island pollutionLimitsExceeded : Bool) : TownPlan :=
  if 50000 < inhabitants ∨ island ∨ (20000 < inhabitants ∧ pollutionLimitsExceeded) then .full
  else if 20000 < inhabitants ∧ inhabitants < 50000 then .simplified
  else .noneByStateLaw

/-- FINDING: a town of exactly 50 000 inhabitants whose air is within the limits falls between the two acts: one asks for more, the other for less. -/
theorem fifty_thousand_gap :
    townPlan 49999 false false = .simplified ∧ townPlan 50000 false false = .noneByStateLaw ∧ townPlan 50001 false false = .full := by decide

/-- Bad air closes the gap: every town above 20 000 inhabitants then owes the full plan. -/
theorem bad_air_full_plan (n : Nat) (i : Bool) (h : 20000 < n) : townPlan n i true = .full := by simp [townPlan, h]

/-- The simplified town plan was due within a year; a report every three years, a revision every six unless the region sets another rhythm. A town inside a larger body that owes a plan owes none of its own.
    [L:2025:9 art. 24] «En el plazo de un año desde la entrada en vigor de esta ley» «Cada tres años, las entidades territoriales obligadas a elaborar el plan de movilidad sostenible deberán elaborar un informe de seguimiento» «Cuando un municipio quede integrado en el ámbito de una entidad supramunicipal obligada a tener un plan de movilidad sostenible, esta obligación sustituirá el requerimiento específico del apartado 1.» -/
def townPlanDue (inhabitants : Nat) (island pollutionLimitsExceeded insideLargerBodyWithPlan : Bool) : Option Date :=
  if townPlan inhabitants island pollutionLimitsExceeded = .simplified ∧ insideLargerBodyWithPlan = false then some (civilExpiry inForce (.years 1)) else none

theorem town_example : townPlanDue 30000 false false false = some ⟨2026, 12, 5⟩ ∧ townPlanDue 30000 false false true = none ∧ townPlanDue 15000 false false false = none ∧ townPlanDue 30000 false true false = none := by decide

/-! ## Carriers -/

/-- Emissions of each service, with origin or destination in Spain, reckoned and told to the users: a year from the approval of the method by regulation. Until then the duty has no date.
    [L:2025:9 art. 36] «En el plazo de un año desde la aprobación de la metodología a la que hace referencia el apartado 4, y según las condiciones que en ella se establezcan, las entidades públicas o privadas que presten o comercialicen un servicio de transporte o un servicio de movilidad, de personas o mercancías con origen o destino en el territorio español deberá realizar el cálculo de las emisiones de gases de efecto invernadero» -/
def emissionsDue (methodApproved : Option Date) : Option Date := methodApproved.map (fun d => civilExpiry d (.years 1))

/-- Control document of carriage of goods and route sheet of coaches on paper only before 5 October 2026.
    [L:2025:9 art. dt-8] «deberá ser necesariamente digital a los diez meses desde la entrada en vigor de esta ley» «será necesariamente digital a los diez meses desde la entrada en vigor de esta ley» -/
def paperDocumentLawful (day : Date) : Bool := decide (day < civilExpiry inForce (.months 10))

theorem paper_ends : paperDocumentLawful ⟨2026, 10, 4⟩ = true ∧ paperDocumentLawful ⟨2026, 10, 5⟩ = false := by decide

/-! ## Trials with participants in the controlled testing space -/

/-- A participant leaves whenever he wishes; the promoter can never claim for it, whatever the protocol says.
    [L:2025:9 art. 71] «En cualquier momento, un participante tendrá derecho a poner fin a su participación en una prueba conforme al régimen de desistimiento contemplado en el protocolo de pruebas o, en otro caso, mediante declaración expresa de voluntad en este sentido.» «El desistimiento de un participante no generará en ningún caso derecho de indemnización para el promotor de las pruebas.» -/
def claimForWithdrawal (_agreedInProtocol : Option NatCents) : NatCents := 0

/-- Clauses of the protocol of a trial on who bears a loss. -/
inductive ProtocolClause where
  /-- The administration makes good what the promoter loses by taking part. -/
  | administrationCompensatesPromoter
  /-- The participant who leaves pays the promoter. -/
  | leavingParticipantPays
  /-- The guarantees under which the promoter compensates participants or third persons. -/
  | guaranteesForHarm
  deriving DecidableEq, Repr

/-- The two clauses that the act rules out; it does not name the consequence for the rest of the protocol. [L:2025:9 art. 72] «En ningún caso podrá el protocolo prever que el promotor sea resarcido por la Administración de los daños o pérdidas patrimoniales resultantes de su participación en el espacio controlado de pruebas.» -/
def ProtocolClause.allowed : ProtocolClause → Bool
  | .guaranteesForHarm => true
  | _ => false

/-- Informed consent. [L:2025:9 art. 70] «deberá ser debidamente informado de las condiciones de la prueba» «deberá manifestar expresamente su consentimiento para participar libremente en dicha prueba, cumplimentando el modelo específico que acompañará a la solicitud del promotor» -/
def participationLawful (informed expressConsentOnTheForm : Bool) : Bool := informed && expressConsentOnTheForm

structure TrialHarm where
  protocolBroken : Bool
  riskNotTold : Bool
  fault : Bool
  /-- The promoter proves that the harm does not come from the trial. -/
  otherCauseProved : Bool
  /-- Loss that comes from the trial being interrupted or ended for the reasons of article 75. -/
  fromLawfulInterruption : Bool
  deriving DecidableEq, Repr

/-- Causation is presumed, the ground of liability is not. [L:2025:9 art. 72] «serán indemnizados por el promotor con arreglo al régimen de garantías que se haya establecido en el protocolo cuando se produzcan por un incumplimiento suyo del protocolo, se deriven de riesgos no informados por él o cuando medie culpa o negligencia por su parte» «se presumirá, salvo prueba en contrario, que los daños y perjuicios que sufran los participantes en el desarrollo de las pruebas se han producido como consecuencia de su participación en las mismas» «no serán resarcibles los eventuales daños y perjuicios que sufran los participantes como consecuencia de la interrupción o la finalización de las pruebas por el promotor por los motivos previstos en el artículo 75» -/
def TrialHarm.promoterLiable (h : TrialHarm) : Bool :=
  (h.protocolBroken || h.riskNotTold || h.fault) && !h.otherCauseProved && !h.fromLawfulInterruption

/-! ## Infringements -/

inductive Grade where
  | minor | serious
  deriving DecidableEq, Repr

inductive Infringement where
  /-- `harm`: to the system of mobility. Without it there is no infringement. -/
  | noWorkPlanInTime (harm : Bool)
  | noFollowUpReport (harm : Bool)
  | trialWithoutAdmission | trialWithoutInsurance
  | noInformedConsent | trialTermsBroken
  /-- What the participant had to be told: `total`: nothing was told; `harm`: to the participant. -/
  | informationWithheld (total harm : Bool)
  deriving DecidableEq, Repr

/-- [L:2025:9 art. 106] «El incumplimiento de la obligación de disponer de los planes de movilidad sostenible al trabajo en el plazo al que hace referencia el artículo 26, cuando con ello se produzca un perjuicio para el sistema de movilidad.» «El incumplimiento de la obligación de elaborar un informe de seguimiento sobre el nivel de implantación de las actuaciones y las medidas del plan en los plazos a los que se hace referencia en el artículo 26, cuando con ello se produzca un perjuicio para sistema de movilidad.» «La falta de consentimiento informado del participante en una prueba de un proyecto piloto autorizado.» «El incumplimiento de los términos y condiciones del proyecto.» «La omisión total de información que debe proporcionarse al participante.» «La omisión parcial de información que debe proporcionarse al participante, cuando se le ocasione un perjuicio.»
    [L:2025:9 art. 105] «El inicio de pruebas de un proyecto sin la cobertura formal de admisión favorable.» «El incumplimiento de contratación de un seguro de responsabilidad civil, aval bancario, seguro de caución u otra equivalente en los casos requeridos.» -/
def Infringement.grade : Infringement → Option Grade
  | .noWorkPlanInTime harm | .noFollowUpReport harm => if harm then some .minor else none
  | .trialWithoutAdmission | .trialWithoutInsurance => some .serious
  | .noInformedConsent | .trialTermsBroken => some .minor
  | .informationWithheld total harm => if total || harm then some .minor else none

/-- Two final sanctions for minor infringements within a year make the next one serious.
    [L:2025:9 art. 103] «Las infracciones leves serán tipificadas y sancionadas como graves cuando el infractor hubiere sido sancionado por otras dos leves que sean firmes en vía administrativa dentro del período de un año.» -/
def Infringement.gradeAfter (i : Infringement) (finalMinorSanctionsWithinYear : Nat) : Option Grade :=
  match i.grade with
  | some .minor => if 2 ≤ finalMinorSanctionsWithinYear then some .serious else some .minor
  | g => g

/-- [L:2025:9 art. 107] «Las infracciones graves serán sancionadas con multas de 2.001 a 6.000 euros.» «Las infracciones leves serán sancionadas con multas de 101 a 2000 euros.» -/
def Grade.fine : Grade → NatCents × NatCents
  | .minor => (euros 101, euros 2000)
  | .serious => (euros 2001, euros 6000)

/-- The infringement and the sanction lapse in the same time. A lasting infringement counts from its end, a sanction from the day after it becomes final.
    [L:2025:9 art. 108] «Las infracciones graves prescribirán a los tres años y las leves a los seis meses.» «En el caso de infracciones continuadas o permanentes, el plazo comenzará a correr desde que finalizó la conducta infractora.» [L:2025:9 art. 109] «Las sanciones impuestas por infracciones graves prescribirán a los tres años, y las impuestas por infracciones leves a los seis meses.» «El plazo de prescripción comenzará a contarse desde el día siguiente a aquel en que adquiera firmeza la resolución por la que se imponga la sanción.» -/
def Grade.limitation : Grade → Span
  | .minor => .months 6
  | .serious => .years 3

/-- The missing plan alone never costs more than 2 000 euros; only after two final sanctions within a year can it reach 6 000. -/
theorem missing_plan_costs (harm : Bool) (n : Nat) (g : Grade) (h : (Infringement.noWorkPlanInTime harm).gradeAfter n = some g) :
    harm = true ∧ (n < 2 → g.fine.2 = euros 2000) ∧ g.fine.2 ≤ euros 6000 := by
  cases harm
  · simp [Infringement.gradeAfter, Infringement.grade] at h
  · by_cases hn : 2 ≤ n
    · simp [Infringement.gradeAfter, Infringement.grade, hn] at h
      subst h
      exact ⟨rfl, fun h => by omega, by decide⟩
    · simp [Infringement.gradeAfter, Infringement.grade, hn] at h
      subst h
      exact ⟨rfl, fun _ => rfl, by decide⟩

/-- Firms that took the direct aid granted on the occasion of Real Decreto-ley 7/2026 and owe a plan but have none pay the aid back, harm or no harm.
    [RDL:2026:7 art. 64] «el incumplimiento de la obligación disponer de plan de movilidad sostenible por parte de las empresas conllevará el reintegro de las ayudas recibidas» -/
def aidToPayBack (w : Worksite) (planInTime : Bool) (aidReceived : NatCents) : Option NatCents :=
  w.owesPlan.map (fun owes => if owes && !planInTime then aidReceived else 0)

theorem aid_example : aidToPayBack ⟨300, 100, false⟩ false (euros 5000) = some (euros 5000) ∧ aidToPayBack ⟨300, 100, false⟩ true (euros 5000) = some 0 := by decide

/-- Being late without harm to the system of mobility is a breach without a fine in this act. -/
theorem breach_without_sanction :
    Worksite.owesPlan ⟨300, 100, false⟩ = some true ∧ (Infringement.noWorkPlanInTime false).grade = none := by decide

end SpanishLaw.Public.SustainableMobility
