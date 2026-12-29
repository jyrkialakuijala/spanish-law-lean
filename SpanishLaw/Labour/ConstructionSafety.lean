import SpanishLaw.Civil.Subcontracting
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Safety on construction sites: study, plan, coordinators, stoppage, notices, workers tied to a site

Real Decreto 1627/1997, with the parts of Ley 32/2006 and Real Decreto 1109/2007 on the book of subcontracting and on the end of contracts tied to a site. How deep a chain of subcontractors may be is in `Civil.Subcontracting`; duties of every employer in
`HealthAndSafety`.

COVERS RD:1997:1627 1-19, da-unica
COVERS L:2006:32 6, 8, 9, 10, da-3
COVERS RD:2007:1109 13-16
LEFT OUT RD:1997:1627 5, 6, 8, 9, 10, 12, 16: contents of the study, principles of prevention, tasks of the coordinator, duties of the self-employed, consultation; assessed on the site
LEFT OUT RD:1997:1627 15: information of the workers that they can understand
LEFT OUT RD:1997:1627 17: declaration of the office that supervises public projects
LEFT OUT RD:1997:1627 18: notice before the works (*aviso previo*), repealed in 2010; article 19 took its place
LEFT OUT RD:1997:1627 1: regulation on prevention services, which holds beside this decree
LEFT OUT RD:1997:1627 14: stoppage under Ley 31/1995 and the contracts of the administration
LEFT OUT L:2006:32 6, 10: the register of accredited firms is public; what it holds and how training is proved is for regulations and the national agreement
LEFT OUT L:2006:32 da-3: criteria of the national agreement for choosing among workers and for training
LEFT OUT RD:2007:1109 14: second book, book lost or sent to a court
LEFT OUT RD:2007:1109 16: copy of the book for the director of a building work, for the book of the building
LEFT OUT RDLEG:2000:5 42: other joint liabilities; temporary agency work
LEFT OUT RDLEG:2000:5 11-13: other infringements; fines are in `LabourSanctions`
-/

namespace SpanishLaw.Labour.ConstructionSafety

open SpanishLaw.Core

/-! ## Before the works: study and coordinators -/

/-- The project as its author estimates it. -/
structure Project where
  /-- *Presupuesto de ejecución por contrata.* -/
  budget : NatCents
  workingDays : Nat
  /-- Greatest number of workers at one time. -/
  workersAtOnce : Nat
  /-- Sum of the days worked by all workers. -/
  volume : Nat
  tunnelGalleryPipeOrDam : Bool
  deriving DecidableEq, Repr

/-- 75 million pesetas in cents of euro, at 166.386 pesetas for a euro, rounded to the nearest cent. The rate stands in an act of the Union, not in the Spanish text.
    [L:1998:46 art. 11] «deberán redondearse por exceso o por defecto al céntimo más próximo» -/
def budgetThreshold : NatCents := divRound (75000000 * 1000 * 100) 166386 .halfUp

theorem threshold_in_euros : budgetThreshold = 45075908 := by decide

/-- Whether the developer must have the full study made, not only the basic one.
    [RD:1997:1627 art. 4] «a) Que el presupuesto de ejecución por contrata incluido en el proyecto sea igual o superior a 75 millones de pesetas. b) Que la duración estimada sea superior a 30 días laborables, empleándose en algún momento a más de 20
    trabajadores simultáneamente. c) Que el volumen de mano de obra estimada, entendiendo por tal la suma de los días de trabajo del total de los trabajadores en la obra, sea superior a 500. d) Las obras de túneles, galerías, conducciones subterráneas y
    presas.» -/
def Project.fullStudy (p : Project) : Bool :=
  decide (budgetThreshold ≤ p.budget) || (decide (30 < p.workingDays) && decide (20 < p.workersAtOnce)) || decide (500 < p.volume) || p.tunnelGalleryPipeOrDam

inductive Study where
  | full | basic
  deriving DecidableEq, Repr

/-- A work with a project always has one of the two. [RD:1997:1627 art. 4] «En los proyectos de obras no incluidos en ninguno de los supuestos previstos en el apartado anterior, el promotor estará obligado a que en la fase de redacción del proyecto se
    elabore un estudio básico de seguridad y salud.» -/
def Project.study (p : Project) : Study := if p.fullStudy then .full else .basic

/-- Thirty days with fifty workers are long enough under letter c, though not under letter b. -/
theorem thresholds :
    (Project.mk (euros 100000) 31 21 400 false).study = .full ∧ (Project.mk (euros 100000) 30 21 400 false).study = .basic ∧
    (Project.mk (euros 100000) 30 50 1500 false).study = .full ∧ (Project.mk 45075907 10 5 50 false).study = .basic := by decide

/-- More money, time or people never make the lighter study enough. -/
theorem study_monotone (b b' : NatCents) (d w v d' w' v' : Nat) (t : Bool) (hb : b ≤ b') (hd : d ≤ d') (hw : w ≤ w') (hv : v ≤ v') (h : (Project.mk b d w v t).fullStudy = true) :
    (Project.mk b' d' w' v' t).fullStudy = true := by
  simp only [Project.fullStudy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases h with ((h | ⟨h, k⟩) | h) | h
  · exact .inl (.inl (.inl (Nat.le_trans h hb)))
  · exact .inl (.inl (.inr ⟨by omega, by omega⟩))
  · exact .inl (.inr (by omega))
  · exact .inr h

/-- Without the study in the project there is no visa of the professional college and no licence of the town. Reading adopted: the full study serves where the basic one is enough.
    [RD:1997:1627 art. 17] «será requisito necesario para el visado de aquél por el Colegio profesional correspondiente, expedición de la licencia municipal y demás autorizaciones y trámites por parte de las distintas Administraciones públicas» -/
def licencePossible (p : Project) (included : Option Study) : Bool := included == some p.study || included == some .full

/-- Who works on the site. A self-employed person with employees of his own counts as a firm.
    [RD:1997:1627 art. 2] «Cuando el trabajador autónomo emplee en la obra a trabajadores por cuenta ajena tendrá la consideración de contratista o subcontratista a efectos del presente Real Decreto.» -/
structure Site where
  designers : Nat
  firms : Nat
  selfEmployed : Nat
  deriving DecidableEq, Repr

/-- [RD:1997:1627 art. 3] «cuando en la elaboración del proyecto de obra intervengan varios proyectistas, el promotor designará un coordinador en materia de seguridad y de salud durante la elaboración del proyecto de obra» -/
def Site.designCoordinator (s : Site) : Bool := decide (2 ≤ s.designers)

/-- [RD:1997:1627 art. 3] «Cuando en la ejecución de la obra intervenga más de una empresa, o una empresa y trabajadores autónomos o diversos trabajadores autónomos, el promotor, antes del inicio de los trabajos o tan pronto como se constate dicha
    circunstancia, designará un coordinador en materia de seguridad y salud durante la ejecución de la obra.» -/
def Site.worksCoordinator (s : Site) : Bool := decide (2 ≤ s.firms + s.selfEmployed)

/-- One subcontractor, or one self-employed person beside the firm, is enough. -/
theorem second_participant (s : Site) (h : 1 ≤ s.firms) (k : 1 ≤ s.selfEmployed) : s.worksCoordinator = true := by
  unfold Site.worksCoordinator; exact decide_eq_true (by omega)

/-- What a clause in the contract of the coordinator, the developer or the contractors cannot do.
    [RD:1997:1627 art. 3] «podrá recaer en la misma persona» «La designación de los coordinadores no eximirá al promotor de sus responsabilidades.»
    [RD:1997:1627 art. 11] «Las responsabilidades de los coordinadores, de la dirección facultativa y del promotor no eximirán de sus responsabilidades a los contratistas y a los subcontratistas.» -/
inductive Clause where
  | samePersonInBothPhases
  | developerFreedByCoordinator
  | contractorFreedByCoordinator
  deriving DecidableEq, Repr
def Clause.valid : Clause → Bool
  | .samePersonInBothPhases => true
  | _ => false

/-- When the developer hires self-employed people himself, he counts as contractor towards them, unless he is the head of a family who has his own dwelling built or repaired.
    [RD:1997:1627 art. 2] «Cuando el promotor contrate directamente trabajadores autónomos para la realización de la obra o de determinados trabajos de la misma, tendrá la consideración de contratista respecto de aquéllos» «no será de aplicación cuando la
    actividad contratada se refiera exclusivamente a la construcción o reparación que pueda contratar un cabeza de familia respecto de su vivienda» -/
def developerIsContractor (hiresSelfEmployedDirectly onlyOwnDwelling : Bool) : Bool := hiresSelfEmployedDirectly && !onlyOwnDwelling

/-- Whether the decree holds at all. [RD:1997:1627 art. 1] «no será de aplicación a las industrias extractivas a cielo abierto o subterráneas o por sondeos» -/
def decreeApplies (constructionOrCivilEngineering extractiveIndustry : Bool) : Bool := constructionOrCivilEngineering && !extractiveIndustry

/-! ## The plan -/

/-- Plan of one contractor. -/
structure Plan where
  /-- Lowers the protection of the study. -/
  lessProtection : Bool
  /-- Money for safety in the study and in the plan; for a basic study there is no such sum: `none`. -/
  safetyBudget : Option (NatCents × NatCents)
  alternativesJustified : Bool
  deriving DecidableEq, Repr

/-- [RD:1997:1627 art. 7] «cada contratista elaborará un plan de seguridad y salud en el trabajo» «que no podrán implicar disminución de los niveles de protección previstos en el estudio o estudio básico» «que no podrá implicar disminución del importe total»
    [RD:1997:1627 art. 5] «previa justificación técnica debidamente motivada, siempre que ello no suponga disminución del importe total, ni de los niveles de protección contenidos en el estudio» -/
def Plan.approvable (p : Plan) : Bool :=
  !p.lessProtection && p.alternativesJustified && match p.safetyBudget with
  | none => true
  | some (study, plan) => decide (study ≤ plan)

/-- To save on safety is never a reason for an alternative. -/
theorem no_cheaper_plan (a : Bool) (s p : NatCents) (h : p < s) : (Plan.mk false (some (s, p)) a).approvable = false := by
  have : ¬ s ≤ p := Nat.not_le.mpr h
  simp [Plan.approvable, this]

inductive Approver where
  | coordinator | directionOfTheWorks | administration
  deriving DecidableEq, Repr

/-- Who approves it, and any later change of it.
    [RD:1997:1627 art. 7] «El plan de seguridad y salud deberá ser aprobado, antes del inicio de la obra, por el coordinador en materia de seguridad y de salud durante la ejecución de la obra.» «En el caso de obras de las Administraciones públicas, el plan, con el
    correspondiente informe del coordinador en materia de seguridad y de salud durante la ejecución de la obra, se elevará para su aprobación a la Administración pública que haya adjudicado la obra.» «Cuando no sea necesaria la designación de coordinador, las funciones
    que se le atribuyen en los párrafos anteriores serán asumidas por la dirección facultativa.» «podrá ser modificado por el contratista» «pero siempre con la aprobación expresa en los términos del apartado 2» -/
def Site.approver (s : Site) (publicWork : Bool) : Approver :=
  if publicWork then .administration else if s.worksCoordinator then .coordinator else .directionOfTheWorks

/-- Work may start: every contractor has an approved plan, told the authority that the site opens, and enclosed the plan. Both must come before the work; dates have no hours, so an act of the same day is let pass.
    [RD:1997:1627 art. 19] «La comunicación de apertura del centro de trabajo a la autoridad laboral competente deberá ser previa al comienzo de los trabajos y se presentará únicamente por los empresarios que tengan la consideración de contratistas»
    «incluirá el plan de seguridad y salud» -/
structure Contractor where
  planApprovedOn : Option Date
  openingNotifiedOn : Option Date
  planEnclosed : Bool
  deriving DecidableEq, Repr
def Contractor.mayStart (c : Contractor) (start : Date) : Bool :=
  match c.planApprovedOn, c.openingNotifiedOn with
  | some a, some n => decide (a ≤ start) && decide (n ≤ start) && c.planEnclosed
  | _, _ => false

theorem tacit_approval_is_none (n : Option Date) (e : Bool) (d : Date) : (Contractor.mk none n e).mayStart d = false := rfl

/-- Who has to notify the opening: contractors, not subcontractors and not the developer as such. -/
def notifiesOpening : Civil.Subcontracting.Post → Bool
  | .contractor => true
  | _ => false

/-! ## On the site -/

/-- What someone writes into the *libro de incidencias*. -/
inductive Entry where
  | newRemark | repeatedWarningUnheeded | stoppage
  deriving DecidableEq, Repr

/-- Hours within which a copy must go to the labour inspectorate; `none`: no copy is due, only the contractor and the workers' representatives are told.
    [RD:1997:1627 art. 13] «deberán notificarla al contratista afectado y a los representantes de los trabajadores de éste. En el caso de que la anotación se refiera a cualquier incumplimiento de las advertencias u observaciones previamente anotadas en dicho libro por las
    personas facultadas para ello, así como en el supuesto a que se refiere el artículo siguiente, deberá remitirse una copia a la Inspección de Trabajo y Seguridad Social en el plazo de veinticuatro horas.» -/
def Entry.copyWithinHours : Entry → Option Nat
  | .newRemark => none
  | _ => some 24

/-- Whether the work, or a part of it, may be stopped by this person. Any member of the direction of the works can, not the coordinator alone.
    [RD:1997:1627 art. 14] «el coordinador en materia de seguridad y salud durante la ejecución de la obra o cualquier otra persona integrada en la dirección facultativa observase incumplimiento de las medidas de seguridad y salud» «quedando facultado para, en circunstancias
    de riesgo grave e inminente para la seguridad y la salud de los trabajadores, disponer la paralización de los tajos o, en su caso, de la totalidad de la obra» -/
def mayStop (inDirectionOfWorks breachSeen : Bool) (graveImminentRisk : Finding) : Option Bool :=
  if inDirectionOfWorks && breachSeen then graveImminentRisk.decide true false else some false

/-- Contractor and subcontractor answer jointly and severally for what follows from a breach of the plan.
    [RD:1997:1627 art. 11] «los contratistas y los subcontratistas responderán solidariamente de las consecuencias que se deriven del incumplimiento de las medidas previstas en el plan, en los términos del apartado 2 del artículo 42 de la Ley de Prevención de Riesgos Laborales» -/
def jointlyLiable (breachOfPlan : Bool) : Bool := breachOfPlan

/-- Paragraphs of article 42 of Ley 31/1995 that still have words. [L:1995:31 art. 42] «El incumplimiento por los empresarios de sus obligaciones en materia de prevención de riesgos laborales dará lugar a responsabilidades administrativas» «2. (Derogado)» «Las responsabilidades
    administrativas que se deriven del procedimiento sancionador serán compatibles con las indemnizaciones por los daños y perjuicios causados» -/
def liabilityArticleParagraphs : List Nat := [1, 3]

/-- FINDING: the joint liability is given in the terms of a paragraph that was repealed in 2000; the decree still points at it. The rule that took its place, on the principal firm and its contractors, stands in the act on infringements, and forbids pacts that evade it.
    [RDLEG:2000:5 art. 42] «Los pactos que tengan por objeto la elusión, en fraude de ley, de las responsabilidades establecidas en este apartado son nulos y no producirán efecto alguno.» -/
theorem joint_liability_points_nowhere : 2 ∉ liabilityArticleParagraphs := by decide

/-- What the persons who watch for each contractor (*recursos preventivos*) must bring about.
    [RD:1997:1627 art. da-unica] «se observe un deficiente cumplimiento de las actividades preventivas, las personas a las que se asigne la presencia deberán dar las instrucciones necesarias» «se observe ausencia, insuficiencia o falta de adecuación de las medidas preventivas» «que
    procederá de manera inmediata a la adopción de las medidas necesarias para corregir las deficiencias y a la modificación del plan» -/
inductive Observed where
  | measuresNotFollowed | measuresInsufficient
  deriving DecidableEq, Repr
def Observed.planMustChange : Observed → Bool
  | .measuresInsufficient => true
  | .measuresNotFollowed => false

/-! ## The book of subcontracting -/

/-- One subcontract of the contractor, by dates. -/
structure BookRecord where
  /-- The book was sealed by the labour authority. -/
  bookObtained : Date
  entered : Date
  contracted : Date
  workBegan : Date
  deriving DecidableEq, Repr

/-- [RD:2007:1109 art. 13] «con carácter previo a la subcontratación con un subcontratista o trabajador autónomo de parte de la obra que tenga contratada, deberá obtener un Libro de Subcontratación habilitado»
    [RD:2007:1109 art. 15] «con anterioridad al inicio de estos, todas y cada una de las subcontrataciones»
    [L:2006:32 art. 8] «cada contratista deberá disponer de un Libro de Subcontratación» «deberá permanecer en todo momento en la obra» -/
def BookRecord.inOrder (r : BookRecord) : Bool := decide (r.bookObtained ≤ r.contracted) && decide (r.entered ≤ r.workBegan)

/-- Until when the contractor keeps it. [RD:2007:1109 art. 16] «deberá conservarlo durante los cinco años posteriores a la finalización de su participación en la obra» -/
def keepBookUntil (participationEnded : Date) : Date := civilExpiry participationEnded (.years 5)

/-- Who must be told of a subcontract. [RD:2007:1109 art. 16] «deberá comunicar la subcontratación anotada al coordinador de seguridad y salud» «deberá comunicar la subcontratación anotada a los representantes de los trabajadores de las diferentes empresas incluidas en el ámbito de
    ejecución de su contrato» «Cuando la anotación efectuada suponga la ampliación excepcional» «en el plazo de los cinco días hábiles siguientes a su aprobación por la dirección facultativa»
    [L:2006:32 art. 9] «deberán ser informados de las contrataciones y subcontrataciones que se hagan en la misma» -/
inductive Told where
  | coordinator | workersRepresentatives | labourAuthority
  deriving DecidableEq, Repr
def toBeTold (extraLevel : Bool) : List Told := if extraLevel then [.coordinator, .workersRepresentatives, .labourAuthority] else [.coordinator, .workersRepresentatives]

/-- Last day to send the labour authority the report on an extra level, from its approval by the direction of the works (text under `Told`). -/
def extraLevelReportBy (p : Place) (approved : Date) : Date := adminDaysExpiry p approved 5

/-! ## Breaches of these duties as infringements -/

inductive Breach where
  | noBookOnSite | bookNotKeptInOrder | noPlan | noCoordinator | noStudy | extraLevelWithoutCause
  deriving DecidableEq, Repr
inductive Class where
  | light | serious | verySerious
  deriving DecidableEq, Repr
/-- Class of the infringement; `specialRisks`: work with special risks of annex II.
    [RDLEG:2000:5 art. 11] «No disponer el contratista en la obra de construcción del Libro de Subcontratación»
    [RDLEG:2000:5 art. 12] «Incumplir la obligación de elaborar el plan de seguridad y salud en el trabajo» «No designar los coordinadores en materia de seguridad y salud cuando ello sea preceptivo.» «Incumplir la obligación de que se elabore el estudio o, en su caso, el estudio básico de
    seguridad y salud, cuando ello sea preceptivo» «No llevar en orden y al día el Libro de Subcontratación exigido» «es infracción grave del promotor de la obra permitir, a través de la actuación de la dirección facultativa, la aprobación de la ampliación excepcional de la cadena de
    subcontratación cuando manifiestamente no concurran las causas motivadoras»
    [RDLEG:2000:5 art. 13] «es infracción muy grave del promotor de la obra permitir» «cuando se trate de trabajos con riesgos especiales» -/
def Breach.class (specialRisks : Bool) : Breach → Class
  | .noBookOnSite => .light
  | .extraLevelWithoutCause => if specialRisks then .verySerious else .serious
  | _ => .serious

/-- FINDING: a contractor who does not have the book on the site commits a light infringement, one who has it and does not keep it up to date a serious one. Whether to have none at all is also a failure to keep it in order the act does not say. -/
theorem worse_to_have_a_bad_book (r : Bool) : Breach.class r .noBookOnSite = .light ∧ Breach.class r .bookNotKeptInOrder = .serious := ⟨rfl, rfl⟩

/-! ## Permanent contracts tied to a site -/

/-- Days that the act wants to pass between the acts of the employer and the end of the work of this person on the site. -/
structure SiteEnd where
  /-- Permanent contract whose object is work tied to construction sites, *contrato indefinido adscrito a obra*. -/
  tiedToSite : Bool
  /-- *Personal de estructura.* -/
  coreStaff : Bool
  offerInWriting : Bool
  offered : Date
  siteEnds : Date
  deriving DecidableEq, Repr

/-- The new post was offered in time and form.
    [L:2006:32 art. da-3] «La finalización de la obra en la que presta servicios la persona trabajadora determinará la obligación para la empresa de efectuarle una propuesta de recolocación» «será formalizada por escrito mediante una cláusula que se anexará al contrato de trabajo» «será
    sometida a aceptación por parte de la persona trabajadora con quince días de antelación a la finalización de su trabajo en la obra» «no resultará aplicable a las personas trabajadoras que formen parte del personal de estructura» -/
def SiteEnd.offerValid (s : SiteEnd) : Bool := s.tiedToSite && !s.coreStaff && s.offerInWriting && decide (s.offered.addDays 15 ≤ s.siteEnds)

inductive Reply where
  | accepts (on : Date) | rejects (on : Date) | silent
  deriving DecidableEq, Repr

/-- Silence for seven days is a refusal; so is an acceptance that comes later. The answer must be in writing; the act does not say what an oral one is worth.
    [L:2006:32 art. da-3] «deberá notificar por escrito a la empresa la aceptación o rechazo de la propuesta en el plazo de siete días desde que tenga conocimiento de la comunicación empresarial. Transcurrido dicho plazo sin contestación se entenderá que la persona trabajadora rechaza la propuesta
    de recolocación.» -/
def Reply.accepted (r : Reply) (knew : Date) : Bool := match r with
  | .accepts d => decide (d ≤ knew.addDays 7)
  | _ => false

/-- Why the contract may end. -/
inductive Ground where
  | refusesPost
  | skillUnfitOrTooMany
  | noSiteInProvince
  deriving DecidableEq, Repr

/-- Whether the contract can be ended on this ground.
    [L:2006:32 art. da-3] «Una vez efectuada la propuesta de recolocación, el contrato indefinido adscrito a obra podrá extinguirse por motivos inherentes a la persona trabajadora cuando se dé alguna de las siguientes circunstancias: a) La persona trabajadora afectada rechaza la recolocación. b) La
    cualificación de la persona afectada, incluso tras un proceso de formación o recualificación, no resulta adecuada a las nuevas obras que tenga la empresa en la misma provincia, o no permite su integración en estas, por existir un exceso de personas con la cualificación necesaria» «c) La inexistencia
    en la provincia en la que esté contratada la persona trabajadora de obras de la empresa acordes a su cualificación profesional» «la empresa deberá notificar la extinción del contrato a la persona trabajadora afectada con una antelación de quince días a su efectividad»
    `noticeDays`: days of notice given to the worker for the grounds b and c. -/
def mayEnd (s : SiteEnd) (g : Ground) (refused : Bool) (noticeDays : Nat) : Bool :=
  s.offerValid && match g with
  | .refusesPost => refused
  | _ => decide (15 ≤ noticeDays)

/-- Notices to others before the end. [L:2006:32 art. da-3] «con cinco días de antelación a su efectividad» «deberá ser puesta en conocimiento de la representación legal de las personas trabajadoras con una antelación de siete días a su efectividad» -/
def siteEndToldBy (siteEnds : Date) : Date := siteEnds.addDays (-5)
def contractEndToldBy (contractEnds : Date) : Date := contractEnds.addDays (-7)

/-- Compensation: seven per cent of the wage items of the tables of the agreement that accrued during the whole contract, or more by the national agreement.
    [L:2006:32 art. da-3] «una indemnización del siete por ciento calculada sobre los conceptos salariales establecidos en las tablas del convenio colectivo que resulte de aplicación y que hayan sido devengados durante toda la vigencia del contrato, o la superior establecida por el Convenio General del
    Sector de la Construcción» -/
def compensation (tableWagesOfWholeContract : NatCents) (nationalAgreement : Option NatCents) : NatCents := max (applyBpsFloor tableWagesOfWholeContract 700) (nationalAgreement.getD 0)

/-- It grows with the length of the contract without a ceiling, unlike that for objective grounds. -/
theorem compensation_grows (a b : NatCents) (n : Option NatCents) (h : a ≤ b) : compensation a n ≤ compensation b n := by
  have := applyBpsFloor_mono_amount 700 h
  unfold compensation; dsimp only [NatCents] at *; omega

/-- An offer fourteen days before the end does not allow the contract to end, though the worker refuses. -/
theorem fourteen_days_are_not_enough :
    mayEnd ⟨true, false, true, ⟨2026, 9, 16⟩, ⟨2026, 9, 30⟩⟩ .refusesPost true 0 = false ∧ mayEnd ⟨true, false, true, ⟨2026, 9, 15⟩, ⟨2026, 9, 30⟩⟩ .refusesPost true 0 = true ∧
    Reply.accepted .silent ⟨2026, 9, 15⟩ = false := by decide

end SpanishLaw.Labour.ConstructionSafety
