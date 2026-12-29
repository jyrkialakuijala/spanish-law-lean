import SpanishLaw.Core.Time
import SpanishLaw.Core.OpenTexture

/-!
# Strikes and lock-outs

Real Decreto-ley 17/1977, a decree older than the Constitution. The Constitutional Court struck out parts of it (judgment 11/1981), as the notes of the official text record; those parts
are not used here.

COVERS RDL:1977:17 1-19, 25-26
LEFT OUT RDL:1977:17 1: general statement of the right
LEFT OUT RDLEG:2015:2 86: duration of agreements; see `CollectiveAgreements`
LEFT OUT RDL:1977:17 9, 14, 18, 19, 25, 26: mediation, reopening on order, and the administrative procedure of collective conflicts, now in the act on labour courts
LEFT OUT RDL:1977:17 3, 15, 16, 17: sanctions of the administration and by reference to repealed rules; see `LabourSanctions`
-/

namespace SpanishLaw.Labour.Strikes

open SpanishLaw.Core

/-! ## Giving up the right -/

inductive Waiver where
  | inEmploymentContract
  /-- in a collective agreement, while it is in force -/
  | inCollectiveAgreement (inForce denounced : Bool)
  deriving DecidableEq, Repr

/-- [RDL:1977:17 art. 2] «Son nulos los pactos establecidos en contratos individuales de trabajo que contengan la renuncia o cualquier otra restricción al derecho de huelga.»
    [RDL:1977:17 art. 8] «Los Convenios Colectivos podrán establecer normas complementarias relacionadas con los procedimientos de solución de los conflictos que den origen a la huelga, así como la
    renuncia, durante su vigencia, al ejercicio de tal derecho.»
    [RDLEG:2015:2 art. 86] «si bien las cláusulas convencionales por las que se hubiera renunciado a la huelga durante la vigencia de un convenio decaerán a partir de su denuncia» -/
def Waiver.binds : Waiver → Bool
  | .inEmploymentContract => false
  | .inCollectiveAgreement f d => f && !d

theorem peace_clause_dies_with_denunciation (f : Bool) : (Waiver.inCollectiveAgreement f true).binds = false := by cases f <;> rfl

/-! ## Calling a strike -/

/-- How it was decided; the decision goes into signed minutes (`Strike.inMinutes`). The rules that asked for a decision in each centre, for three quarters of the representatives and for a quarter of the staff to ask for the vote are unconstitutional and
    left out.
    [RDL:1977:17 art. 3] «Los trabajadores, a través de sus representantes. El acuerdo será adoptado, en reunión conjunta de dichos representantes, por decisión mayoritaria de los mismos.» «La
    votación habrá de ser secreta y se decidirá por mayoría simple.» -/
inductive Decision where
  | representatives (inFavour present : Nat)
  | directVote (secret : Bool) (yes no : Nat)
  deriving DecidableEq, Repr
def Decision.valid : Decision → Bool
  | .representatives f p => decide (p < 2 * f)
  | .directVote s y n => s && decide (n < y)

/-- After the judgment no quorum is left: a single representative at the meeting can call the strike, and three votes against two in a firm of a thousand. -/
theorem no_quorum_left : (Decision.representatives 1 1).valid = true ∧ (Decision.directVote true 3 2).valid = true := by decide

/-- Days of notice.
    [RDL:1977:17 art. 3] «La comunicación de huelga deberá hacerse por escrito y notificada con cinco días naturales de antelación, al menos, a su fecha de iniciación.»
    [RDL:1977:17 art. 4] «Cuando la huelga afecte a empresas encargadas de cualquier clase de servicios públicos, el preaviso del comienzo de huelga al empresario y a la autoridad laboral habrá de
    ser, al menos, de diez días naturales.» -/
def noticeDays (publicService : Bool) : Nat := if publicService then 10 else 5

/-- `toEmployer`: if the staff voted, the day on which their representatives told the employer of the vote.
    [RDL:1977:17 art. 3] «Cuando el acuerdo de declaración de huelga lo adopten directamente los trabajadores mediante votación, el plazo de preaviso comenzará a contarse desde que los representantes de los trabajadores comuniquen al empresario la celebración de la misma.» -/
structure Notice where
  inWriting : Bool
  toEmployer : Date
  toAuthority : Date
  start : Date
  publicService : Bool
  /-- aims, steps taken to settle, starting date, members of the strike committee -/
  complete : Bool
  /-- told to the users before the strike -/
  publicTold : Bool

/-- [RDL:1977:17 art. 3] «La comunicación de huelga habrá de contener los objetivos de ésta, gestiones realizadas para resolver las diferencias, fecha de su inicio y composición del comité de
    huelga.» «habrá de ser comunicado al empresario o empresarios afectados y a la autoridad laboral»
    [RDL:1977:17 art. 4] «deberán dar a la huelga, antes de su iniciación, la publicidad necesaria para que sea conocida por los usuarios del servicio» -/
def Notice.valid (n : Notice) : Bool :=
  n.inWriting && n.complete && decide ((Date.max n.toEmployer n.toAuthority).addDays (noticeDays n.publicService) ≤ n.start) && (!n.publicService || n.publicTold)

/-- Strike committee. That its members must work in the centre holds, after the judgment, only when one centre is on strike.
    [RDL:1977:17 art. 5] «Sólo podrán ser elegidos miembros del comité de huelga trabajadores del propio centro de trabajo afectados por el conflicto.» «La composición del comité de huelga no podrá
    exceder de doce personas.» -/
def committeeValid (members centresOnStrike : Nat) (allFromTheCentre : Bool) : Bool := decide (members ≤ 12) && (decide (1 < centresOnStrike) || allFromTheCentre)

/-! ## When it is unlawful -/

inductive Form where
  | stopWork | occupation | rotating | strategicSector | goSlowOrToRule
  deriving DecidableEq, Repr

/-- [RDL:1977:17 art. 7] «mediante la cesación de la prestación de servicios por los trabajadores afectados y sin ocupación por los mismos del centro de trabajo o de cualquiera de sus dependencias»
    «Las huelgas rotatorias, las efectuadas por los trabajadores que presten servicios en sectores estratégicos con la finalidad de interrumpir el proceso productivo, las de celo o reglamento y, en
    general, cualquier forma de alteración colectiva en el régimen de trabajo distinta a la huelga, se considerarán actos ilícitos o abusivos.» -/
def Form.lawful : Form → Bool
  | .stopWork => true
  | _ => false

/-- [RDL:1977:17 art. 11] «a) Cuando se inicie o se sostenga por motivos políticos o con cualquier otra finalidad ajena al interés profesional de los trabajadores afectados. b) Cuando sea de
    solidaridad o apoyo, salvo que afecte» […] «al interés profesional de quienes la promuevan o sostengan. c) Cuando tenga por objeto alterar, dentro de su período de vigencia, lo pactado en un
    Convenio Colectivo o lo establecido por laudo. d) Cuando se produzca contraviniendo lo dispuesto en el presente Real Decreto-ley, o lo expresamente pactado en Convenio Colectivo para la solución
    de conflictos.» The word that asked for a *direct* interest in b) was annulled by the Constitutional Court (judgment 11/1981); the BOE still prints it. -/
structure Strike where
  /-- political, or foreign to the workers' professional interest: assessed -/
  foreignAim : Bool
  solidarity : Bool
  touchesInterestOfStrikers : Bool
  againstAgreementInForce : Bool
  againstAgreedSettlementProcedure : Bool
  waived : Bool
  decision : Decision
  /-- [RDL:1977:17 art. 3] «se levantará acta, que deberán firmar los asistentes» «El resultado de ésta se hará constar en acta.» -/
  inMinutes : Bool
  notice : Notice
  form : Form
  /-- the workers have gone into the procedure of collective conflict -/
  inConflictProcedure : Bool

def Strike.lawful (s : Strike) : Bool :=
  !s.foreignAim && (!s.solidarity || s.touchesInterestOfStrikers) && !s.againstAgreementInForce && !s.againstAgreedSettlementProcedure && !s.waived &&
  s.decision.valid && s.inMinutes && s.notice.valid && s.form.lawful && !s.inConflictProcedure

/-- One day short and the strike is unlawful, by letter d). -/
theorem short_notice_unlawful (s : Strike) (h : s.notice.valid = false) : s.lawful = false := by simp [Strike.lawful, h]

/-- [RDL:1977:17 art. 17] «Cuando los trabajadores utilicen el procedimiento de Conflicto Colectivo de Trabajo no podrán ejercer el derecho de huelga.» If the employer began the procedure, it is the
    procedure that gives way: [RDL:1977:17 art. 18] «y los trabajadores ejerzan el derecho de huelga, se suspenderá dicho procedimiento» -/
theorem court_or_strike (s : Strike) (h : s.inConflictProcedure = true) : s.lawful = false := by simp [Strike.lawful, h]

/-- Denunciation ends a clause that gives up the strike, not letter c): a strike to change what the agreement says stays unlawful while the agreement is in force. -/
theorem denounced_agreement_still_bars (s : Strike) (h : s.againstAgreementInForce = true) : s.lawful = false ∧ (Waiver.inCollectiveAgreement true true).binds = false := by
  simp [Strike.lawful, h, Waiver.binds]

/-! ## Effects -/

/-- What a worker on strike has.
    [RDL:1977:17 art. 6] «El ejercicio del derecho de huelga no extingue la relación de trabajo, ni puede dar lugar a sanción alguna, salvo que el trabajador, durante la misma, incurriera en falta
    laboral.» «se entenderá suspendido el contrato de trabajo y el trabajador no tendrá derecho al salario» «permanecerá en situación de alta especial en la Seguridad Social, con suspensión de la
    obligación de cotización por parte del empresario y del propio trabajador. El trabajador en huelga no tendrá derecho a la prestación por desempleo, ni a la económica por incapacidad laboral
    transitoria.» «Se respetará la libertad de trabajo de aquellos trabajadores que no quisieran sumarse a la huelga.»
    Paragraph 7 is unconstitutional so far as the employer alone names the workers for upkeep (Constitutional Court, judgment 11/1981); see `namedForUpkeep`. -/
structure Effects where
  contractLives : Bool
  wage : Bool
  contributions : Bool
  unemploymentBenefit : Bool
  sickPay : Bool
  deriving DecidableEq, Repr
def effectsOfLawfulStrike : Effects := ⟨true, false, false, false, false⟩

/-- Taking part in a lawful strike is no ground to punish; a fault during it can be. -/
def mayBePunished (lawful tookPart ownFault : Bool) : Bool := ownFault || (tookPart && !lawful)

theorem lawful_strike_costs_no_sanction (t : Bool) : mayBePunished true t false = false := by cases t <;> rfl

/-- Who may do the work of the strikers. -/
inductive Replacement where
  /-- hired after the strike was notified, or from outside -/
  | outsider
  /-- of the same firm, but of another centre -/
  | otherCentreOfTheFirm
  /-- of the same centre -/
  | sameCentre
  deriving DecidableEq, Repr

/-- The decree looks at the firm.
    [RDL:1977:17 art. 6] «el empresario no podrá sustituir a los huelguistas por trabajadores que no estuviesen vinculados a la empresa al tiempo de ser comunicada la misma, salvo caso de
    incumplimiento de las obligaciones contenidas en el apartado número siete de este artículo» -/
def Replacement.allowedByDecree (safetyServicesRefused : Bool) : Replacement → Bool
  | .outsider => safetyServicesRefused
  | _ => true

/-- The act on sanctions looks at the centre.
    [RDLEG:2000:5 art. 8] «la sustitución de los trabajadores en huelga por otros no vinculados al centro de trabajo al tiempo de su ejercicio, salvo en los casos justificados por el
    ordenamiento» -/
def Replacement.fined (justifiedByLaw : Bool) : Replacement → Bool
  | .sameCentre => false
  | _ => !justifiedByLaw

/-- FINDING: bringing in workers from another centre of the same firm is not forbidden by the decree on strikes, but fined as very serious by the act on sanctions. -/
theorem workers_from_another_centre : Replacement.otherCentreOfTheFirm.allowedByDecree false = true ∧ Replacement.otherCentreOfTheFirm.fined false = true ∧
    ∀ r : Replacement, r.allowedByDecree false = true → r.fined false = true → r = .otherCentreOfTheFirm := by
  refine ⟨rfl, rfl, ?_⟩; intro r; cases r <;> decide

/-- Upkeep during the strike. The power of the employer alone to name the workers is unconstitutional; who names them with him the text does not say.
    [RDL:1977:17 art. 6] «El Comité de huelga habrá de garantizar durante la misma la prestación de los servicios necesarios para la seguridad de las personas y de las cosas, mantenimiento de los
    locales, maquinaria, instalaciones, materias primas y cualquier otra atención que fuese precisa para la ulterior reanudación de las tareas de la empresa.» -/
def namedForUpkeep (employerNames committeeTakesPart : Bool) : Option Bool := if employerNames then (if committeeTakesPart then some true else some false) else none

/-- What the authorities may still do. The power to order work again was struck out; compulsory arbitration stands if the arbitrators are impartial, and minimum services are open to review by the
    courts.
    [RDL:1977:17 art. 10] «teniendo en cuenta la duración o las consecuencias de la huelga, las posiciones de las partes y el perjuicio grave de la economía nacional» «mediante el establecimiento de
    un arbitraje obligatorio» «Cuando la huelga se declare en empresas encargadas de la prestación de cualquier género de servicios públicos o de reconocida e inaplazable necesidad y concurran
    circunstancias de especial gravedad, la Autoridad gubernativa podrá acordar las medidas necesarias para asegurar el funcionamiento de los servicios.» -/
inductive PublicMeasure where
  | orderBackToWork
  | compulsoryArbitration (graveHarmToEconomy impartialArbitrators : Bool)
  | minimumServices (publicOrUrgentService speciallyGrave : Bool)
  deriving DecidableEq, Repr
def PublicMeasure.allowed : PublicMeasure → Bool
  | .orderBackToWork => false
  | .compulsoryArbitration g i => g && i
  | .minimumServices p s => p && s

/-- End of a strike by agreement, at any time.
    [RDL:1977:17 art. 8] «El pacto que ponga fin a la huelga tendrá la misma eficacia que lo acordado en Convenio Colectivo.» «deberán negociar para llegar a un acuerdo, sin perjuicio de que en
    cualquier momento los trabajadores puedan dar por terminada aquélla» -/
def settlementBindsLikeAgreement (settled : Bool) : Bool := settled

/-- FINDING: the penalties for unlawful strikes point to an article of the same decree that the first Workers' Statute repealed (the official text shows it empty from 15 March 1980).
    [RDL:1977:17 art. 16] «incurrirán en la falta prevista en el apartado j) del artículo treinta y tres de este Real Decreto-ley» What remains are the grounds of dismissal of the Workers' Statute. -/
def art33InForce (d : Date) : Bool := decide (d < ⟨1980, 3, 15⟩)
theorem penalty_points_nowhere (d : Date) (h : (⟨1980, 3, 15⟩ : Date) ≤ d) : art33InForce d = false := by
  simp only [art33InForce, decide_eq_false_iff_not]
  intro k
  change (_ : Int) ≤ _ at h
  change (_ : Int) < _ at k
  omega

/-! ## Lock-out -/

/-- [RDL:1977:17 art. 12] «a) Existencia de notorio peligro de violencia para las personas o de daños graves para las cosas. b) Ocupación ilegal del centro de trabajo o de cualquiera de sus
    dependencias, o peligro cierto de que ésta se produzca. c) Que el volumen de la inasistencia o irregularidades en el trabajo impidan gravemente el proceso normal de producción.»
    [RDL:1977:17 art. 13] «deberá ponerlo en conocimiento de la Autoridad laboral en el término de doce horas» «se limitará al tiempo indispensable para asegurar la reanudación de la actividad de la
    empresa, o para la remoción de las causas que lo motivaron» -/
structure LockOut where
  /-- a strike or another collective irregularity at work is going on -/
  strikeOrIrregularity : Bool
  dangerOfViolenceOrDamage : Bool
  /-- unlawful occupation, or a certain danger of it -/
  occupation : Bool
  productionGravelyHindered : Bool
  hoursUntilReported : Nat
  noLongerThanNeeded : Bool
  /-- the labour authority ordered to reopen and he did not.
      [RDL:1977:17 art. 14] «cuando fuera requerido a tales fines por la Autoridad laboral, en el plazo que establezca el propio requerimiento» -/
  keptShutAgainstOrder : Bool
  deriving DecidableEq, Repr

def LockOut.grounded (l : LockOut) : Bool := l.strikeOrIrregularity && (l.dangerOfViolenceOrDamage || l.occupation || l.productionGravelyHindered)
def LockOut.lawful (l : LockOut) : Bool := l.grounded && decide (l.hoursUntilReported ≤ 12) && l.noLongerThanNeeded && !l.keptShutAgainstOrder

/-- Wages during a lock-out: none if lawful, all if not. Reading adopted: one with a ground, but reported late or kept up too long, is unlawful as a whole.
    [RDL:1977:17 art. 12] «efectuado dentro de los términos establecidos en el presente Real Decreto-ley, producirá respecto al personal afectado los efectos previstos en los párrafos uno, dos y tres del artículo seis»
    [RDL:1977:17 art. 15] «de abono a los trabajadores que hayan dejado de prestar sus servicios como consecuencia del cierre del centro de trabajo los salarios devengados durante el período de cierre
    ilegal» -/
def LockOut.wagesDue (l : LockOut) : Bool := !l.lawful

/-- A lock-out to forestall or to answer nothing but a demand is never lawful. -/
theorem no_offensive_lockout (l : LockOut) (h : l.strikeOrIrregularity = false) : l.lawful = false ∧ l.wagesDue = true := by
  simp [LockOut.wagesDue, LockOut.lawful, LockOut.grounded, h]

/-! ## Worked cases -/

/-- Notified on Monday 2 March, an ordinary strike can begin on the 7th, one in public transport on the 12th. -/
example : (Notice.mk true ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ ⟨2026, 3, 7⟩ false true false).valid = true ∧ (Notice.mk true ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ ⟨2026, 3, 6⟩ false true false).valid = false ∧
    (Notice.mk true ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ ⟨2026, 3, 11⟩ true true true).valid = false ∧ (Notice.mk true ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ ⟨2026, 3, 12⟩ true true true).valid = true := by decide
example : committeeValid 12 1 true = true ∧ committeeValid 13 1 true = false ∧ committeeValid 5 1 false = false ∧ committeeValid 5 3 false = true := by decide

end SpanishLaw.Labour.Strikes
