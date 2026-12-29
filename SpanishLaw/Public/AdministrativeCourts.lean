import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Administrative courts: access, time limits, competence, interim measures, costs, appeal, enforcement

COVERS L:1998:29 25-26, 28-30, 41-46, 51-52, 54, 69-73, 78, 81, 84-86, 89, 103-106, 108, 110, 114-116, 118-119, 121-122, 128-130, 132-133, 135-136, 139
COVERS L:1998:29 8, 14, 19, 23
COVERS L:1998:29 df-1
LEFT OUT L:1998:29 8: competence over the periphery of the State, elections, entry into homes and health measures; only municipalities and regions are modelled
LEFT OUT L:1998:29 19: standing of public bodies, unions and associations
LEFT OUT L:1998:29 42: value of claims in social security and of claims partly granted
LEFT OUT L:1998:29 45: documents that go with the first writing
LEFT OUT L:1998:29 51, 69: inadmissibility for want of competence, standing or for *res judicata*, inputs of `admissible`
LEFT OUT L:1998:29 52, 54, 78: conduct of the written and of the abbreviated proceedings beyond their time limits
LEFT OUT L:1998:29 85, 86, 89: conduct of the appeals beyond time limits and thresholds; regional cassation
LEFT OUT L:1998:29 88: the lists of cases in which objective interest is considered or presumed
LEFT OUT L:2015:39 124: treated in `AdministrativeReview`
LEFT OUT L:2000:1 135: electronic and paper filing, failures of the system
LEFT OUT L:1998:29 105: expropriation of the rights that a judgment recognises
LEFT OUT L:1998:29 108: means of the court against an administration that does not act
LEFT OUT L:1998:29 110: grounds for refusing the extension of a judgment
LEFT OUT L:1998:29 115, 116, 118, 119, 121, 122: conduct of the special proceedings beyond their time limits
LEFT OUT L:1998:29 122-bis, 122-ter, 122-quater, 127-bis: special authorisations and market unity
-/

namespace SpanishLaw.Public.AdministrativeCourts

open SpanishLaw.Core

/-! ## Access -/

/-- What can be attacked. [L:1998:29 art. 25] «El recurso contencioso-administrativo es admisible en relación con las disposiciones de carácter general y con los actos expresos y presuntos de la Administración pública que pongan fin a la vía administrativa, ya sean
    definitivos o de trámite, si estos últimos deciden directa o indirectamente el fondo del asunto, determinan la imposibilidad de continuar el procedimiento, producen indefensión o perjuicio irreparable» «También es admisible el recurso contra la
    inactividad de la Administración y contra sus actuaciones materiales que constituyan vía de hecho» -/
inductive Target where
  | regulation
  /-- `endsStage`: the act ends the administrative stage. `qualified`: a final decision, or a step that has one of the effects of the article. -/
  | act (endsStage qualified : Bool)
  | inactivity
  /-- *Vía de hecho*: material action without a legal ground. -/
  | unlawfulAction
  /-- Repeats an earlier final act, or confirms an act that was accepted by not being attacked in time. -/
  | confirmatory
  deriving DecidableEq, Repr

/-- [L:1998:29 art. 28] «No es admisible el recurso contencioso-administrativo respecto de los actos que sean reproducción de otros anteriores definitivos y firmes y los confirmatorios de actos consentidos por no haber sido recurridos en tiempo y forma.» -/
def Target.attackable : Target → Bool
  | .regulation | .inactivity | .unlawfulAction => true
  | .act e q => e && q
  | .confirmatory => false

/-- Whether the claim gets a judgment on the merits. [L:1998:29 art. 69] «a) Que el Juzgado o Tribunal Contencioso-administrativo carezca de jurisdicción. b) Que se hubiera interpuesto por persona incapaz, no debidamente representada o no legitimada. c) Que tuviera por
    objeto disposiciones, actos o actuaciones no susceptibles de impugnación. d) Que recayera sobre cosa juzgada o existiera litispendencia. e) Que se hubiera presentado el escrito inicial del recurso fuera del plazo establecido.»
    [L:1998:29 art. 19] «Las personas físicas o jurídicas que ostenten un derecho o interés legítimo.» -/
def admissible (jurisdiction standing : Bool) (t : Target) (alreadyJudged inTime : Bool) : Bool :=
  jurisdiction && standing && t.attackable && !alreadyJudged && inTime

/-- Whether the illegality of a regulation may still be pleaded against an act that applies it. [L:1998:29 art. 26] «La falta de impugnación directa de una disposición general o la desestimación del recurso que frente a ella se hubiera interpuesto no impiden la impugnación de los
    actos de aplicación» -/
def mayPleadAgainstRegulation (_attackedDirectlyInTime _directAttackFailed : Bool) : Bool := true

/-- Whether an administration may attack its own act. [L:1998:29 art. 43] «deberá, previamente, declararlo lesivo para el interés público» -/
def ownActAttackable (declaredHarmful : Bool) : Bool := declaredHarmful

/-- Who must have a *procurador* beside a lawyer. [L:1998:29 art. 23] «En sus actuaciones ante órganos unipersonales, las partes podrán conferir su representación a un Procurador y serán asistidas, en todo caso, por Abogado.» «En sus actuaciones ante órganos colegiados, las partes deberán conferir su
    representación a un Procurador y ser asistidas por Abogado. 3. Podrán, no obstante, comparecer por sí mismos los funcionarios públicos en defensa de sus derechos estatutarios, cuando se refieran a cuestiones de personal que no
    impliquen separación de empleados públicos inamovibles.» -/
structure Representation where
  lawyer : Bool
  procurator : Bool
  deriving DecidableEq, Repr

def representationNeeded (singleJudge officialOnOwnStatus dismissalOfTenured : Bool) : Representation :=
  if officialOnOwnStatus && !dismissalOfTenured then ⟨false, false⟩ else ⟨true, !singleJudge⟩

/-! ## August and the time to sue -/

/-- Whether counting `n` months from the month `m` passes through August. -/
def passesAugust (m n : Nat) : Bool := (List.range n).any fun k => (m + k) % 12 + 1 == 8

/-- Last day of a time limit of up to eleven months that stands still in August. A term that begins in August begins on 1 September.
    [L:1998:29 art. 128] «Durante el mes de agosto no correrá el plazo para interponer el recurso contencioso-administrativo ni ningún otro plazo de los previstos en esta Ley salvo para el procedimiento para la protección de los derechos fundamentales en el que el mes de agosto tendrá
    carácter de hábil.» «Los plazos son improrrogables, y una vez transcurridos el Secretario judicial correspondiente tendrá por caducado el derecho»
    Reading adopted: a term that meets August lasts a month longer; a last day that is no working day moves, as in civil procedure. -/
def monthsWithoutAugust (p : Place) (start : Date) (n : Nat) : Date :=
  let s := if start.month = 8 then { start with day := 31 } else start
  rollForward (p.courtDay false) searchDays (s.addMonths (if passesAugust s.month n then n + 1 else n))

/-- Day until whose fifteenth hour the writing can still be filed. The act on these courts is silent, so the act on civil procedure fills the gap.
    [L:1998:29 art. df-1] «En lo no previsto por esta Ley, regirá como supletoria la de Enjuiciamiento Civil.» [L:2000:1 art. 135] «si estuviere sujeta a plazo, procesal o sustantivo, podrá efectuarse hasta las quince horas del día hábil siguiente al del
    vencimiento del plazo» Reading adopted: that holds also for the writing that begins the action, for the time to sue is one of substance. -/
def fileUntil (p : Place) (lastDay : Date) : Date := graceDay p false lastDay

/-- An act notified on 25 May 2026: the two months end on Monday 27 July, and the writing is in time until 15:00 on the 28th; notified on 31 May, they end on 31 July and it is in time until 1 September. -/
theorem grace_after_the_last_day :
    monthsWithoutAugust .plain ⟨2026, 5, 25⟩ 2 = ⟨2026, 7, 27⟩ ∧ fileUntil .plain ⟨2026, 7, 27⟩ = ⟨2026, 7, 28⟩ ∧
    monthsWithoutAugust .plain ⟨2026, 5, 31⟩ 2 = ⟨2026, 7, 31⟩ ∧ fileUntil .plain ⟨2026, 7, 31⟩ = ⟨2026, 9, 1⟩ := by decide

/-- From what the time to sue runs. -/
inductive Occasion where
  /-- Publication of a regulation, or notification or publication of an express act that ends the administrative stage. -/
  | express (day : Date)
  /-- The act by silence arose on that day. -/
  | silence (day : Date)
  /-- Optional appeal (*reposición*): its express decision was notified, or it was taken as refused by silence. -/
  | afterOptionalAppeal (day : Date)
  /-- The administration does not give what it owes; end of the three months, or of the month for a final act, after the demand. -/
  | inactivity (waitingEnded : Date)
  /-- The administration declared its own act harmful. -/
  | declaredHarmful (day : Date)
  /-- Dispute between administrations; `day`: notice of the answer to the demand, or its rejection by silence, or without a demand the act itself. -/
  | betweenAdministrations (day : Date)
  deriving DecidableEq, Repr

/-- Last day to sue. [L:1998:29 art. 46] «El plazo para interponer el recurso contencioso-administrativo será de dos meses contados desde el día siguiente al de la publicación de la disposición impugnada o al de la notificación o publicación del acto que ponga fin a la vía administrativa, si fuera
    expreso. Si no lo fuera, el plazo será de seis meses y se contará, para el solicitante y otros posibles interesados, a partir del día siguiente a aquél en que, de acuerdo con su normativa específica, se produzca el acto presunto. 2. En los supuestos
    previstos en el artículo 29, los dos meses se contarán a partir del día siguiente al vencimiento de los plazos señalados en dicho artículo.» «El plazo para interponer el recurso contencioso-administrativo se contará desde el día siguiente a aquel en que se
    notifique la resolución expresa del recurso potestativo de reposición o en que éste deba entenderse presuntamente desestimado. 5. El plazo para interponer recurso de lesividad será de dos meses a contar desde el día siguiente a la fecha de la
    declaración de lesividad. 6. En los litigios entre Administraciones, el plazo para interponer recurso contencioso-administrativo será de dos meses, salvo que por Ley se establezca otra cosa.»
    Paragraph 4 names a beginning and no length for the case after an optional appeal. Reading adopted: two months. -/
def Occasion.lastDay (p : Place) : Occasion → Date
  | .express d | .afterOptionalAppeal d | .inactivity d | .declaredHarmful d | .betweenAdministrations d => monthsWithoutAugust p d 2
  | .silence d => monthsWithoutAugust p d 6

/-- Notified on 10 July 2026 the two months end on Tuesday 13 October (10 October is a Saturday, the 12th a holiday), not on 10 September; notified on 10 March on 11 May. -/
theorem august_does_not_run :
    Occasion.lastDay .plain (.express ⟨2026, 7, 10⟩) = ⟨2026, 10, 13⟩ ∧ Occasion.lastDay .plain (.express ⟨2026, 3, 10⟩) = ⟨2026, 5, 11⟩ ∧
    Occasion.lastDay .plain (.silence ⟨2026, 3, 10⟩) = ⟨2026, 10, 13⟩ := by decide

/-- An express act notified in August, whatever the day, has one and the same last day. -/
theorem all_of_august_is_one_day (p : Place) (y : Int) (a b n : Nat) :
    monthsWithoutAugust p ⟨y, 8, a⟩ n = monthsWithoutAugust p ⟨y, 8, b⟩ n := rfl

/-- FINDING: against silence the action is lost after six months, but no time limit binds the optional appeal against the same silence, whose refusal gives a new time to sue. Here the act by silence arose on 2 March 2026; the action was possible until
    2 October 2026. The optional appeal filed a year later, on 1 March 2027, is in time, is refused by silence a month later, and reopens the court until 1 June 2027.
    [L:2015:39 art. 124] «Si el acto no fuera expreso, el solicitante y otros posibles interesados podrán interponer recurso de reposición en cualquier momento a partir del día siguiente a aquel en que, de acuerdo con su normativa específica, se produzca el acto
    presunto. 2. El plazo máximo para dictar y notificar la resolución del recurso será de un mes.» -/
theorem lost_action_comes_back :
    Occasion.lastDay .plain (.silence ⟨2026, 3, 2⟩) = ⟨2026, 10, 2⟩ ∧
    adminExpiry .plain ⟨2027, 3, 1⟩ (.months 1) = ⟨2027, 4, 1⟩ ∧ Occasion.lastDay .plain (.afterOptionalAppeal ⟨2027, 4, 1⟩) = ⟨2027, 6, 1⟩ := by decide

/-- Waiting time before an action against inactivity. `finalAct`: the administration does not carry out its own final act.
    [L:1998:29 art. 29] «Si en el plazo de tres meses desde la fecha de la reclamación, la Administración no hubiera dado cumplimiento a lo solicitado o no hubiera llegado a un acuerdo con los interesados, éstos pueden deducir recurso contencioso-administrativo contra la inactividad de
    la Administración. 2. Cuando la Administración no ejecute sus actos firmes podrán los afectados solicitar su ejecución, y si ésta no se produce en el plazo de un mes desde tal petición, podrán los solicitantes formular recurso contencioso-administrativo» -/
def inactivityWait (finalAct : Bool) (demanded : Date) : Date := demanded.addMonths (if finalAct then 1 else 3)

/-- Last day to sue against a material action without legal ground, in working days without August. `demanded`: the day on which the end of it was demanded; the administration has ten days.
    [L:1998:29 art. 30] «Si dicha intimación no hubiere sido formulada o no fuere atendida dentro de los diez días siguientes a la presentación del requerimiento, podrá deducir directamente recurso contencioso-administrativo.»
    [L:1998:29 art. 46] «el plazo para interponer el recurso será de diez días a contar desde el día siguiente a la terminación del plazo establecido en el artículo 30. Si no hubiere requerimiento, el plazo será de veinte días desde el día en que se inició la actuación
    administrativa en vía de hecho» -/
def unlawfulActionBy (p : Place) (begun : Date) (demanded : Option Date) : Date :=
  match demanded with
  | some d => courtDaysExpiry p false (adminDaysExpiry p d 10) 10
  | none => courtDaysExpiry p false begun 20

/-- Between administrations no administrative appeal lies; a demand is possible within two months and is rejected by a month of silence.
    [L:1998:29 art. 44] «En los litigios entre Administraciones públicas no cabrá interponer recurso en vía administrativa. No obstante, cuando una Administración interponga recurso contencioso-administrativo contra otra, podrá requerirla previamente» «deberá producirse en el plazo de
    dos meses» «El requerimiento se entenderá rechazado si, dentro del mes siguiente a su recepción, el requerido no lo contestara.» «Queda a salvo lo dispuesto sobre esta materia en la legislación de régimen local.» -/
def demandRejectedOn (received : Date) : Date := received.addMonths 1

/-! ## Which court -/

/-- Kinds of case against a municipality or a region that matter for competence. -/
inductive Case where
  | municipalAct
  | municipalPlanningInstrument
  | municipalRegulation
  /-- Region, staff; `careerStartOrEnd`: beginning or end of the service of a career official. -/
  | regionalStaff (careerStartOrEnd : Bool)
  | regionalFine (amount : NatCents)
  /-- Ending of an activity or loss of a right, in months. -/
  | regionalOtherSanction (months : Nat)
  | regionalLiability (claimed : NatCents)
  | regionalOther
  deriving DecidableEq, Repr

inductive Court where
  /-- *Juzgado de lo Contencioso-administrativo.* -/
  | singleJudge
  /-- *Tribunal Superior de Justicia.* -/
  | regionalHighCourt
  deriving DecidableEq, Repr

/-- `byGovernment`: the act comes from the council of government of the region. Paragraph 8 of article 10 (judicial authorisation of general health measures) was annulled by Judgment 70/2022 of the Constitutional Court and is not modelled.
    [L:1998:29 art. 8] «frente a los actos de las entidades locales o de las entidades y corporaciones dependientes o vinculadas a las mismas, excluidas las impugnaciones de cualquier clase de instrumentos de planeamiento urbanístico» «frente a los actos administrativos de la Administración de
    las comunidades autónomas, salvo cuando procedan del respectivo Consejo de Gobierno, cuando tengan por objeto: a) Cuestiones de personal, salvo que se refieran al nacimiento o extinción de la relación de servicio de funcionarios públicos de carrera.
    b) Las sanciones administrativas que consistan en multas no superiores a 60.000 euros y en ceses de actividades o privación de ejercicio de derechos que no excedan de seis meses. c) Las reclamaciones por responsabilidad patrimonial cuya cuantía no exceda
    de 30.050 euros.»
    [L:1998:29 art. 10] «Los actos de las Entidades locales y de las Administraciones de las Comunidades Autónomas, cuyo conocimiento no esté atribuido a los Juzgados de lo Contencioso-Administrativo.» «Las disposiciones generales emanadas de las Comunidades Autónomas y de las Entidades
    locales.» -/
def Case.court (c : Case) (byGovernment : Bool) : Court :=
  match c with
  | .municipalAct => .singleJudge
  | .municipalPlanningInstrument | .municipalRegulation | .regionalOther => .regionalHighCourt
  | .regionalStaff s => if byGovernment || s then .regionalHighCourt else .singleJudge
  | .regionalFine a => if byGovernment || !decide (a ≤ euros 60000) then .regionalHighCourt else .singleJudge
  | .regionalOtherSanction m => if byGovernment || !decide (m ≤ 6) then .regionalHighCourt else .singleJudge
  | .regionalLiability a => if byGovernment || !decide (a ≤ euros 30050) then .regionalHighCourt else .singleJudge

/-- For a municipality the sum never matters: a claim of a million goes to the single judge, while from 30,050.01 € on a claim against the region goes to the high court. -/
theorem sums_count_only_against_the_region : Case.court .municipalAct false = .singleJudge ∧ Case.court (.regionalLiability (euros 30050 + 1)) false = .regionalHighCourt := by decide

/-- Where to sue. [L:1998:29 art. 14] «será competente el órgano jurisdiccional en cuya circunscripción tenga su sede el órgano que hubiere dictado la disposición o el acto originario impugnado» «en materia de responsabilidad patrimonial, personal, propiedades especiales y sanciones será
    competente, a elección del demandante, el juzgado o el tribunal en cuya circunscripción tenga aquél su domicilio o se halle la sede del órgano autor del acto originario impugnado» «en cuya circunscripción radiquen los inmuebles afectados cuando se impugnen
    planes de ordenación urbana y actuaciones urbanísticas, expropiatorias» Not modelled: against a region or municipality the choice stays within the district of its high court. -/
inductive Venue where
  | seatOfBody | choiceSeatOrDomicile | whereLandLies
  deriving DecidableEq, Repr

def venue (landUseOrExpropriation liabilityStaffOrSanction : Bool) : Venue :=
  if landUseOrExpropriation then .whereLandLies else if liabilityStaffOrSanction then .choiceSeatOrDomicile else .seatOfBody

/-! ## Value, abbreviated proceedings, appeal -/

/-- Value of a case with several claimants: each one for itself. [L:1998:29 art. 41] «Cuando existan varios demandantes, se atenderá al valor económico de la pretensión deducida por cada uno de ellos, y no a la suma de todos.» «En los supuestos de acumulación o de ampliación, la cuantía vendrá
    determinada por la suma del valor económico de las pretensiones objeto de aquéllas, pero no comunicará a las de cuantía inferior la posibilidad de casación o apelación.» `none`: value not determined.
    [L:1998:29 art. 42] «Se reputarán de cuantía indeterminada los recursos dirigidos a impugnar directamente las disposiciones generales» «se tendrá en cuenta el débito principal, pero no los recargos, las costas ni cualquier otra clase de responsabilidad, salvo que cualquiera de
    éstos fuera de importe superior a aquél» -/
def taxOrDebtValue (principal highestExtra : NatCents) : NatCents := if principal < highestExtra then highestExtra else principal

/-- Whether a single judge hears it in the abbreviated way. [L:1998:29 art. 78] «cuestiones de personal al servicio de las Administraciones Públicas, sobre extranjería y sobre inadmisión de peticiones de asilo político, asuntos de disciplina deportiva en materia de dopaje, así como todas
    aquellas cuya cuantía no supere los 30.000 euros» -/
def abbreviated (listedMatter : Bool) (value : Option NatCents) : Bool :=
  listedMatter || match value with
    | none => false
    | some v => decide (v ≤ euros 30000)

/-- What makes a judgment of a single judge open to appeal whatever its value.
    [L:1998:29 art. 81] «a) Las que declaren la inadmisibilidad del recurso en el caso de la letra a) del apartado anterior. b) Las dictadas en el procedimiento para la protección de los derechos fundamentales de la persona. c) Las que resuelvan litigios entre Administraciones públicas.
    d) Las que resuelvan impugnaciones indirectas de disposiciones generales. e) Las que, con independencia de la cuantía del procedimiento, sean susceptibles de extensión de efectos.» -/
inductive AlwaysAppealable where
  | inadmissible | fundamentalRights | betweenAdministrations | indirectAttackOnRegulation | extensible
  deriving DecidableEq, Repr

/-- [L:1998:29 art. 81] «serán susceptibles de recurso de apelación, salvo que se hubieran dictado en los asuntos siguientes: a) Aquellos cuya cuantía no exceda de 30.000 euros. b) Los relativos a materia electoral» -/
def appealable (value : Option NatCents) (electoral : Bool) (always : Option AlwaysAppealable) : Bool :=
  always.isSome || (!electoral && match value with
    | none => true
    | some v => decide (euros 30000 < v))

/-- A fine of 30,000 € confirmed by a single judge is final; one cent more is not. A case without a value can always be appealed. -/
theorem appeal_threshold : appealable (some (euros 30000)) false none = false ∧ appealable (some (euros 30000 + 1)) false none = true ∧ appealable none false none = true := by decide

/-- Small cases of the abbreviated way, by value alone, end with the first judgment. -/
theorem abbreviated_by_value_is_final (v : NatCents) (h : abbreviated false (some v) = true) : appealable (some v) false none = false := by
  have h1 : v ≤ euros 30000 := by simpa [abbreviated] using h
  have h2 : ¬ euros 30000 < v := Nat.not_lt.mpr h1
  simp [appealable, h2]

/-- Working days, without August, for the steps that decide the fate of a case.
    [L:1998:29 art. 45] «requerirá inmediatamente la subsanación de los mismos, señalando un plazo de diez días»
    [L:1998:29 art. 52] «para que se deduzca la demanda en el plazo de veinte días, salvo que concurra alguno de los supuestos del artículo 51» «No obstante, se admitirá el escrito de demanda, y producirá sus efectos legales, si se presentare dentro del día en que se notifique el auto.»
    [L:1998:29 art. 54] «para que la contesten en el plazo de veinte días»
    [L:1998:29 art. 85] «dentro de los quince días siguientes al de su notificación, mediante escrito razonado»
    [L:1998:29 art. 89] «se preparará ante la Sala de instancia en el plazo de treinta días» -/
inductive Step where
  | correction | claim | answer | appeal | cassationPreparation
  deriving DecidableEq, Repr

def Step.days : Step → Nat
  | .correction => 10
  | .claim | .answer => 20
  | .appeal => 15
  | .cassationPreparation => 30

def Step.lastDay (s : Step) (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified s.days

/-- Whether a writing filed after its time still counts, on the day on which the loss of the step is notified. [L:1998:29 art. 128] «No obstante, se admitirá el escrito que proceda, y producirá sus efectos legales, si se presentare dentro del día en que se notifique la resolución, salvo cuando se
    trate de plazos para preparar o interponer recursos.» -/
def lateFilingSaved (s : Step) : Bool :=
  match s with
  | .appeal | .cassationPreparation => false
  | _ => true

/-- Judgments of single judges in only instance reach the Supreme Court only for harmful doctrine. [L:1998:29 art. 86] «únicamente serán susceptibles de recurso las sentencias que contengan doctrina que se reputa gravemente dañosa para los intereses generales y sean susceptibles de extensión de
    efectos. 2. Se exceptúan de lo establecido en el apartado anterior las sentencias dictadas en el procedimiento para la protección del derecho fundamental de reunión y en los procesos contencioso-electorales.»
    `interest`: objective interest for the forming of case law. [L:1998:29 art. 88] «estime que el recurso presenta interés casacional objetivo para la formación de jurisprudencia» -/
def cassationOpen (bySingleJudgeInOnlyInstance harmfulDoctrine extensible assemblyOrElection : Bool) (interest : Finding) : Option Bool :=
  if assemblyOrElection || (bySingleJudgeInOnlyInstance && !(harmfulDoctrine && extensible)) then some false else interest.decide true false

/-- An appeal does not stop provisional enforcement. [L:1998:29 art. 84] «La interposición de un recurso de apelación no impedirá la ejecución provisional de la sentencia recurrida.» «No se acordará la ejecución provisional cuando la misma sea susceptible de producir situaciones irreversibles o
    perjuicios de imposible reparación.» -/
def provisionalEnforcement (irreversible securityOrderedAndMissing : Bool) : Bool := !irreversible && !securityOrderedAndMissing

/-! ## Interim measures -/

/-- Whether the court may order a measure. `lossOfPurpose`: enforcement would rob the action of its legitimate purpose; `graveHarm`: serious disturbance of general interests or of a third person, which only permits a refusal.
    [L:1998:29 art. 130] «Previa valoración circunstanciada de todos los intereses en conflicto, la medida cautelar podrá acordarse únicamente cuando la ejecución del acto o la aplicación de la disposición pudieran hacer perder su finalidad legítima al recurso. 2. La medida cautelar podrá
    denegarse cuando de ésta pudiera seguirse perturbación grave de los intereses generales o de tercero»
    [L:1998:29 art. 136] «En los supuestos de los artículos 29 y 30, la medida cautelar se adoptará salvo que se aprecie con evidencia que no se dan las situaciones previstas en dichos artículos o la medida ocasione una perturbación grave de los intereses generales o de tercero» In those exceptions the article only lifts the duty to order the measure: `.may`. -/
inductive Measure where
  | must | may | mustNot
  deriving DecidableEq, Repr

def interimMeasure (inactivityOrUnlawfulAction evidentlyNot : Bool) (lossOfPurpose graveHarm : Bool) : Measure :=
  if inactivityOrUnlawfulAction then (if evidentlyNot || graveHarm then .may else .must)
  else if lossOfPurpose then .may else .mustNot

/-- The rule turns round: an ordinary act is suspended only for a reason, an unlawful material action is stopped unless there is a reason against it. -/
theorem presumption_turns : interimMeasure false false false false = .mustNot ∧ interimMeasure true false false false = .must := ⟨rfl, rfl⟩

/-- When a request concerning a whole regulation must be made. [L:1998:29 art. 129] «Los interesados podrán solicitar en cualquier estado del proceso la adopción de cuantas medidas aseguren la efectividad de la sentencia. 2. Si se impugnare una disposición general, y se solicitare la suspensión de la
    vigencia de los preceptos impugnados, la petición deberá efectuarse en el escrito de interposición o en el de demanda.» -/
def requestInTime (againstRegulation inFirstWritingOrClaim : Bool) : Bool := !againstRegulation || inFirstWritingOrClaim

/-- Life of a measure. [L:1998:29 art. 132] «Las medidas cautelares estarán en vigor hasta que recaiga sentencia firme que ponga fin al procedimiento en el que se hayan acordado, o hasta que éste finalice por cualquiera de las causas previstas en esta Ley. No obstante, podrán ser modificadas o
    revocadas durante el curso del procedimiento si cambiaran las circunstancias»
    [L:1998:29 art. 133] «La medida cautelar acordada no se llevará a efecto hasta que la caución o garantía esté constituida y acreditada en autos» The harm of a measure that was lifted can be claimed «dentro del año siguiente a la fecha del alzamiento».
    [L:1998:29 art. 136] «habrá de pedir su ratificación al interponer el recurso, lo que habrá de hacerse inexcusablemente en el plazo de diez días a contar desde la notificación de la adopción de las medidas cautelares»
    [L:1998:29 art. 135] «sin oír a la parte contraria, en el plazo de dos días» is the time of the court in cases of special urgency. -/
def measureInForce (securityOrdered securityGiven finalJudgment revoked : Bool) : Bool := (!securityOrdered || securityGiven) && !finalJudgment && !revoked

/-! ## Judgment, costs, enforcement -/

/-- Whether a court may replace the choice of the administration. [L:1998:29 art. 71] «Los órganos jurisdiccionales no podrán determinar la forma en que han de quedar redactados los preceptos de una disposición general en sustitución de los que anularen ni podrán determinar el contenido
    discrecional de los actos anulados.»
    [L:1998:29 art. 70] «cualquier infracción del ordenamiento jurídico, incluso la desviación de poder» is enough to annul. -/
def courtMaySetContent (regulation discretionary : Bool) : Bool := !regulation && !discretionary

/-- Whom a judgment binds. [L:1998:29 art. 72] «La sentencia que declare la inadmisibilidad o desestimación del recurso contencioso-administrativo sólo producirá efectos entre las partes. 2. La anulación de una disposición o acto producirá efectos para todas las personas afectadas.» «La estimación de
    pretensiones de reconocimiento o restablecimiento de una situación jurídica individualizada sólo producirá efectos entre las partes. No obstante, tales efectos podrán extenderse a terceros en los términos previstos en los artículos 110 y 111.» -/
inductive Outcome where
  | dismissedOrInadmissible | annulled | individualRight
  deriving DecidableEq, Repr

def Outcome.bindsEverybodyAffected : Outcome → Bool
  | .annulled => true
  | _ => false

/-- Whether an old final act survives the annulment of the regulation on which it rests. [L:1998:29 art. 73] «no afectarán por sí mismas a la eficacia de las sentencias o actos administrativos firmes que lo hayan aplicado antes de que la anulación alcanzara efectos generales, salvo en el caso de que la
    anulación del precepto supusiera la exclusión o la reducción de las sanciones aún no ejecutadas completamente» -/
def finalActSurvives (sanctionNotFullyEnforced : Bool) : Bool := !sanctionNotFullyEnforced

/-- Whether somebody else may ask for the effects of a judgment. [L:1998:29 art. 110] «En materia tributaria, de personal al servicio de la Administración pública y de unidad de mercado» «a) Que los interesados se encuentren en idéntica situación jurídica que los favorecidos por el fallo. b) Que el
    juez o tribunal sentenciador fuera también competente, por razón del territorio, para conocer de sus pretensiones» «c) Que soliciten la extensión de los efectos de la sentencia en el plazo de un año desde la última notificación» «Si para el interesado se
    hubiere dictado resolución que, habiendo causado estado en vía administrativa, fuere consentida y firme» excludes it. -/
def extensionPossible (listedMatter identical sameCourt ownRefusalAccepted : Bool) (lastNotified asked : Date) : Bool :=
  listedMatter && identical && sameCourt && !ownRefusalAccepted && decide (asked ≤ lastNotified.addYears 1)

/-- Outcome for the party that is to bear costs. -/
inductive Result where
  | allRejected | partly
  deriving DecidableEq, Repr

inductive Costs where
  | onLoser | eachItsOwn
  deriving DecidableEq, Repr

/-- Costs of the first or only instance. [L:1998:29 art. 139] «impondrá las costas a la parte que haya visto rechazadas todas sus pretensiones, salvo que aprecie y así lo razone, que el caso presentaba serias dudas de hecho o de derecho. En los supuestos de estimación o desestimación parcial de las
    pretensiones, cada parte abonará las costas causadas a su instancia y las comunes por mitad, salvo que el órgano jurisdiccional, razonándolo debidamente, las imponga a una de ellas por haber sostenido su acción o interpuesto el recurso con mala fe o temeridad.» «En los recursos se impondrán las
    costas al recurrente si se desestima totalmente el recurso, salvo que el órgano jurisdiccional, razonándolo debidamente, aprecie la concurrencia de circunstancias que justifiquen su no imposición.» -/
def costs (r : Result) (seriousDoubts badFaith : Bool) : Costs :=
  match r with
  | .allRejected => if seriousDoubts then .eachItsOwn else .onLoser
  | .partly => if badFaith then .onLoser else .eachItsOwn

/-- Most that the loser pays to each party that won, in the first or only instance. [L:1998:29 art. 139] «una cantidad total que no exceda de la tercera parte de la cuantía del proceso, por cada uno de los favorecidos por esa condena; a estos solos efectos, las pretensiones de cuantía
    indeterminada se valorarán en 18.000 euros, salvo que, por razón de la complejidad del asunto, el tribunal disponga razonadamente otra cosa» «En los recursos, y sin perjuicio de lo previsto en el apartado anterior, la imposición de costas podrá ser a la totalidad, a una parte de
    éstas o hasta una cifra máxima.» -/
def costsCap (value : Option NatCents) : NatCents := value.getD (euros 18000) / 3

theorem cap_without_value : costsCap none = euros 6000 := by decide

/-- First day on which forced enforcement can be asked. `money`: a sum is owed. `own`: another time set in the judgment, not for money.
    [L:1998:29 art. 104] «Transcurridos dos meses a partir de la comunicación de la sentencia o el plazo fijado en ésta para el cumplimiento del fallo conforme al artículo 71.1.c), cualquiera de las partes y personas afectadas podrá instar su ejecución forzosa.»
    [L:1998:29 art. 106] «No obstante lo dispuesto en el artículo 104.2, transcurridos tres meses desde que la sentencia firme sea comunicada al órgano que deba cumplirla, se podrá instar la ejecución forzosa.» -/
def forcedEnforcementAfter (communicated : Date) (money : Bool) (own : Option Date) : Date :=
  if money then communicated.addMonths 3 else own.getD (communicated.addMonths 2)

/-- Interest on a sum: legal interest from the notification of the first judgment, on `days` days. The court may add two points after three months without payment and without diligence, only for the interest still to accrue: `raisedDays`, those of the
    `days` that follow its order. Rates in basis points a year, on 365 days.
    [L:1998:29 art. 106] «se añadirá el interés legal del dinero, calculado desde la fecha de notificación de la sentencia dictada en única o primera instancia» «podrá incrementar en dos puntos el interés legal a devengar, siempre que apreciase falta de diligencia en el cumplimiento» -/
def judgmentInterest (sum : NatCents) (legalRate : BasisPoints) (days raisedDays : Nat) : NatCents :=
  sum * (legalRate * days + 200 * min raisedDays days) / (10000 * 365)

theorem raised_interest_not_less (s r d k : Nat) : judgmentInterest s r d 0 ≤ judgmentInterest s r d k := by
  unfold judgmentInterest
  exact Nat.div_le_div_right (Nat.mul_le_mul_left s (by simp))

/-- Whether an act against a judgment is null. [L:1998:29 art. 103] «Serán nulos de pleno derecho los actos y disposiciones contrarios a los pronunciamientos de las sentencias, que se dicten con la finalidad de eludir su cumplimiento.» «declarará, a instancia de parte, la nulidad de los actos y
    disposiciones a que se refiere el apartado anterior, por los trámites previstos en los apartados 2 y 3 del artículo 109, salvo que careciese de competencia para ello conforme a lo dispuesto en esta Ley»
    [L:1998:29 art. 105] «No podrá suspenderse el cumplimiento ni declararse la inejecución total o parcial del fallo.» -/
def nullAgainstJudgment (contrary : Bool) (toEvade : Finding) : Option Bool := if contrary then toEvade.decide true false else some false

/-- Whether a building may be pulled down before third persons are secured. [L:1998:29 art. 108] «como condición previa a la demolición, y salvo que una situación de peligro inminente lo impidiera, la prestación de garantías suficientes para responder del pago de las indemnizaciones debidas a terceros
    de buena fe» -/
def demolitionMayBegin (securityGiven imminentDanger : Bool) : Bool := securityGiven || imminentDanger

/-! ## Proceedings for fundamental rights -/

/-- Working days of these proceedings: August counts, the days of the year end do not. -/
def rightsDay (p : Place) (d : Date) : Bool := p.adminDay d && !d.inYearEnd

/-- How the harm to the right came. -/
inductive RightsOccasion where
  /-- Notification, publication, the demand to stop a material action, or the end of the time to decide. -/
  | direct (day : Date)
  /-- Inactivity after a claim, an optional administrative appeal, or a material action without demand: twenty days must pass first. -/
  | waiting (day : Date)
  deriving DecidableEq, Repr

/-- [L:1998:29 art. 115] «El plazo para interponer este recurso será de diez días, que se computarán, según los casos, desde el día siguiente al de notificación del acto, publicación de la disposición impugnada, requerimiento para el cese de la vía de hecho, o transcurso del plazo fijado para la
    resolución, sin más trámites. Cuando la lesión del derecho fundamental tuviera su origen en la inactividad administrativa, o se hubiera interpuesto potestativamente un recurso administrativo, o, tratándose de una actuación en vía de hecho, no se hubiera formulado requerimiento, el plazo
    de diez días se iniciará transcurridos veinte días»
    [L:1998:29 art. 114] «siempre que tengan como finalidad la de restablecer o preservar los derechos o libertades por razón de los cuales el recurso hubiere sido formulado» -/
def RightsOccasion.lastDay (p : Place) : RightsOccasion → Date
  | .direct d => countDays (rightsDay p) 90 10 d
  | .waiting d => countDays (rightsDay p) 150 30 d

/-- The special way is fast in both senses: an act notified on 24 July 2026 must be attacked by 7 August, in the ordinary way by 26 October (the two months without August end on Saturday 24 October). -/
theorem rights_time_runs_in_august :
    RightsOccasion.lastDay .plain (.direct ⟨2026, 7, 24⟩) = ⟨2026, 8, 7⟩ ∧ Occasion.lastDay .plain (.express ⟨2026, 7, 24⟩) = ⟨2026, 10, 26⟩ := by decide

/-- What the special judgment needs. [L:1998:29 art. 121] «cualquier infracción del ordenamiento jurídico, incluso la desviación de poder, y como consecuencia de la misma vulneren un derecho de los susceptibles de amparo» «Contra las sentencias de los Juzgados de lo Contencioso-administrativo procederá siempre la
    apelación en un solo efecto.» -/
def rightsClaimSucceeds (unlawful harmsProtectedRight : Bool) : Bool := unlawful && harmsProtectedRight

/-- Mere illegality is not enough here; it must go the ordinary way. -/
theorem mere_illegality_not_enough : rightsClaimSucceeds true false = false := rfl

/-- Hours to attack the ban of an assembly. [L:1998:29 art. 122] «El recurso se interpondrá dentro de las cuarenta y ocho horas siguientes a la notificación de la prohibición o modificación» «La decisión que se adopte únicamente podrá mantener o revocar la prohibición o las modificaciones propuestas.» -/
def assemblyBanHours : Nat := 48

end SpanishLaw.Public.AdministrativeCourts
