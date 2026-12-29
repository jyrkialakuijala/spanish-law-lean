import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Common administrative procedure: persons, time limits, silence, notification, stages

Who takes part and by which means, how long the administration has, what its silence means, when a notification counts, and the time
limits of each stage. Validity, nullity and enforcement of acts are in `Public/AdministrativeActs.lean`, appeals in
`Public/AdministrativeReview.lean`, sanctions in `Public/SanctioningProcedure.lean`.

COVERS L:2015:39 2, 4-5, 14, 21-25, 29-33
COVERS L:2015:39 40-46, 54-56, 58-62, 66, 68-70, 72-84, 86-88, 93-96
COVERS L:2015:39 da-1
LEFT OUT L:2015:39 2: the parts of the law that bind private entities of the public sector and universities; an input
LEFT OUT L:2015:39 5: registers of powers of attorney and authorised representatives of paragraphs 5 and 7
LEFT OUT L:2015:39 21: publication of the lists of procedures and the personal liability of officials
LEFT OUT L:2015:39 22: how the stop for a correction relates to the ten days of art. 68
LEFT OUT L:2015:39 24: the certificate of silence, only one of the means of proof
LEFT OUT L:2015:39 29: time limits bind both sides; what a breach costs is in `Public/AdministrativeActs.lean`
LEFT OUT L:2015:39 31: organisation of the register offices
LEFT OUT L:2015:39 45, 46: joint publication and the short notice that protects rights; no rule on validity
LEFT OUT L:2015:39 54, 55, 58, 59, 60, 61: kinds of initiation and preliminary enquiries; no sum, no time limit, no validity
LEFT OUT L:2015:39 62: leniency is in `Public/SanctioningProcedure.lean`; form of a report by a citizen
LEFT OUT L:2015:39 66: contents and form of an application; what is missing is an input of `correction`
LEFT OUT L:2015:39 70, 72, 74, 75, 76, 78: the file, arguments at any time before the hearing, joined steps, incidental questions, conduct of the instruction
LEFT OUT L:2015:39 77: probative value of official documents and the burden of proof in discrimination
LEFT OUT L:2015:39 79: request of reports
LEFT OUT L:2015:39 81: reports in liability cases are in `Public/PublicLiability.lean`
LEFT OUT L:2015:39 80: liability of the official who delays a report
LEFT OUT L:2015:39 83: other forms of participation
LEFT OUT L:2015:39 88: contents of the decision; the ban on a worse outcome is in `Public/AdministrativeReview.lean`
-/

namespace SpanishLaw.Public.AdministrativeProcedure

open SpanishLaw.Core

/-! ## Which law governs -/

/-- Matters with a law of their own, for which this law only fills gaps.
    [L:2015:39 art. da-1] «Las siguientes actuaciones y procedimientos se regirán por su normativa específica y supletoriamente por lo dispuesto en esta
    Ley: a) Las actuaciones y procedimientos de aplicación de los tributos en materia tributaria y aduanera, así como su revisión en vía
    administrativa.» «gestión, inspección, liquidación, recaudación, impugnación y revisión en materia de Seguridad Social y Desempleo»
    «procedimientos sancionadores en materia tributaria y aduanera, en el orden social, en materia de tráfico y seguridad vial y en materia de
    extranjería» «en materia de extranjería y asilo» -/
inductive Field where
  | ordinary | tax | socialSecurity | socialSanctions | trafficSanctions | foreigners
  deriving DecidableEq, Repr

/-- The answer of this law, `none` where the special rules must be read first.
    [L:2015:39 art. da-1] «Los procedimientos administrativos regulados en leyes especiales por razón de la materia que no exijan alguno de los trámites
    previstos en esta Ley o regulen trámites adicionales o distintos se regirán, respecto a éstos, por lo dispuesto en dichas leyes
    especiales.» `specialRule`: a special law of the matter regulates the same step. -/
def Field.answer {α : Type} (f : Field) (specialRule : Bool) (a : α) : Option α :=
  if f = .ordinary ∧ specialRule = false then some a else none

/-! ## Persons and means -/

/-- How somebody stands towards a procedure. -/
inductive Standing where
  /-- Started it as holder of a right or legitimate interest. -/
  | promoter
  /-- Holds a right that the decision may affect. -/
  | rightAffected
  /-- Has only a legitimate interest that the decision may affect. -/
  | interestAffected
  /-- Only reported a fact, or only answered in the public information. -/
  | informant
  deriving DecidableEq, Repr

/-- Whether the person is an interested party (*interesado*). `appeared`: came forward before the final decision.
    [L:2015:39 art. 4] «Los que, sin haber iniciado el procedimiento, tengan derechos que puedan resultar afectados por la decisión que en el mismo se
    adopte.» «Aquellos cuyos intereses legítimos, individuales o colectivos, puedan resultar afectados por la resolución y se personen en el
    procedimiento en tanto no haya recaído resolución definitiva.»
    [L:2015:39 art. 62] «La presentación de una denuncia no confiere, por sí sola, la condición de interesado en el procedimiento.»
    [L:2015:39 art. 83] «La comparecencia en el trámite de información pública no otorga, por sí misma, la condición de interesado. No
    obstante, quienes presenten alegaciones u observaciones en este trámite tienen derecho a obtener de la Administración una respuesta razonada» -/
def Standing.isParty (s : Standing) (appeared : Bool) : Bool :=
  match s with
  | .promoter | .rightAffected => true
  | .interestAffected => appeared
  | .informant => false

/-- A right makes a party without any step of the holder; an interest does not. -/
theorem right_needs_no_appearance : Standing.isParty .rightAffected false = true ∧ Standing.isParty .interestAffected false = false := ⟨rfl, rfl⟩

/-- What is done in the name of another. -/
inductive Step where
  | application | responsibleDeclaration | appeal | withdrawal | waiver | mereProcessing
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 5] «Para formular solicitudes, presentar declaraciones responsables o comunicaciones, interponer recursos, desistir de acciones y renunciar
    a derechos en nombre de otra persona, deberá acreditarse la representación. Para los actos y gestiones de mero trámite se presumirá
    aquella representación.» -/
def Step.powerMustBeProved : Step → Bool
  | .mereProcessing => false
  | _ => true

/-- Whether the act of a representative stands. `proved`, `curedInTime`: within the time given, ten days or more.
    [L:2015:39 art. 5] «La falta o insuficiente acreditación de la representación no impedirá que se tenga por realizado el acto de que se trate, siempre
    que se aporte aquélla o se subsane el defecto dentro del plazo de diez días que deberá conceder al efecto el órgano administrativo, o
    de un plazo superior cuando las circunstancias del caso así lo requieran.» -/
def representedActStands (s : Step) (proved curedInTime : Bool) : Bool := !s.powerMustBeProved || proved || curedInTime

/-- Who deals with the administration. -/
inductive Person where
  | natural
  | legalPerson
  | entityWithoutPersonality
  /-- A profession with compulsory membership of a college; `inProfession`: the step belongs to its exercise. -/
  | collegiateProfessional (inProfession : Bool)
  /-- Represents somebody else; `principalObliged`: that person must use electronic means. -/
  | representative (principalObliged : Bool)
  /-- `asEmployee`: the step concerns the status of public employee. -/
  | publicEmployee (asEmployee : Bool)
  /-- A group of natural persons on which a regulation puts the duty for this procedure. -/
  | groupObligedByRegulation
  deriving DecidableEq, Repr

/-- Whether electronic means are compulsory.
    [L:2015:39 art. 14] «Las personas físicas podrán elegir en todo momento si se comunican con las Administraciones Públicas para el ejercicio de sus derechos y
    obligaciones a través de medios electrónicos o no, salvo que estén obligadas a relacionarse a través de medios electrónicos con las
    Administraciones Públicas.» «a) Las personas jurídicas. b) Las entidades sin personalidad jurídica. c) Quienes ejerzan una actividad
    profesional para la que se requiera colegiación obligatoria, para los trámites y actuaciones que realicen con las Administraciones
    Públicas en ejercicio de dicha actividad profesional.» «d) Quienes representen a un interesado que esté obligado a relacionarse
    electrónicamente con la Administración. e) Los empleados de las Administraciones Públicas para los trámites y actuaciones que realicen con
    ellas por razón de su condición de empleado público» «Reglamentariamente, las Administraciones podrán establecer la obligación de
    relacionarse con ellas a través de medios electrónicos para determinados procedimientos y para ciertos colectivos de personas físicas» -/
def Person.mustUseElectronicMeans : Person → Bool
  | .natural => false
  | .legalPerson | .entityWithoutPersonality | .groupObligedByRegulation => true
  | .collegiateProfessional p => p
  | .representative o => o
  | .publicEmployee e => e

/-- Day on which an application counts as filed. `inPerson`: on paper at a counter; `correctedOn`: filed again electronically.
    [L:2015:39 art. 68] «Si alguno de los sujetos a los que hace referencia el artículo 14.2 y 14.3 presenta su solicitud presencialmente, las Administraciones
    Públicas requerirán al interesado para que la subsane a través de su presentación electrónica. A estos efectos, se considerará como
    fecha de presentación de la solicitud aquella en la que haya sido realizada la subsanación.» -/
def applicationDate (p : Person) (inPerson : Bool) (filed : Date) (correctedOn : Option Date) : Option Date :=
  if p.mustUseElectronicMeans && inPerson then correctedOn else some filed

/-- A company that hands in a paper application on the last day has filed nothing in time: only the electronic one counts. -/
theorem paper_filing_does_not_save_a_company (filed corrected : Date) :
    applicationDate .legalPerson true filed (some corrected) = some corrected ∧
    applicationDate .natural true filed (some corrected) = some filed ∧
    applicationDate .legalPerson true filed none = none := ⟨rfl, rfl, rfl⟩

/-! ## The time the administration has -/

/-- How a procedure began. -/
inductive Start where
  | exOfficio (agreed : Date)
  | onRequest (enteredCompetentRegister : Date)
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 21] «a) En los procedimientos iniciados de oficio, desde la fecha del acuerdo de iniciación. b) En los iniciados a solicitud del
    interesado, desde la fecha en que la solicitud haya tenido entrada en el registro electrónico de la Administración u Organismo competente
    para su tramitación.» So an application filed elsewhere starts the time only when it arrives. -/
def Start.day : Start → Date
  | .exOfficio d => d
  | .onRequest d => d

/-- What sets the longest duration. -/
inductive LengthRule where
  | silent
  | regulation (months : Nat)
  /-- A norm with rank of law, or of the European Union. -/
  | statute (months : Nat)
  deriving DecidableEq, Repr

/-- Longest duration in months, notification included; `none`: a regulation gives more than it may, and the law does not say what then holds.
    [L:2015:39 art. 21] «El plazo máximo en el que debe notificarse la resolución expresa será el fijado por la norma reguladora del correspondiente
    procedimiento. Este plazo no podrá exceder de seis meses salvo que una norma con rango de Ley establezca uno mayor o así venga previsto en
    el Derecho de la Unión Europea.» «Cuando las normas reguladoras de los procedimientos no fijen el plazo máximo, éste será de tres meses.» -/
def LengthRule.months : LengthRule → Option Nat
  | .silent => some 3
  | .regulation m => if m ≤ 6 then some m else none
  | .statute m => some m

/-- Beyond six months only a statute or European law carries. -/
theorem more_than_six_months_needs_a_statute (r : LengthRule) (m : Nat) (h : r.months = some m) (k : 6 < m) : r = .statute m := by
  cases r <;> simp [LengthRule.months] at h <;> try omega
  subst h; rfl

/-- Why the time stops. [L:2015:39 art. 22] «se podrá suspender en los siguientes casos» «se suspenderá en los siguientes casos» -/
inductive Suspension where
  /-- [L:2015:39 art. 22] «Cuando deba requerirse a cualquier interesado para la subsanación de deficiencias o la aportación de documentos» -/
  | correction
  /-- [L:2015:39 art. 22] «Cuando deba obtenerse un pronunciamiento previo y preceptivo de un órgano de la Unión Europea» -/
  | unionBody
  /-- [L:2015:39 art. 22] «Cuando exista un procedimiento no finalizado en el ámbito de la Unión Europea que condicione directamente el contenido» -/
  | unionProcedure
  /-- [L:2015:39 art. 22] «Cuando se soliciten informes preceptivos» -/
  | compulsoryReport
  /-- [L:2015:39 art. 22] «Cuando deban realizarse pruebas técnicas o análisis contradictorios o dirimentes propuestos por los interesados» -/
  | technicalTests
  /-- [L:2015:39 art. 22] «Cuando se inicien negociaciones con vistas a la conclusión de un pacto o convenio» -/
  | negotiation
  /-- [L:2015:39 art. 22] «Cuando para la resolución del procedimiento sea indispensable la obtención de un previo pronunciamiento por parte de un órgano
      jurisdiccional» -/
  | courtRuling
  /-- [L:2015:39 art. 22] «Cuando una Administración Pública requiera a otra para que anule o revise un acto que entienda que es ilegal» -/
  | requestToOtherAdministration
  /-- [L:2015:39 art. 22] «Cuando el órgano competente para resolver decida realizar alguna actuación complementaria» -/
  | complementaryAct
  /-- [L:2015:39 art. 22] «Cuando los interesados promuevan la recusación en cualquier momento de la tramitación de un procedimiento» -/
  | challengeOfOfficial
  deriving DecidableEq, Repr

/-- Whether the time stops by law, without a decision of the administration. [L:2015:39 art. 22] «El transcurso del plazo máximo legal para resolver un
    procedimiento y notificar la resolución se suspenderá en los siguientes casos» -/
def Suspension.byLaw : Suspension → Bool
  | .requestToOtherAdministration | .complementaryAct | .challengeOfOfficial => true
  | _ => false

/-- Last day of the stop; `none`: it lasts until the event. [L:2015:39 art. 22] «Este plazo de suspensión no podrá exceder en ningún caso de tres meses. En
    caso de no recibirse el informe en el plazo indicado, proseguirá el procedimiento.»
    [L:2015:39 art. 87] «Las actuaciones complementarias deberán practicarse en un plazo no superior a quince días.» «El plazo para resolver el
    procedimiento quedará suspendido hasta la terminación de las actuaciones complementarias.» For the latter the fifteen days are a duty, not
    an end of the stop. A stop for a correction ends when the party does what was asked or, failing that, when the time given for it is over. -/
def Suspension.latestEnd (s : Suspension) (from_ : Date) : Option Date :=
  match s with
  | .compulsoryReport => some (from_.addMonths 3)
  | _ => none

/-- Last day for the notification of the decision. `stopped`: calendar days of all suspensions, overlapping ones counted once; `extension`: calendar days
    added by art. 23. Reading adopted: a last day that is no working day moves, by art. 30, for the administration too.
    [L:2015:39 art. 25] «En los supuestos en los que el procedimiento se hubiera paralizado por causa imputable al interesado, se interrumpirá el cómputo del plazo para
    resolver y notificar la resolución.» Reading adopted: the days of that standstill belong to `stopped`; the time does not begin anew. -/
def lastDayToNotify (p : Place) (s : Start) (months stopped extension : Nat) : Date :=
  rollForward p.adminDay searchDays ((s.day.addMonths months).addDays (stopped + extension : Nat))

/-- Whether an extension for lack of means is lawful, `months` being the time of the procedure.
    [L:2015:39 art. 23] «Excepcionalmente, cuando se hayan agotado los medios personales y materiales disponibles a los que se refiere el apartado 5 del
    artículo 21, el órgano competente para resolver» «podrá acordar de manera motivada la ampliación del plazo máximo de resolución y
    notificación, no pudiendo ser éste superior al establecido para la tramitación del procedimiento.»
    Reading adopted: the added time is what may not exceed the ordinary time, for with the other reading nothing could be added. -/
def mayExtendMaximum (meansExhausted reasoned : Bool) (months added : Nat) : Prop :=
  meansExhausted = true ∧ reasoned = true ∧ added ≤ months

instance (a b : Bool) (m n : Nat) : Decidable (mayExtendMaximum a b m n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- With the extension no procedure may last more than twice its time. -/
theorem extended_at_most_double (a b : Bool) (m n : Nat) (h : mayExtendMaximum a b m n) : m + n ≤ 2 * m := by
  have := h.2.2; omega

/-! ## Silence -/

/-- What an application is about, as far as silence depends on it. [L:2015:39 art. 24] «El silencio tendrá efecto desestimatorio en los procedimientos relativos al
    ejercicio del derecho de petición, a que se refiere el artículo 29 de la Constitución, aquellos cuya estimación tuviera como consecuencia
    que se transfirieran al solicitante o a terceros facultades relativas al dominio público o al servicio público, impliquen el ejercicio de
    actividades que puedan dañar el medio ambiente y en los procedimientos de responsabilidad patrimonial de las Administraciones Públicas.» -/
inductive Matter where
  | other | petition | publicDomainOrService | environmentalHarm | publicLiability
  deriving DecidableEq, Repr

inductive Silence where
  | granted
  | refused
  /-- The procedure lapses (*caducidad*) and the file is closed. -/
  | lapsed
  deriving DecidableEq, Repr

/-- An application, a challenge, or a review asked for by the person concerned. -/
inductive Request where
  | application (m : Matter)
  /-- An appeal, or another challenge of an act or regulation, against an express act. -/
  | challengeOfExpressAct
  /-- A hierarchical appeal (*alzada*) against a refusal by silence of an application about `m`. -/
  | hierarchicalAppealAgainstSilence (m : Matter)
  /-- Any other challenge against a refusal by silence, as the optional appeal (*reposición*). -/
  | otherChallengeAgainstSilence
  | reviewOfNullAct
  deriving DecidableEq, Repr

/-- What the person may take the silence to mean when the last day has passed. `contraryLaw`: a norm with rank of law, of the Union or of international law
    says that silence refuses. For access to an activity that law must rest on overriding reasons of general interest, which is not checked here.
    [L:2015:39 art. 24] «el vencimiento del plazo máximo sin haberse notificado resolución expresa, legitima al interesado o interesados para entenderla estimada
    por silencio administrativo, excepto en los supuestos en los que una norma con rango de ley o una norma de Derecho de la Unión Europea o de
    Derecho internacional aplicable en España establezcan lo contrario.» «El sentido del silencio también será desestimatorio en los
    procedimientos de impugnación de actos y disposiciones y en los de revisión de oficio iniciados a solicitud de los interesados. No obstante,
    cuando el recurso de alzada se haya interpuesto contra la desestimación por silencio administrativo de una solicitud por el transcurso del
    plazo, se entenderá estimado el mismo si, llegado el plazo de resolución, el órgano administrativo competente no dictase y notificase
    resolución expresa, siempre que no se refiera a las materias enumeradas en el párrafo anterior de este apartado.» -/
def Request.silence (r : Request) (contraryLaw : Bool) : Silence :=
  match r with
  | .application m => if contraryLaw || m != .other then .refused else .granted
  | .challengeOfExpressAct | .otherChallengeAgainstSilence | .reviewOfNullAct => .refused
  | .hierarchicalAppealAgainstSilence m => if m == .other then .granted else .refused

/-- Two silences make a grant: where a special law makes the first one a refusal, the silence on the hierarchical appeal grants. -/
theorem second_silence_grants :
    Request.silence (.application .other) true = .refused ∧
    Request.silence (.hierarchicalAppealAgainstSilence .other) true = .granted := ⟨rfl, rfl⟩

/-- In the listed matters no number of silences grants anything. -/
theorem listed_matters_never_granted (m : Matter) (c : Bool) (h : m ≠ .other) :
    Request.silence (.application m) c = .refused ∧ Request.silence (.hierarchicalAppealAgainstSilence m) c = .refused := by
  cases m <;> cases c <;> first | exact absurd rfl h | exact ⟨rfl, rfl⟩

/-- Procedures that the administration began itself. -/
inductive ExOfficio where
  /-- It may recognise rights or favourable situations. -/
  | favourable
  /-- Sanctions, or another intervention with unfavourable effects. -/
  | burdensome
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 25] «En el caso de procedimientos de los que pudiera derivarse el reconocimiento o, en su caso, la constitución de derechos u otras
    situaciones jurídicas favorables, los interesados que hubieren comparecido podrán entender desestimadas sus pretensiones por silencio
    administrativo.» «En los procedimientos en que la Administración ejercite potestades sancionadoras o, en general, de intervención,
    susceptibles de producir efectos desfavorables o de gravamen, se producirá la caducidad. En estos casos, la resolución que declare la
    caducidad ordenará el archivo de las actuaciones» -/
def ExOfficio.silence : ExOfficio → Silence
  | .favourable => .refused
  | .burdensome => .lapsed

/-- What the administration began never ends in a grant by silence. -/
theorem no_grant_ex_officio (e : ExOfficio) : e.silence ≠ .granted := by cases e <;> decide

/-- Whether an express decision after the last day is lawful. `confirms`: it confirms the grant.
    [L:2015:39 art. 24] «En los casos de estimación por silencio administrativo, la resolución expresa posterior a la producción del acto sólo podrá dictarse de ser
    confirmatoria del mismo.» «En los casos de desestimación por silencio administrativo, la resolución expresa posterior al vencimiento del plazo
    se adoptará por la Administración sin vinculación alguna al sentido del silencio.»
    After a lapse only the lapse can be declared. -/
def lateDecisionLawful (s : Silence) (confirms : Bool) : Bool :=
  match s with
  | .granted => confirms
  | .refused => true
  | .lapsed => false

/-- A late refusal after a grant by silence is unlawful, after a refusal by silence it is not. -/
theorem late_refusal : lateDecisionLawful (Request.silence (.application .other) false) false = false ∧
    lateDecisionLawful (Request.silence (.application .petition) false) false = true := ⟨rfl, rfl⟩

/-- An application with entry on 2 March 2026 and no rule on the time: the last day is 2 June 2026. -/
theorem three_months_case : LengthRule.months .silent = some 3 ∧ lastDayToNotify .plain (.onRequest ⟨2026, 3, 2⟩) 3 0 0 = ⟨2026, 6, 2⟩ := by decide

/-! ## Counting and extension -/

/-- A time limit in hours is one of at most a day. [L:2015:39 art. 30] «no podrán tener una duración superior a veinticuatro horas, en cuyo caso se expresarán en días»
    «Salvo que por Ley o en el Derecho de la Unión Europea se disponga otro cómputo, cuando los plazos se señalen por horas, se entiende que éstas
    son hábiles.» Days, months and years are counted by `Core.adminDaysExpiry` and `Core.adminExpiry`. -/
def hourLimitValid (hours : Nat) : Bool := decide (hours ≤ 24)

/-- A day is a holiday if it is one at either place. [L:2015:39 art. 30] «Cuando un día fuese hábil en el municipio o Comunidad Autónoma en que residiese el
    interesado, e inhábil en la sede del órgano administrativo, o a la inversa, se considerará inhábil en todo caso.» -/
def bothPlaces (person office : Place) : Place := ⟨fun d => person.localHoliday d || office.localHoliday d⟩

theorem working_day_at_both (a b : Place) (d : Date) : (bothPlaces a b).adminDay d = (a.adminDay d && b.adminDay d) := by
  simp only [Place.adminDay, bothPlaces]
  cases d.isWeekend <;> cases d.isNationalHoliday <;> cases a.localHoliday d <;> cases b.localHoliday d <;> rfl

/-- The day on which a document counts as presented by a party, in a time limit of working days. `register`: the calendar of the electronic register, which alone counts.
    [L:2015:39 art. 31] «Permitirá la presentación de documentos todos los días del año durante las veinticuatro horas.» «la presentación en un día inhábil se
    entenderá realizada en la primera hora del primer día hábil siguiente salvo que una norma permita expresamente la recepción en día inhábil.»
    «Este será el único calendario de días inhábiles que se aplicará a efectos del cómputo de plazos en los registros electrónicos, sin que
    resulte de aplicación a los mismos lo dispuesto en el artículo 30.6.» -/
def presentedOn (register : Place) (sent : Date) : Date := rollForward register.adminDay searchDays sent

/-- Ten days notified on Friday 9 January 2026 end on Friday 23 January; what is sent on Saturday 24 counts for Monday 26 and is late. -/
theorem sent_on_saturday : adminDaysExpiry .plain ⟨2026, 1, 9⟩ 10 = ⟨2026, 1, 23⟩ ∧ presentedOn .plain ⟨2026, 1, 24⟩ = ⟨2026, 1, 26⟩ := by decide

/-- Whether an extension of `days` by `added` days in one procedure, asked for and decided on the given days, is lawful. `barred`: a provision forbids it.
    [L:2015:39 art. 32] «La Administración, salvo precepto en contrario, podrá conceder de oficio o a petición de los interesados, una ampliación de los plazos
    establecidos, que no exceda de la mitad de los mismos, si las circunstancias lo aconsejan y con ello no se perjudican derechos de tercero.»
    «Tanto la petición de los interesados como la decisión sobre la ampliación deberán producirse, en todo caso, antes del vencimiento del plazo de
    que se trate. En ningún caso podrá ser objeto de ampliación un plazo ya vencido. Los acuerdos sobre ampliación de plazos o sobre su denegación no
    serán susceptibles de recurso, sin perjuicio del procedente contra la resolución que ponga fin al procedimiento.» -/
def mayExtend (barred harmsThirdParty : Bool) (days added : Nat) (asked decided expiry : Date) : Prop :=
  barred = false ∧ harmsThirdParty = false ∧ 2 * added ≤ days ∧ asked ≤ expiry ∧ decided ≤ expiry

instance (a b : Bool) (m n : Nat) (x y z : Date) : Decidable (mayExtend a b m n x y z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A request in time is worth nothing if the answer comes after the last day. -/
theorem late_answer_defeats_timely_request (a b : Bool) (m n : Nat) (x y z : Date) (h : ¬ y ≤ z) : ¬ mayExtend a b m n x y z :=
  fun k => h k.2.2.2.2

/-- Whether the longest extension must be given. [L:2015:39 art. 32] «La ampliación de los plazos por el tiempo máximo permitido se aplicará en todo caso a los procedimientos
    tramitados por las misiones diplomáticas y oficinas consulares, así como a aquellos que, sustanciándose en el interior, exijan cumplimentar algún trámite en
    el extranjero o en los que intervengan interesados residentes fuera de España.» -/
def longestExtensionDue (consular stepAbroad partyLivesAbroad : Bool) : Bool := consular || stepAbroad || partyLivesAbroad

/-- Days of a time limit when that extension applies: ten become fifteen. Reading adopted: half a day is not added. -/
def daysWithForeignElement (due : Bool) (days : Nat) : Nat := if due then days + days / 2 else days

theorem ten_days_become_fifteen_abroad : daysWithForeignElement (longestExtensionDue false false true) 10 = 15 ∧ daysWithForeignElement (longestExtensionDue false false false) 10 = 10 := by decide

/-- Why the time limits of everybody may be extended; the limit of one half is not repeated here. -/
inductive Breakdown where
  /-- `published`: both the failure and the extension are on the electronic site.
      [L:2015:39 art. 32] «Cuando una incidencia técnica haya imposibilitado el funcionamiento ordinario del sistema o aplicación que corresponda, y hasta que se solucione el
      problema, la Administración podrá determinar una ampliación de los plazos no vencidos, debiendo publicar en la sede electrónica tanto la incidencia
      técnica acontecida como la ampliación concreta del plazo no vencido.» -/
  | technicalFailure (published : Bool)
  /-- [L:2015:39 art. 32] «Cuando como consecuencia de un ciberincidente se hayan visto gravemente afectados los servicios y sistemas» «la Administración podrá acordar la
      ampliación general de plazos de los procedimientos administrativos» -/
  | cyberAttack
  deriving DecidableEq, Repr

/-- Whether a general extension reaches a time limit. `expired`: it had run out when the extension was decided. For a cyber incident the article is silent on expired
    limits; reading adopted: [L:2015:39 art. 32] «En ningún caso podrá ser objeto de ampliación un plazo ya vencido» holds there too. -/
def Breakdown.extends (b : Breakdown) (expired : Bool) : Bool :=
  !expired && match b with
    | .technicalFailure p => p
    | .cyberAttack => true

/-- What a time limit is for. -/
inductive LimitFor where
  | application | appeal | otherStep
  deriving DecidableEq, Repr

/-- A time limit in working days when the procedure is urgent. Reading adopted: half of an odd number is rounded up, on which the article is silent.
    [L:2015:39 art. 33] «se reducirán a la mitad los plazos establecidos para el procedimiento ordinario, salvo los relativos a la presentación de solicitudes y
    recursos» «No cabrá recurso alguno contra el acuerdo que declare la aplicación de la tramitación de urgencia al procedimiento, sin perjuicio
    del procedente contra la resolución que ponga fin al procedimiento.» -/
def urgentDays (l : LimitFor) (days : Nat) : Nat :=
  match l with
  | .otherStep => (days + 1) / 2
  | _ => days

theorem urgency_never_lengthens (l : LimitFor) (n : Nat) : urgentDays l n ≤ n := by
  cases l <;> simp only [urgentDays] <;> omega

/-! ## Notification -/

/-- Last day on which a notification must be sent off. [L:2015:39 art. 40] «Toda notificación deberá ser cursada dentro del plazo de diez días a partir de la fecha en que el
    acto haya sido dictado» -/
def dispatchBy (p : Place) (decided : Date) : Date := adminDaysExpiry p decided 10

/-- What a notification contains besides the text of the act. -/
structure Notice where
  fullText : Bool
  /-- Whether the act ends the administrative stage. -/
  saysIfFinal : Bool
  namesAppeals : Bool
  namesBody : Bool
  namesTimeLimit : Bool
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 40] «deberá contener el texto íntegro de la resolución, con indicación de si pone fin o no a la vía administrativa, la expresión de los recursos que
    procedan, en su caso, en vía administrativa y judicial, el órgano ante el que hubieran de presentarse y el plazo para interponerlos, sin
    perjuicio de que los interesados puedan ejercitar, en su caso, cualquier otro que estimen procedente» -/
def Notice.complete (n : Notice) : Bool := n.fullText && n.saysIfFinal && n.namesAppeals && n.namesBody && n.namesTimeLimit

/-- Day from which the notification has effect. `delivered`: the day of delivery or access; `acted`: the day on which the person showed knowledge of the contents or appealed.
    [L:2015:39 art. 40] «Las notificaciones que, conteniendo el texto íntegro del acto, omitiesen alguno de los demás requisitos previstos en el apartado anterior, surtirán
    efecto a partir de la fecha en que el interesado realice actuaciones que supongan el conocimiento del contenido y alcance de la resolución o
    acto objeto de la notificación, o interponga cualquier recurso que proceda.» Without the full text the article cures nothing. -/
def Notice.effect (n : Notice) (delivered : Date) (acted : Option Date) : Option Date :=
  if n.complete then some delivered else if n.fullText then acted else none

/-- A notice that leaves out the appeals starts no time limit as long as the person does nothing. -/
theorem defective_notice_starts_nothing (n : Notice) (d : Date) (h : n.complete = false) : n.effect d none = none := by
  simp [Notice.effect, h]

/-- How the notification is practised. -/
inductive Channel where
  | electronic (available : Date) (accessed : Option Date)
  | paper (firstAttempt : Date) (delivered : Option Date)
  deriving DecidableEq, Repr

/-- Whether the notification may or must go by electronic means. `chosen`: a person who is not obliged asked for it. `cannotConvert`: enclosures that cannot be made electronic.
    `cheque`: means of payment for the addressee. `askedAtCounter`, `directDelivery`: the two cases in which paper is allowed for everybody.
    [L:2015:39 art. 41] «Las notificaciones se practicarán preferentemente por medios electrónicos y, en todo caso, cuando el interesado resulte obligado a recibirlas por
    esta vía. No obstante lo anterior, las Administraciones podrán practicar las notificaciones por medios no electrónicos en los siguientes
    supuestos» «Cuando la notificación se realice con ocasión de la comparecencia espontánea del interesado o su representante en las oficinas de asistencia en
    materia de registro y solicite la comunicación o notificación personal en ese momento.» «Cuando para asegurar la eficacia de la actuación administrativa
    resulte necesario practicar la notificación por entrega directa de un empleado público de la Administración notificante.» «En ningún caso se efectuarán por medios electrónicos las siguientes notificaciones: a) Aquellas en las que el acto a notificar
    vaya acompañado de elementos que no sean susceptibles de conversión en formato electrónico. b) Las que contengan medios de pago a favor
    de los obligados, tales como cheques.»
    [L:2015:39 art. 41] «Los interesados que no estén obligados a recibir notificaciones electrónicas, podrán decidir y comunicar en cualquier momento a la Administración
    Pública» «que las notificaciones sucesivas se practiquen o dejen de practicarse por medios electrónicos» -/
def electronicRequired (p : Person) (chosen cannotConvert cheque askedAtCounter directDelivery : Bool) : Bool :=
  !cannotConvert && !cheque && !askedAtCounter && !directDelivery && (p.mustUseElectronicMeans || chosen)

/-- Last day on which access still counts as access. [L:2015:39 art. 43] «Cuando la notificación por medios electrónicos sea de carácter obligatorio, o haya sido
    expresamente elegida por el interesado, se entenderá rechazada cuando hayan transcurrido diez días naturales desde la puesta a disposición de la
    notificación sin que se acceda a su contenido.» Reading adopted: calendar days, the last of them not moved by a holiday. -/
def accessUntil (available : Date) : Date := available.addDays 10

/-- The day on which an electronic notification took place or is taken as refused, seen from `today`; `none`: not yet. `binding`: compulsory or chosen.
    [L:2015:39 art. 43] «Las notificaciones por medios electrónicos se entenderán practicadas en el momento en que se produzca el acceso a su contenido.»
    [L:2015:39 art. 41] «Cuando el interesado o su representante rechace la notificación de una actuación administrativa, se hará constar en el expediente» «dando
    por efectuado el trámite y siguiéndose el procedimiento»
    Reading adopted: a refusal by lapse of time falls on the tenth day; the article does not name the day. -/
def electronicDay (binding : Bool) (available : Date) (accessed : Option Date) (today : Date) : Option Date :=
  match accessed with
  | some a => if binding = true ∧ ¬ a ≤ accessUntil available then some (accessUntil available) else some a
  | none => if binding = true ∧ accessUntil available < today then some (accessUntil available) else none

/-- Who never opens a compulsory notification is notified all the same; who may choose paper is not. -/
theorem ignoring_does_not_help (a t : Date) (h : accessUntil a < t) :
    electronicDay true a none t = some (accessUntil a) ∧ electronicDay false a none t = none := by simp [electronicDay, h]

/-- Late access does not reopen the time. -/
theorem late_access (a x t : Date) (h : ¬ x ≤ accessUntil a) : electronicDay true a (some x) t = some (accessUntil a) := by
  simp [electronicDay, h]

/-- Day on which the administration has met its duty to notify within the time of the procedure.
    [L:2015:39 art. 40] «Sin perjuicio de lo establecido en el apartado anterior, y a los solos efectos de entender cumplida la obligación de notificar dentro del plazo máximo
    de duración de los procedimientos, será suficiente la notificación que contenga, cuando menos, el texto íntegro de la resolución, así como el
    intento de notificación debidamente acreditado.»
    [L:2015:39 art. 43] «Se entenderá cumplida la obligación a la que se refiere el artículo 40.4 con la puesta a disposición de la notificación en la sede
    electrónica de la Administración u Organismo actuante o en la dirección electrónica habilitada única.» -/
def Channel.dutyMetOn : Channel → Date
  | .electronic a _ => a
  | .paper t _ => t

/-- Whether silence arose: the duty was met only after the last day. -/
def silenceArose (lastDay : Date) (c : Option Channel) : Bool :=
  match c with
  | none => true
  | some k => decide (lastDay < k.dutyMetOn)

/-- The two effects of one notification fall apart: a decision made available on the last day (2 June 2026) prevents silence, although the person is taken as
    notified only ten days later, from which the time for an appeal runs. -/
theorem in_time_before_it_is_notified :
    silenceArose ⟨2026, 6, 2⟩ (some (.electronic ⟨2026, 6, 2⟩ none)) = false ∧
    electronicDay true ⟨2026, 6, 2⟩ none ⟨2026, 6, 20⟩ = some ⟨2026, 6, 12⟩ := by decide

/-- Who may take a paper notification at the home of an absent addressee. [L:2015:39 art. 42] «podrá hacerse cargo de la misma cualquier persona mayor de catorce años
    que se encuentre en el domicilio y haga constar su identidad» Reading adopted: fourteen completed years are enough. -/
def mayReceive (age : Nat) (atHome identified : Bool) : Bool := decide (14 ≤ age) && atHome && identified

/-- One attempt at delivery; `minute` counts from midnight. -/
structure Attempt where
  day : Date
  minute : Nat
  deriving DecidableEq, Repr

/-- Whether the second attempt at the home is one that the law accepts, after which the notice goes to the official gazette. Readings adopted: exactly fifteen hours belongs to the afternoon; the day of
    the first attempt is not one of the three days that follow it, so a second attempt on the same day does not count.
    [L:2015:39 art. 42] «intento que se repetirá por una sola vez y en una hora distinta dentro de los tres días siguientes. En caso de que el primer intento de
    notificación se haya realizado antes de las quince horas, el segundo intento deberá realizarse después de las quince horas y viceversa, dejando
    en todo caso al menos un margen de diferencia de tres horas entre ambos intentos de notificación.» -/
def secondAttemptValid (p : Place) (a b : Attempt) : Prop :=
  a.day < b.day ∧ b.day ≤ adminDaysExpiry p a.day 3 ∧ (a.minute < 900 ↔ 900 ≤ b.minute) ∧
    (a.minute + 180 ≤ b.minute ∨ b.minute + 180 ≤ a.minute)

instance (p : Place) (a b : Attempt) : Decidable (secondAttemptValid p a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Two attempts on the same half of the day are never enough. -/
theorem two_mornings_are_not_enough (p : Place) (a b : Attempt) (h : a.minute < 900) (k : b.minute < 900) : ¬ secondAttemptValid p a b := by
  intro c; have := c.2.2.1.mp h; omega

/-- Nor are a morning and the evening of the same day. -/
theorem same_day_is_not_enough (p : Place) (d : Date) (m n : Nat) : ¬ secondAttemptValid p ⟨d, m⟩ ⟨d, n⟩ := by
  intro c; exact Int.lt_irrefl _ c.1

/-- A first attempt at 14:00 and a second at 16:00 the next day respect the halves of the day and fail by the three hours. -/
theorem three_hours_case : ¬ secondAttemptValid .plain ⟨⟨2026, 3, 3⟩, 840⟩ ⟨⟨2026, 3, 4⟩, 960⟩ ∧
    secondAttemptValid .plain ⟨⟨2026, 3, 3⟩, 840⟩ ⟨⟨2026, 3, 4⟩, 1020⟩ := by decide

/-- Whether an announcement in the *Boletín Oficial del Estado* notifies. The boards of a town or region may only be used before it, in addition.
    [L:2015:39 art. 44] «Cuando los interesados en un procedimiento sean desconocidos, se ignore el lugar de la notificación o bien, intentada ésta, no se hubiese
    podido practicar, la notificación se hará por medio de un anuncio publicado en el “Boletín Oficial del Estado”.» -/
def announcementNotifies (unknownPerson unknownPlace attemptedInVain inStateGazette : Bool) : Bool :=
  (unknownPerson || unknownPlace || attemptedInVain) && inStateGazette

/-- Day of notification when several ways were used. [L:2015:39 art. 41] «Cuando el interesado fuera notificado por distintos cauces, se tomará como fecha de
    notificación la de aquélla que se hubiera producido en primer lugar.» That no message was sent about a waiting notification changes nothing: «La
    falta de práctica de este aviso no impedirá que la notificación sea considerada plenamente válida.» -/
def firstOf (a b : Date) : Date := Date.min a b

/-- Whether publication replaces the notification to each person. [L:2015:39 art. 45] «Cuando el acto tenga por destinatario a una pluralidad indeterminada de personas»
    «Cuando se trate de actos integrantes de un procedimiento selectivo o de concurrencia competitiva de cualquier tipo. En este caso, la convocatoria
    del procedimiento deberá indicar el medio donde se efectuarán las sucesivas publicaciones, careciendo de validez las que se lleven a cabo en
    lugares distintos.» -/
def publicationNotifies (indeterminateGroup competitive inAnnouncedPlace : Bool) : Bool := indeterminateGroup || (competitive && inAnnouncedPlace)

/-! ## The stages and their time limits (working days) -/

/-- Time to correct an application. `extra` days may be added, five at most and never where persons compete; `difficult`: the documents are hard to bring.
    [L:2015:39 art. 68] «se requerirá al interesado para que, en un plazo de diez días, subsane la falta o acompañe los documentos preceptivos, con indicación de que, si
    así no lo hiciera, se le tendrá por desistido de su petición» «Siempre que no se trate de procedimientos selectivos o de concurrencia
    competitiva, este plazo podrá ser ampliado prudencialmente, hasta cinco días, a petición del interesado o a iniciativa del órgano, cuando la aportación de los documentos requeridos
    presente dificultades especiales» -/
def correctionDays (competitive difficult : Bool) (extra : Nat) : Nat := 10 + if competitive || !difficult then 0 else min extra 5

/-- What becomes of an incomplete application. `warned`: the request named the consequence. -/
inductive Correction where
  | proceeds | withdrawn | mustBeAskedFirst
  deriving DecidableEq, Repr

def correction (complete warned corrected : Bool) : Correction :=
  if complete || corrected then .proceeds else if warned then .withdrawn else .mustBeAskedFirst

/-- An application is never thrown out for a defect of which its author was not told. -/
theorem no_withdrawal_without_warning (c k : Bool) : correction c false k ≠ .withdrawn := by cases c <;> cases k <;> decide

/-- Time of a step that a party must take. `own`: the time that a norm fixes for it. [L:2015:39 art. 73] «deberán realizarse en el plazo de diez días a partir del siguiente
    al de la notificación del correspondiente acto, salvo en el caso de que en la norma correspondiente se fije plazo distinto» -/
def stepDays (own : Option Nat) : Nat := own.getD 10

/-- Whether the step of a party is still admitted. `closedOn`: the day on which the decision that the time has passed was notified.
    [L:2015:39 art. 73] «No obstante, se admitirá la actuación del interesado y producirá sus efectos legales, si se produjera antes o dentro del día que se notifique la
    resolución en la que se tenga por transcurrido el plazo.» For applications and appeals the time itself is fatal: this rule is about steps within the procedure. -/
def stepAdmitted (acted expiry : Date) (closedOn : Option Date) : Bool :=
  decide (acted ≤ expiry) || match closedOn with
    | none => true
    | some c => decide (acted ≤ c)

/-- A late step counts as long as the administration has not said that the time is over. -/
theorem late_step_without_decision (a e : Date) : stepAdmitted a e none = true := by simp [stepAdmitted]

/-- Lengths that the law allows for each stage, in working days, the last number `none` where there is no maximum.
    [L:2015:39 art. 77] «la apertura de un período de prueba por un plazo no superior a treinta días ni inferior a diez» «la apertura de un período extraordinario de prueba
    por un plazo no superior a diez días»
    [L:2015:39 art. 82] «Los interesados, en un plazo no inferior a diez días ni superior a quince, podrán alegar y presentar los documentos y justificaciones que estimen
    pertinentes.»
    [L:2015:39 art. 83] «determinará el plazo para formular alegaciones, que en ningún caso podrá ser inferior a veinte días»
    [L:2015:39 art. 87] «concediéndoseles un plazo de siete días para formular las alegaciones que tengan por pertinentes tras la finalización de las mismas»
    [L:2015:39 art. 88] «poniéndolo antes de manifiesto a aquéllos por un plazo no superior a quince días» -/
inductive Stage where
  | evidence | extraordinaryEvidence | hearing | publicInformation | afterComplementaryActs | connectedQuestions
  deriving DecidableEq, Repr

def Stage.range : Stage → Nat × Option Nat
  | .evidence => (10, some 30)
  | .extraordinaryEvidence => (0, some 10)
  | .hearing => (10, some 15)
  | .publicInformation => (20, none)
  | .afterComplementaryActs => (7, some 7)
  | .connectedQuestions => (0, some 15)

def Stage.lengthLawful (s : Stage) (days : Nat) : Bool :=
  decide (s.range.1 ≤ days) && match s.range.2 with
    | none => true
    | some m => decide (days ≤ m)

/-- The hearing cannot be extended beyond its maximum by naming more days, and no hearing of five days exists in the ordinary procedure. -/
theorem hearing_between_ten_and_fifteen (n : Nat) : Stage.lengthLawful .hearing n = true ↔ 10 ≤ n ∧ n ≤ 15 := by
  show (decide (10 ≤ n) && decide (n ≤ 15)) = true ↔ _
  simp

/-- Whether the hearing may be left out. `onlyOwnFacts`: nothing else than what the party brought is in the file or in the decision. `contractorInLiabilityCase`: the
    party is the contractor of the administration in a procedure on its liability for harm done in the performance of the contract; he is always heard.
    [L:2015:39 art. 82] «Se podrá prescindir del trámite de audiencia cuando no figuren en el procedimiento ni sean tenidos en cuenta en la resolución otros hechos ni otras
    alegaciones y pruebas que las aducidas por el interesado.» «Si antes del vencimiento del plazo los interesados manifiestan su decisión de no
    efectuar alegaciones ni aportar nuevos documentos o justificaciones, se tendrá por realizado el trámite.»
    «En los procedimientos de responsabilidad patrimonial a los que se refiere el artículo 32.9 de la Ley de Régimen Jurídico del Sector Público, será necesario en todo caso dar
    audiencia al contratista» -/
def hearingMayBeSkipped (onlyOwnFacts partyWaived contractorInLiabilityCase : Bool) : Bool := (onlyOwnFacts && !contractorInLiabilityCase) || partyWaived

/-- Whether evidence that a party proposes may be refused. [L:2015:39 art. 77] «El instructor del procedimiento sólo podrá rechazar las pruebas propuestas por los interesados cuando
    sean manifiestamente improcedentes o innecesarias, mediante resolución motivada.» -/
def evidenceMayBeRefused (manifestlyUseless : Finding) (reasoned : Bool) : Option Bool := manifestlyUseless.decide reasoned false

/-- [L:2015:39 art. 80] «Salvo disposición expresa en contrario, los informes serán facultativos y no vinculantes.» «en el plazo de diez días, salvo que una disposición o el
    cumplimiento del resto de los plazos del procedimiento permita o exija otro plazo mayor o menor» «se podrán proseguir las actuaciones salvo cuando
    se trate de un informe preceptivo, en cuyo caso se podrá suspender el transcurso del plazo máximo legal» -/
structure Report where
  compulsory : Bool
  binding : Bool
  deriving DecidableEq, Repr

def Report.default (rule : Option Report) : Report := rule.getD ⟨false, false⟩
def reportDays (own : Option Nat) : Nat := own.getD 10

/-- Whether measures taken before the procedure still hold on `today`. `openedOn`: the day of the agreement that opens it, `confirmed`: it speaks about them.
    [L:2015:39 art. 56] «Las medidas provisionales deberán ser confirmadas, modificadas o levantadas en el acuerdo de iniciación del procedimiento, que deberá efectuarse dentro de
    los quince días siguientes a su adopción» «dichas medidas quedarán sin efecto si no se inicia el procedimiento en dicho plazo o cuando el acuerdo
    de iniciación no contenga un pronunciamiento expreso acerca de las mismas»
    Never allowed: «No se podrán adoptar medidas provisionales que puedan causar perjuicio de difícil o imposible reparación a los interesados o que impliquen
    violación de derechos amparados por las leyes.» Confirmed measures may be changed later and end with the procedure: «En todo caso, se extinguirán cuando surta efectos la
    resolución administrativa que ponga fin al procedimiento correspondiente.» -/
def earlyMeasuresHold (p : Place) (taken : Date) (openedOn : Option Date) (confirmed : Bool) (today : Date) : Bool :=
  match openedOn with
  | none => decide (today ≤ adminDaysExpiry p taken 15)
  | some o => if o ≤ today then decide (o ≤ adminDaysExpiry p taken 15) && confirmed else decide (today ≤ adminDaysExpiry p taken 15)

/-- From the opening on, measures of which it does not speak are gone. -/
theorem silence_ends_measures (p : Place) (t o d : Date) (h : o ≤ d) : earlyMeasuresHold p t (some o) false d = false := by
  unfold earlyMeasuresHold
  exact (ite_eq_left h).trans (Bool.and_false _)

/-! ## Ends of the procedure -/

/-- Whether the withdrawal of a party closes the procedure. `thirdPartyInsistsIn`: working days after which another party asked to go on.
    [L:2015:39 art. 94] «La Administración aceptará de plano el desistimiento o la renuncia, y declarará concluso el procedimiento salvo que, habiéndose personado en el mismo
    terceros interesados, instasen éstos su continuación en el plazo de diez días desde que fueron notificados del desistimiento o renuncia.» «Si el
    escrito de iniciación se hubiera formulado por dos o más interesados, el desistimiento o la renuncia sólo afectará a aquellos que la hubiesen
    formulado.» «Si la cuestión suscitada por la incoación del procedimiento entrañase interés general o fuera conveniente sustanciarla para su
    definición y esclarecimiento, la Administración podrá limitar los efectos del desistimiento o la renuncia al interesado y seguirá el
    procedimiento.» -/
def withdrawalCloses (allApplicants : Bool) (thirdPartyInsistsIn : Option Nat) (administrationGoesOn : Bool) : Bool :=
  allApplicants && !administrationGoesOn && match thirdPartyInsistsIn with
    | none => true
    | some n => decide (10 < n)

/-- Whether a right may be waived. [L:2015:39 art. 94] «Todo interesado podrá desistir de su solicitud o, cuando ello no esté prohibido por el ordenamiento jurídico, renunciar a
    sus derechos.»
    [L:2015:39 art. 84] «la renuncia al derecho en que se funde la solicitud, cuando tal renuncia no esté prohibida por el ordenamiento jurídico» -/
def mayWaive (forbidden : Bool) : Bool := !forbidden

/-- Whether the authority may drop a procedure that it began. [L:2015:39 art. 93] «En los procedimientos iniciados de oficio, la Administración podrá desistir, motivadamente, en
    los supuestos y con los requisitos previstos en las Leyes.» -/
def authorityMayWithdraw (reasoned statuteAllows : Bool) : Bool := reasoned && statuteAllows

/-- Whether a procedure begun on request may be closed because the applicant let it stand still, on day `today`. `warnedOn`: the day of the warning.
    [L:2015:39 art. 95] «cuando se produzca su paralización por causa imputable al mismo, la Administración le advertirá que, transcurridos tres meses, se producirá la
    caducidad del procedimiento» «No podrá acordarse la caducidad por la simple inactividad del interesado en la cumplimentación de trámites, siempre que
    no sean indispensables para dictar resolución. Dicha inactividad no tendrá otro efecto que la pérdida de su derecho al referido trámite.»
    «Podrá no ser aplicable la caducidad en el supuesto de que la cuestión suscitada afecte al interés general» -/
def lapsesForInaction (p : Place) (applicantsFault stepIndispensable : Bool) (warnedOn : Option Date) (today : Date) : Bool :=
  applicantsFault && stepIndispensable && match warnedOn with
    | none => false
    | some w => decide (adminExpiry p w (.months 3) < today)

theorem no_lapse_without_warning (p : Place) (f s : Bool) (d : Date) : lapsesForInaction p f s none d = false := by simp [lapsesForInaction]

/-- Whether a procedure interrupted the limitation of the claim or infringement. [L:2015:39 art. 95] «La caducidad no producirá por sí sola la prescripción de las acciones del
    particular o de la Administración, pero los procedimientos caducados no interrumpirán el plazo de prescripción.» -/
def interruptsLimitation (lapsed : Bool) : Bool := !lapsed

/-- Whether a new procedure is possible after a lapse. The hearing, the arguments and the evidence must then be repeated. -/
def mayStartAgain (limited : Bool) : Bool := !limited

/-- Agreements that end a procedure. [L:2015:39 art. 86] «siempre que no sean contrarios al ordenamiento jurídico ni versen sobre materias no susceptibles de transacción y tengan por
    objeto satisfacer el interés público que tienen encomendado» «deberán establecer como contenido mínimo la identificación de las partes intervinientes,
    el ámbito personal, funcional y territorial, y el plazo de vigencia» -/
structure Settlement where
  lawful : Bool
  openToCompromise : Bool
  publicInterest : Finding
  namesPartiesScopeAndDuration : Bool
  deriving DecidableEq, Repr

def Settlement.valid (s : Settlement) : Option Bool :=
  s.publicInterest.decide (s.lawful && s.openToCompromise && s.namesPartiesScopeAndDuration) false

/-! ## Simplified procedure -/

/-- Whether the simplified procedure may be followed against the will of a party.
    [L:2015:39 art. 96] «Si alguno de ellos manifestara su oposición expresa, la Administración deberá seguir la tramitación ordinaria.» «cuando el órgano competente para iniciar el
    procedimiento considere que, de acuerdo con lo previsto en su normativa reguladora, existen elementos de juicio suficientes para calificar la
    infracción como leve, sin que quepa la oposición expresa por parte del interesado prevista en el apartado 2» -/
def simplifiedAllowed (sanctioning minorInfringement opposed : Bool) : Bool := if sanctioning then minorInfringement else !opposed

/-- Last day for the decision; `ordinaryLeft`: the last day of the ordinary time. [L:2015:39 art. 96] «Salvo que reste menos para su tramitación ordinaria, los procedimientos
    administrativos tramitados de manera simplificada deberán ser resueltos en treinta días, a contar desde el siguiente al que se notifique al
    interesado el acuerdo de tramitación simplificada del procedimiento» The opinion of the Council of State stops the time. -/
def simplifiedBy (p : Place) (notified ordinaryLeft : Date) : Date := Date.min (adminDaysExpiry p notified 30) ordinaryLeft

theorem simplified_never_later (p : Place) (n o : Date) : simplifiedBy p n o ≤ o := Date.min_le_right _ _

/-- Steps of the simplified procedure. The hearing only takes place if the decision will be unfavourable. [L:2015:39 art. 96] «Alegaciones formuladas al inicio del procedimiento
    durante el plazo de cinco días.» «Trámite de audiencia, únicamente cuando la resolución vaya a ser desfavorable para el interesado.» «En el caso que
    un procedimiento exigiera la realización de un trámite no previsto en el apartado anterior, deberá ser tramitado de manera ordinaria.» -/
def simplifiedHearing (unfavourable : Bool) : Bool := unfavourable

/-- The answer to the request of a party for the simplified way, five days after it was filed. [L:2015:39 art. 96] «Transcurrido el mencionado plazo de cinco días se entenderá
    desestimada la solicitud.» «a excepción del Dictamen del Consejo de Estado u órgano consultivo equivalente» are the acts that survive a return to the ordinary way. -/
def requestForSimplified (answer : Option Bool) : Bool := answer.getD false

/-! ## Responsible declaration and communication -/

/-- A declaration or communication that replaces a licence. -/
structure Declaration where
  presentedOn : Option Date
  /-- An essential datum is wrong, false or missing, or the documents asked for were not brought; since when the authority knows. -/
  essentialDefectKnownOn : Option Date
  deriving DecidableEq, Repr

/-- Whether the activity may be carried on, on a day. `noticeAfterStart`: a law lets the communication follow the start, and the time that it gives has not run out on that day.
    [L:2015:39 art. 69] «Las declaraciones responsables y las comunicaciones permitirán, el reconocimiento o ejercicio de un derecho o bien el inicio de una actividad, desde el día
    de su presentación, sin perjuicio de las facultades de comprobación, control e inspección que tengan atribuidas las Administraciones Públicas. No
    obstante lo dispuesto en el párrafo anterior, la comunicación podrá presentarse dentro de un plazo posterior al inicio de la actividad cuando la
    legislación correspondiente lo prevea expresamente.» «determinará la imposibilidad de continuar con el ejercicio del derecho o actividad afectada desde
    el momento en que se tenga constancia de tales hechos, sin perjuicio de las responsabilidades penales, civiles o administrativas a que hubiera lugar» -/
def Declaration.activityAllowed (d : Declaration) (noticeAfterStart : Bool) (day : Date) : Bool :=
  (noticeAfterStart || match d.presentedOn with
    | none => false
    | some p => decide (p ≤ day)) &&
  match d.essentialDefectKnownOn with
    | none => true
    | some k => decide (day < k)

/-- No waiting time: the activity may start on the very day of the declaration. -/
theorem allowed_from_the_same_day (d : Date) : Declaration.activityAllowed ⟨some d, none⟩ false d = true := by
  simp [Declaration.activityAllowed, Date.le_refl]

/-- Whether an authority may demand both. [L:2015:39 art. 69] «Únicamente será exigible, bien una declaración responsable, bien una comunicación para iniciar una misma actividad u
    obtener el reconocimiento de un mismo derecho o facultad para su ejercicio, sin que sea posible la exigencia de ambas acumulativamente.» -/
def demandLawful (declaration communication : Bool) : Bool := !(declaration && communication)

end SpanishLaw.Public.AdministrativeProcedure
