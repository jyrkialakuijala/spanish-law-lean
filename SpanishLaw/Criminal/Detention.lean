import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Punishment

/-!
# Detention, prison before judgment, habeas corpus

Hours are counted from the arrest. The procedure of the trial is in `Criminal/Procedure`.

COVERS LECRIM 490, 495-497, 502-509, 520, 520-bis, 527, 539
COVERS LO:1984:6 1-9
LEFT OUT LECRIM 492: the duty to arrest is measured by a penalty, correctional prison, that the Code of 1995 does not have
LEFT OUT LECRIM 504: new prison for whoever does not appear after release at the end of the term, and the priority of cases near it
LEFT OUT LECRIM 497, 502, 505, 506, 508, 520, 520-bis, 527, 539: formalities, prison at home or in treatment, and paragraphs beyond the words quoted
LEFT OUT LECRIM 491, 493, 494, 528, 498-501, 510, 520-ter, 521-526: formalities of arrest and regime in prison
LEFT OUT LO:1984:6 2, 5, 8, 9: military courts, criminal liability of the authority
-/

namespace SpanishLaw.Criminal.Detention

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Arrest -/

/-- When any person can arrest another. [LECRIM art. 490] «Cualquier persona puede detener: 1.º Al que intentare cometer un delito en el momento de ir a cometerlo. 2.º Al delincuente in fraganti. 3.º Al que se fugare del establecimiento penal» «7.º Al procesado o condenado que estuviere en rebeldía.» -/
inductive Ground where | aboutToCommit | caughtInTheAct | escapedPrisoner | defaulter | other
  deriving DecidableEq, Repr
def Ground.privateArrest (g : Ground) : Bool := g != .other

/-- [LECRIM art. 495] «No se podrá detener por la presunta comisión de delitos leves, a no ser que el presunto reo no tuviese domicilio conocido ni diese fianza bastante, a juicio de la autoridad o agente que intente detenerle.» -/
def arrestForLightOffence (knownAddress : Bool) (enoughSecurity : Finding) : Bool := !knownAddress && !enoughSecurity.isEstablished

/-- The suspect of a light offence who shows where he lives cannot be arrested. -/
theorem known_address_no_arrest (f : Finding) : arrestForLightOffence true f = false := rfl

/-- Longest time in hours before the person is freed or brought before the judge.
    [LECRIM art. 520] «La detención preventiva no podrá durar más del tiempo estrictamente necesario para la realización de las averiguaciones tendentes al esclarecimiento de los hechos. Dentro de los plazos establecidos en la presente Ley, y, en todo caso, en el plazo máximo de setenta y dos horas, el detenido deberá ser puesto en libertad o a disposición de la autoridad judicial.» -/
def general : Nat := 72
/-- [LECRIM art. 496] «deberá ponerla en libertad o entregarla al Juez más próximo al lugar en que hubiere hecho la detención dentro de las veinticuatro horas siguientes al acto de la misma» -/
def handOver : Nat := 24

/-- Extension for terrorism and armed bands. [LECRIM art. 520-bis] «No obstante, podrá prolongarse la detención el tiempo necesario para los fines investigadores, hasta un límite máximo de otras cuarenta y ocho horas, siempre que, solicitada tal prórroga mediante comunicación motivada dentro de las primeras cuarenta y ocho horas desde la detención, sea autorizada por el Juez en las veinticuatro horas siguientes.» -/
structure Extension where
  terrorismOrArmedBand : Bool
  requestedAt : Nat
  authorisedAt : Option Nat
  deriving DecidableEq, Repr

def Extension.valid (e : Extension) : Prop :=
  e.terrorismOrArmedBand = true ∧ e.requestedAt ≤ 48 ∧ (match e.authorisedAt with | some a => e.requestedAt ≤ a ∧ a ≤ e.requestedAt + 24 | none => False)
instance (e : Extension) : Decidable e.valid := by unfold Extension.valid; cases e.authorisedAt <;> infer_instance

/-- The outer limit; what is strictly needed for the inquiries can end it much earlier. -/
def maxHours (e : Option Extension) : Nat :=
  match e with
  | some x => if x.valid then general + 48 else general
  | none => general

def lawfulDetention (hours neededHours : Nat) (e : Option Extension) : Prop := hours ≤ neededHours ∧ hours ≤ maxHours e
instance (a b : Nat) (e : Option Extension) : Decidable (lawfulDetention a b e) := inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: art. 496 of 1882 still orders whoever arrests, police included, to hand over the person within twenty-four hours and speaks of criminal liability beyond them; art. 520 allows seventy-two within the time limits of the same law. A detention of thirty hours is late under the one and within the seventy-two of the other. The second keeps the limits of the first, [LECRIM art. 520] «Dentro de los plazos establecidos en la presente Ley»; but if the twenty-four hours bound every arrest, the seventy-two would have nothing left to limit.
    [LECRIM art. 496] «Si demorare la entrega, incurrirá en la responsabilidad que establece el Código Penal, si la dilación hubiere excedido de veinticuatro horas.» [LECRIM art. 520] «en todo caso, en el plazo máximo de setenta y dos horas» -/
theorem two_limits : handOver < 30 ∧ 30 ≤ general := by decide

/-- Five days is the end, whatever the extension; one asked for too late is worth nothing. -/
theorem never_beyond_five_days (e : Option Extension) : maxHours e ≤ 120 := by
  unfold maxHours general; cases e
  · decide
  · simp only []; split <;> decide
theorem late_request : maxHours (some ⟨true, 49, some 50⟩) = 72 ∧ maxHours (some ⟨true, 48, some 72⟩) = 120 ∧ maxHours (some ⟨false, 10, some 12⟩) = 72 := by decide

/-! ## Rights of the detained -/

inductive Right where
  | silence | notToConfess | lawyer | accessToEssentialFile | relativeInformed | callToThird | consul | interpreter | doctor | legalAid
  deriving DecidableEq, Repr

/-- [LECRIM art. 520] «Derecho a guardar silencio no declarando si no quiere, a no contestar alguna o algunas de las preguntas que le formulen, o a manifestar que sólo declarará ante el juez. b) Derecho a no declarar contra sí mismo y a no confesarse culpable. c) Derecho a designar abogado, sin perjuicio de lo dispuesto en el apartado 1.a) del artículo 527» «d) Derecho a acceder a los elementos de las actuaciones que sean esenciales para impugnar la legalidad de la detención»
    [LECRIM art. 527] «En los supuestos del artículo 509, el detenido o preso podrá ser privado de los siguientes derechos si así lo justifican las circunstancias del caso: a) Designar un abogado de su confianza. b) Comunicarse con todas o alguna de las personas con las que tenga derecho a hacerlo, salvo con la autoridad judicial, el Ministerio Fiscal y el Médico Forense. c) Entrevistarse reservadamente con su abogado. d) Acceder él o su abogado a las actuaciones, salvo a los elementos esenciales para poder impugnar la legalidad
    de la detención.»
    What isolation can take away: contact with others and the choice of the lawyer; the lawyer himself stays, appointed. -/
def Right.canBeSuspendedInIsolation : Right → Bool | .relativeInformed | .callToThird | .consul => true | _ => false

theorem never_without_lawyer_or_silence : Right.lawyer.canBeSuspendedInIsolation = false ∧ Right.silence.canBeSuspendedInIsolation = false ∧ Right.accessToEssentialFile.canBeSuspendedInIsolation = false := by decide

/-- A signed waiver of the lawyer. [LECRIM art. 520] «No obstante, el detenido o preso podrá renunciar a la preceptiva asistencia de abogado si su detención lo fuere por hechos susceptibles de ser tipificados exclusivamente como delitos contra la seguridad del tráfico, siempre que se le haya facilitado información clara y suficiente en un lenguaje sencillo y comprensible sobre el contenido de dicho derecho y las consecuencias de la renuncia. El detenido podrá revocar su renuncia en cualquier momento.» -/
def lawyerWaiverValid (onlyTrafficOffences clearInformation revoked : Bool) : Bool := onlyTrafficOffences && clearInformation && !revoked

/-- For any other offence a statement signed without a lawyer after such a waiver has no valid waiver behind it. -/
theorem waiver_only_in_traffic (i r : Bool) : lawyerWaiverValid false i r = false := rfl

/-- Hours for the lawyer to come. [LECRIM art. 520] «siempre dentro del plazo máximo de tres horas desde la recepción del encargo» -/
def lawyerWithin : Nat := 3

/-- Isolation in days. [LECRIM art. 509] «La incomunicación no podrá extenderse más allá de cinco días. En los casos en que la prisión se acuerde en causa por alguno de los delitos a que se refiere el artículo 384 bis u otros delitos cometidos concertadamente y de forma organizada por dos o más personas, la incomunicación podrá prorrogarse por otro plazo no superior a cinco días.» «En ningún caso podrán ser objeto de detención incomunicada los menores de dieciséis años.»
    The second five days need prison ordered by the judge; in a mere detention the limits of hours above hold too. -/
def isolationDays (age : Nat) (urgentGround : Finding) (prisonOrdered organisedOrTerrorism : Bool) : Nat :=
  if age < 16 ∨ urgentGround.isEstablished = false then 0 else if prisonOrdered && organisedOrTerrorism then 10 else 5

/-- Without prison ordered no isolation passes five days, terrorism or not. -/
theorem isolation_in_detention (a : Nat) (f : Finding) (b : Bool) : isolationDays a f false b ≤ 5 := by
  simp only [isolationDays]; split <;> simp

/-! ## Prison before judgment -/

inductive Aim where | flight | evidence | victim | reoffending
  deriving DecidableEq, Repr

/-- `maxPenalty`: longest prison of the law for the offence, in penalty days. -/
structure Request where
  maxPenalty : Nat
  intentional : Bool
  uncancelledRecordForIntent : Bool
  enoughReasons : Finding
  aim : Aim
  /-- The risk that the aim answers is shown. -/
  risk : Finding
  /-- At least two search warrants in the last two years. -/
  twoWarrants : Bool
  organisedOrHabitual : Finding
  /-- A lighter measure would do. -/
  lighterMeasureEnough : Finding
  /-- The act is probably no offence, or justified. -/
  noOffenceOrJustified : Finding
  requestedByProsecutionOrAccuser : Bool
  hearingHeld : Bool
  deriving DecidableEq, Repr

/-- The limit by the penalty and when it does not apply.
    [LECRIM art. 503] «sancionado con pena cuyo máximo sea igual o superior a dos años de prisión, o bien con pena privativa de libertad de duración inferior si el investigado o encausado tuviere antecedentes penales no cancelados ni susceptibles de cancelación, derivados de condena por delito doloso» «hubieran sido dictadas al menos dos requisitorias para su llamamiento y busca por cualquier órgano judicial en los dos años anteriores. En estos supuestos no será aplicable el límite que respecto de la pena establece el ordinal
    1.º de este apartado.» «Evitar que el investigado o encausado pueda actuar contra bienes jurídicos de la víctima, especialmente cuando ésta sea alguna de las personas a las que se refiere el artículo 173.2 del Código Penal. En estos casos no será aplicable el límite» «No obstante, el límite previsto en el ordinal 1.º del apartado anterior no será aplicable cuando» «viene actuando concertadamente con otra u otras personas de forma organizada para la comisión de hechos delictivos o realiza sus actividades delictivas con habitualidad» -/
def Request.penaltyEnough (r : Request) : Bool :=
  decide (years 2 ≤ r.maxPenalty) || (r.uncancelledRecordForIntent && decide (0 < r.maxPenalty)) ||
  match r.aim with
  | .flight => r.twoWarrants
  | .victim => true
  | .reoffending => r.organisedOrHabitual.isEstablished
  | .evidence => false

/-- [LECRIM art. 502] «La prisión provisional sólo se adoptará cuando objetivamente sea necesaria, de conformidad con lo establecido en los artículos siguientes, y cuando no existan otras medidas menos gravosas» «No se adoptará en ningún caso la prisión provisional cuando de las investigaciones practicadas se infiera racionalmente que el hecho no es constitutivo de delito o que el mismo se cometió concurriendo una causa de justificación.»
    [LECRIM art. 503] «Que aparezcan en la causa motivos bastantes para creer responsable criminalmente del delito a la persona» «Sólo podrá acordarse la prisión provisional por esta causa cuando el hecho delictivo imputado sea doloso.»
    [LECRIM art. 505] «Si ninguna de las partes las instare, acordará necesariamente la inmediata puesta en libertad del investigado o encausado que estuviere detenido.» «Si por cualquier razón la audiencia no pudiere celebrarse, el juez o tribunal podrá acordar la prisión provisional, si concurrieren los presupuestos del artículo 503, o la libertad provisional con fianza. No obstante, dentro de las siguientes 72 horas, el juez o tribunal convocará una nueva audiencia»
    `granted` is the ordinary case, with the hearing held. -/
def Request.granted (r : Request) : Prop :=
  r.penaltyEnough = true ∧ r.enoughReasons.isEstablished = true ∧ r.risk.isEstablished = true ∧ (r.aim = .reoffending → r.intentional = true)
  ∧ r.lighterMeasureEnough.isEstablished = false ∧ r.noOffenceOrJustified.isEstablished = false ∧ r.requestedByProsecutionOrAccuser = true ∧ r.hearingHeld = true
instance (r : Request) : Decidable r.granted := inferInstanceAs (Decidable (_ ∧ _))

/-- Without a request no lasting prison is ordered. -/
theorem no_request_no_prison (r : Request) (h : r.requestedByProsecutionOrAccuser = false) : ¬ r.granted := by
  intro g; have := g.2.2.2.2.2.2.1; simp_all

/-- Prison before any hearing or request, for the time until the hearing: when the hearing could not be held (art. 505), and against a suspect at liberty when the grounds appear.
    [LECRIM art. 539] «No obstante, si a juicio del juez o tribunal concurrieren los presupuestos del artículo 503, procederá a dictar auto de reforma de la medida cautelar, o incluso de prisión, si el investigado o encausado se encontrase en libertad, pero debiendo convocar, para dentro de las 72 horas siguientes, a la indicada comparecencia.» -/
def Request.untilHearing (r : Request) (atLiberty hearingImpossible : Bool) : Prop :=
  ({ r with requestedByProsecutionOrAccuser := true, hearingHeld := true } : Request).granted ∧ (atLiberty = true ∨ hearingImpossible = true)
instance (r : Request) (a b : Bool) : Decidable (r.untilHearing a b) := inferInstanceAs (Decidable (_ ∧ _))
def hearingWithinHours : Nat := 72

/-- The judge can send to prison of his own motion, for the hours until the hearing and no longer; not a detained person whose hearing can be held. -/
theorem own_motion_only_until_hearing :
    let r : Request := ⟨years 5, true, false, .established, .flight, .established, false, .denied, .denied, .denied, false, false⟩
    r.untilHearing true false ∧ ¬ r.granted ∧ ¬ r.untilHearing false false := by decide

/-- Exactly two years is enough. Below them prison is still open to protect the victim, and not to protect the evidence. -/
theorem two_year_mark :
    let r : Request := ⟨years 2, true, false, .established, .evidence, .established, false, .denied, .denied, .denied, true, true⟩
    r.granted ∧ ¬ ({ r with maxPenalty := years 2 - 1 } : Request).granted ∧ ({ r with maxPenalty := years 1, aim := .victim } : Request).granted := by decide

/-- Longest duration in months, without judgment; delays not due to the court are not counted.
    [LECRIM art. 504] «su duración no podrá exceder de un año si el delito tuviere señalada pena privativa de libertad igual o inferior a tres años, o de dos años si la pena privativa de libertad señalada para el delito fuera superior a tres años. No obstante, cuando concurrieren circunstancias que hicieran prever que la causa no podrá ser juzgada en aquellos plazos, el juez o tribunal podrá, en los términos previstos en el artículo 505, acordar mediante auto una sola prórroga de hasta dos años si el delito tuviera señalada pena privativa de libertad
    superior a tres años, o de hasta seis meses si el delito tuviera señalada pena igual o inferior a tres años.» «Cuando la prisión provisional se hubiere acordado en virtud de lo previsto en el apartado 1.3.º b) del artículo anterior, su duración no podrá exceder de seis meses. No obstante, cuando se hubiere decretado la prisión incomunicada o el secreto del sumario» «Se excluirá, sin embargo, de aquel cómputo el tiempo en que la causa sufriere dilaciones no imputables a la Administración de Justicia.» «se tendrá en cuenta el tiempo que el investigado o encausado hubiere estado detenido o sometido a prisión provisional por la misma causa»
    `start` below is therefore the day of the arrest. -/
def maxMonths (a : Aim) (maxPenalty : Nat) (extended : Bool) : Nat :=
  if a = .evidence then 6
  else if maxPenalty ≤ years 3 then (if extended then 18 else 12) else (if extended then 48 else 24)

def lastDay (start : Date) (a : Aim) (maxPenalty : Nat) (extended : Bool) (delayDays : Nat) : Date :=
  (civilExpiry start (.months (maxMonths a maxPenalty extended))).addDays delayDays

/-- After a conviction that is appealed: up to half of the sentence. [LECRIM art. 504] «la prisión provisional podrá prorrogarse hasta el límite de la mitad de la pena efectivamente impuesta en la sentencia, cuando ésta hubiere sido recurrida» -/
def maxAfterConviction (sentence : Nat) : Nat := sentence / 2

/-- Four years is the most before judgment, and an extension can never help the protection of evidence. -/
theorem duration_limits (a : Aim) (p : Nat) (e : Bool) : maxMonths a p e ≤ 48 ∧ maxMonths .evidence p e = 6 := by
  constructor
  · simp only [maxMonths]; repeat' split
    all_goals omega
  · simp [maxMonths]

/-- One day more of statutory penalty turns eighteen months of possible prison before judgment into forty-eight. -/
theorem three_year_step : maxMonths .flight (years 3) true = 18 ∧ maxMonths .flight (years 3 + 1) true = 48 := by decide

/-- After a year in prison before judgment a sentence of eighteen months leaves nothing to extend: its half is already past. -/
theorem conviction_can_free : maxAfterConviction (months 18) < years 1 := by decide

/-- [LECRIM art. 507] «El recurso contra el auto de prisión deberá resolverse en un plazo máximo de 30 días.» -/
def appealDecidedBy (filed : Date) : Date := civilExpiry filed (.days 30)

/-! ## Habeas corpus -/

/-- [LO:1984:6 art. 1] «Las que lo fueren por una autoridad, agente de la misma, funcionario público o particular, sin que concurran los supuestos legales, o sin haberse cumplido las formalidades prevenidas y requisitos exigidos por las leyes. b) Las que estén ilícitamente internadas en cualquier establecimiento o lugar. c) Las que lo estuvieran por plazo superior al señalado en las leyes, si transcurrido el mismo, no fuesen puestas en libertad o entregadas al Juez más próximo al lugar de la detención. d) Las privadas de libertad a quienes no les
    sean respetados los derechos que la Constitución y las leyes procesales garantizan a toda persona detenida.» -/
structure Held where
  groundsAndForms : Bool
  unlawfullyInterned : Bool
  overTime : Bool
  rightsRespected : Bool
  deriving DecidableEq, Repr

def Held.unlawful (h : Held) : Bool := !h.groundsAndForms || h.unlawfullyInterned || h.overTime || !h.rightsRespected

/-- A lawful arrest becomes unlawful by one right denied, without any excess of time. -/
theorem rights_make_it_unlawful : (⟨true, false, false, false⟩ : Held).unlawful = true ∧ (⟨true, false, false, true⟩ : Held).unlawful = false := by decide

/-- [LO:1984:6 art. 3] «El privado de libertad, su cónyuge o persona unida por análoga relación de afectividad, descendientes, ascendientes, hermanos» «b) El Ministerio Fiscal. c) El Defensor del Pueblo. d) El abogado defensor del privado de libertad. Asimismo, lo podrá iniciar, de oficio, el Juez competente» -/
inductive Asker where | detained | spouseOrPartner | lineOrSibling | representative | prosecutor | ombudsman | defenceLawyer | judge | friendOrAssociation
  deriving DecidableEq, Repr
def Asker.may (a : Asker) : Bool := a != .friendOrAssociation

/-- [LO:1984:6 art. 4] «El procedimiento se iniciará, salvo cuando se incoe de oficio, por medio de escrito o comparecencia, no siendo preceptiva la intervención de Abogado ni de Procurador» [LO:1984:6 art. 6] «Contra la resolución que en uno u otro caso se adopte, no cabrá recurso alguno.» [LO:1984:6 art. 7] «En el plazo de veinticuatro horas, contadas desde que sea dictado el auto de incoación» -/
def lawyerNeeded : Bool := false
def refusalAppealable : Bool := false
def decisionWithinHours : Nat := 24

/-- [LO:1984:6 art. 8] «La puesta en libertad del privado de ésta, si lo fue ilegalmente. b) Que continúe la situación de privación de libertad de acuerdo con las disposiciones legales aplicables al caso, pero, si lo considerase necesario, en establecimiento distinto, o bajo la custodia de personas distintas a las que hasta entonces la detentaban. c) Que la persona privada de libertad sea puesta inmediatamente a disposición judicial, si ya hubiese transcurrido el plazo legalmente establecido para su detención.»
    Reading adopted: release answers the lack of ground, another custody the denial of rights, the judge the excess of time. -/
inductive Outcome where | archived | released | otherCustody | beforeTheJudge
  deriving DecidableEq, Repr
def outcomes (h : Held) : List Outcome :=
  if !h.unlawful then [.archived]
  else (if !h.groundsAndForms || h.unlawfullyInterned then [.released] else []) ++ (if !h.rightsRespected then [.otherCustody] else []) ++ (if h.overTime then [.beforeTheJudge] else [])

/-- Every unlawful detention has a remedy, and a lawful one is archived. -/
theorem remedy_exists (h : Held) : outcomes h ≠ [] ∧ (.archived ∈ outcomes h ↔ h.unlawful = false) := by
  obtain ⟨a, b, c, d⟩ := h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- [LO:1984:6 art. 9] «En todo caso, si se apreciase temeridad o mala fe, será condenado el solicitante al pago de las costas del procedimiento, en caso contrario, éstas se declararán de oficio.» -/
def askerPaysCosts (recklessOrBadFaith : Finding) : Bool := recklessOrBadFaith.isEstablished

end SpanishLaw.Criminal.Detention
