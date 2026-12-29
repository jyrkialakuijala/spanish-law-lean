import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Criminal.Punishment

/-!
# Criminal procedure: which court, time limits, agreed judgments, fast trials, appeals

Arrest and prison before judgment are in `Criminal/Detention`, the rights of victims in `Criminal/Victims`.

COVERS LECRIM 14, 14-bis, 201, 211, 324, 757, 766, 779, 780, 784, 785, 787, 787-ter, 788-790, 792, 793, 795, 801, 803
COVERS LECRIM 803-bis-a, 803-bis-c, 803-bis-e, 803-bis-h, 846-bis-a, 846-bis-b, 846-ter, 847, 856, 859, 954, 963, 967, 973, 976, 977
COVERS LO:1995:5 1, 5, 50
COVERS LO:2025:1 dt-9
LEFT OUT LO:1995:5 5: connected offences and several offences by one act before the jury
LEFT OUT LO:1995:5 50: when the jury goes on although the parties agree
LEFT OUT LO:2025:1 dt-9: civil, administrative and labour courts
LEFT OUT LECRIM 14: sections for violence against women and against children, the National Court and incidental light offences
LEFT OUT LECRIM 324, 766, 779, 780, 784, 785, 787, 787-ter, 788, 789, 790, 792, 795, 801, 847, 954, 963, 967, 973: hearings, contents of briefs, notices and other paragraphs beyond the words quoted
LEFT OUT LECRIM 212, 965: older general terms for appeal; the calendar of light offences
LEFT OUT LECRIM 791, 794, 803-bis-b: remittal, enforcement and the object of the special procedure
-/

namespace SpanishLaw.Criminal.Procedure

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Which court, which procedure -/

/-- What the law threatens for the offence, not what is asked. Lengths in penalty days; `prison` 0 if there is none; a fine never counts. For a company the penalty of the natural person decides.
    [LECRIM art. 14-bis] «se atenderá en todo caso a la pena legalmente prevista para la persona física, aun cuando el procedimiento se dirija exclusivamente contra una persona jurídica» -/
structure Threat where
  light : Bool
  /-- For permanent prison any number above five years. -/
  prison : Nat
  /-- Longest penalty of another nature, such as disqualification. -/
  other : Nat
  /-- An offence of Title VIII of Book II, against sexual freedom. -/
  sexual : Bool
  /-- One of the offences of the jury: `juryOffence`. -/
  jury : Bool
  deriving DecidableEq, Repr

/-- What the jury tries, by article of the Criminal Code. `firstNumber`: of art. 169, a threat with a condition. Homicide only if consummated; the other offences attempted too.
    [LO:1995:5 art. 1] «el Tribunal del Jurado será competente para el conocimiento y fallo de las causas por los delitos tipificados en los siguientes preceptos del Código Penal: a) Del homicidio (artículos 138 a 140). b) De las amenazas (artículo 169.1.º). c) De la omisión del deber de socorro (artículos 195 y 196). d) Del allanamiento de morada (artículos 202 y 204). e) De la infidelidad en la custodia de documentos (artículos 413 a 415). f) Del cohecho (artículos 419 a 426). g) Del tráfico de influencias (artículos 428 a 430). h) De la malversación de caudales públicos (artículos 432 a 434). i) De los fraudes y exacciones ilegales (artículos 436 a 438) j) De las negociaciones prohibidas a funcionarios (artículos 439 y 440). k) De la infidelidad en la custodia de presos (artículo 471).» «En todo caso quedan excluidos de la competencia del Jurado los delitos cuyo enjuiciamiento venga atribuido a la Audiencia Nacional y aquellos cuya competencia haya sido asumida por la Fiscalía Europea.»
    [LO:1995:5 art. 5] «cualquiera que sea la participación o el grado de ejecución atribuido al acusado. No obstante, en el supuesto del artículo 1.1.a) sólo será competente si el delito fuese consumado.» -/
def juryOffence (article : Nat) (firstNumber consummated nationalCourtOrEuropeanProsecutor : Bool) : Bool :=
  !nationalCourtOrEuropeanProsecutor &&
    ((article ∈ [138, 139, 140] && consummated) || (article == 169 && firstNumber)
      || article ∈ [195, 196, 202, 204, 413, 414, 415, 419, 420, 421, 422, 423, 424, 425, 426, 428, 429, 430, 432, 433, 434, 436, 437, 438, 439, 440, 471])

/-- An attempted homicide goes to professional judges, an attempted bribe to the jury. -/
theorem jury_attempts : juryOffence 138 false false false = false ∧ juryOffence 138 false true false = true ∧ juryOffence 424 false false false = true := by decide

inductive Court where | investigatingSection | criminalSection | provincialCourt | jury
  deriving DecidableEq, Repr

/-- [LECRIM art. 14] «Fuera de los casos que expresa y limitadamente atribuyen la Constitución y las leyes a Jueces y Tribunales determinados, serán competentes» «Para el conocimiento y fallo de los juicios por delito leve, la Sección de Instrucción de los Tribunales de Instancia» «Para el conocimiento y fallo de las causas por delitos a los que la ley señale pena privativa de libertad de duración no superior a cinco años o pena de multa cualquiera que sea su cuantía, o cualesquiera otras de distinta naturaleza, bien sean únicas, conjuntas o alternativas, siempre que la duración de estas no exceda de diez años»
    «No obstante, en los delitos comprendidos en el título VIII del libro II del Código Penal, a los solos efectos de determinar la competencia para el enjuiciamiento, se tendrán en cuenta únicamente las penas de prisión o de multa» «No obstante, en los supuestos de competencia de la Audiencia Provincial, si el delito fuere de los atribuidos al Tribunal de Jurado, el conocimiento y fallo corresponderá a éste.»
    Reading adopted: the jury act attributes offences by article and not by penalty, and the article opens with a reserve for such laws; so an offence of the jury is the jury's also when it carries five years or less. -/
def Threat.court (t : Threat) : Court :=
  if t.jury then .jury
  else if t.light then .investigatingSection
  else if t.prison ≤ years 5 ∧ (t.sexual = true ∨ t.other ≤ years 10) then .criminalSection
  else .provincialCourt

/-- Prison of five years at most stays with the single criminal judge, one day more goes to the provincial court. Eleven years of disqualification move an offence with little prison to the provincial court, and not a sexual offence. -/
theorem court_cases :
    (⟨false, years 5, 0, false, false⟩ : Threat).court = .criminalSection ∧ (⟨false, years 5 + 1, 0, false, false⟩ : Threat).court = .provincialCourt
    ∧ (⟨false, years 2, years 11, false, false⟩ : Threat).court = .provincialCourt ∧ (⟨false, years 2, years 11, true, false⟩ : Threat).court = .criminalSection := by decide

/-- Away from the jury, the provincial court never sits for what a single judge can try. -/
theorem provincial_only_above (t : Threat) (h : t.court = .provincialCourt) : years 5 < t.prison ∨ years 10 < t.other := by
  simp only [Threat.court] at h; repeat' split at h
  all_goals first | cases h | skip
  rename_i h1; rcases Nat.lt_or_ge (years 5) t.prison with p | p
  · exact .inl p
  · right; rcases Nat.lt_or_ge (years 10) t.other with q | q
    · exact q
    · exact absurd ⟨p, .inr q⟩ h1

/-- Entering a dwelling, two years of prison at most, is for the jury all the same. -/
theorem trespass_before_jury : (⟨false, years 2, 0, false, juryOffence 202 false true false⟩ : Threat).court = .jury := by decide

/-- [LECRIM art. 757] «Sin perjuicio de lo establecido para los procesos especiales, el procedimiento regulado en este Título se aplicará al enjuiciamiento de los delitos castigados con pena privativa de libertad no superior a nueve años, o bien con cualesquiera otras penas de distinta naturaleza bien sean únicas, conjuntas o alternativas, cualquiera que sea su cuantía o duración» -/
def abbreviated (prison : Nat) : Prop := prison ≤ years 9
instance (p : Nat) : Decidable (abbreviated p) := inferInstanceAs (Decidable (_ ≤ _))

/-! ## Time of the investigation -/

/-- An extension: the day it was decided, its length in months, and whether it was set aside on appeal. It must give its reasons. -/
structure Extension where
  decided : Date
  mths : Nat
  revoked : Bool
  deriving DecidableEq, Repr

/-- Last day of the investigation. An extension that is longer than six months, comes after the end or was set aside has no effect; reading adopted: a valid one decided in time after it still has.
    [LECRIM art. 324] «La investigación judicial se desarrollará en un plazo máximo de doce meses desde la incoación de la causa. Si, con anterioridad a la finalización del plazo, se constatare que no será posible finalizar la investigación, el juez, de oficio o a instancia de parte, oídas las partes podrá acordar prórrogas sucesivas por periodos iguales o inferiores a seis meses.» -/
def extendTo : Date → List Extension → Date
  | last, [] => last
  | last, e :: es => if e.decided ≤ last ∧ e.mths ≤ 6 ∧ e.revoked = false then extendTo (last.addMonths e.mths) es else extendTo last es
def investigationEnds (opened : Date) (es : List Extension) : Date := extendTo (civilExpiry opened (.months 12)) es

/-- [LECRIM art. 324] «Las diligencias de investigación acordadas con anterioridad al transcurso del plazo o de sus prórrogas serán válidas, aunque se reciban tras la expiración del mismo. 3. Si, antes de la finalización del plazo o de alguna de sus prórrogas, el instructor no hubiere dictado la resolución a la que hace referencia el apartado 1, o bien esta fuera revocada por vía de recurso, no serán válidas las diligencias acordadas a partir de dicha fecha.» -/
def measureValid (opened : Date) (es : List Extension) (ordered : Date) : Prop := ordered ≤ investigationEnds opened es
instance (a : Date) (l : List Extension) (b : Date) : Decidable (measureValid a l b) := inferInstanceAs (Decidable (_ ≤ _))

/-- What decides is the day of the order, not of the result. An extension given one day late saves nothing. -/
theorem late_extension :
    let opened : Date := ⟨2025, 3, 10⟩
    investigationEnds opened [⟨⟨2026, 3, 10⟩, 6, false⟩] = ⟨2026, 9, 10⟩ ∧ investigationEnds opened [⟨⟨2026, 3, 11⟩, 6, false⟩] = ⟨2026, 3, 10⟩
    ∧ investigationEnds opened [⟨⟨2026, 3, 1⟩, 9, false⟩] = ⟨2026, 3, 10⟩ ∧ investigationEnds opened [⟨⟨2026, 3, 1⟩, 6, true⟩] = ⟨2026, 3, 10⟩
    ∧ investigationEnds opened [⟨⟨2026, 3, 1⟩, 9, false⟩, ⟨⟨2026, 3, 9⟩, 6, false⟩] = ⟨2026, 9, 10⟩ ∧ ¬ measureValid opened [⟨⟨2026, 3, 11⟩, 6, false⟩] ⟨2026, 4, 2⟩ := by decide

/-- FINDING: there is no greatest number of extensions and no greatest total: with one reasoned order every six months an investigation stays open, valid all the time; ten years in the example.
    [LECRIM art. 324] «prórrogas sucesivas» -/
theorem no_final_limit : investigationEnds ⟨2025, 3, 10⟩ (List.map (fun k => ⟨(⟨2025, 9, 10⟩ : Date).addMonths (6 * (k + 1)), 6, false⟩) (List.range 18)) = ⟨2035, 3, 10⟩ := by decide

/-! ## Appeals: days -/

inductive Remedy where
  /-- [LECRIM art. 211] «Los recursos de reforma o de súplica contra las resoluciones de los Jueces y Tribunales se interpondrán en el plazo de los tres días siguientes a su notificación a los que sean parte en el juicio.» -/
  | reform
  /-- [LECRIM art. 766] «El recurso de apelación se presentará dentro de los cinco días siguientes a la notificación del auto recurrido o del resolutorio del recurso de reforma» -/
  | appealAgainstOrder
  /-- [LECRIM art. 790] «dentro de los diez días siguientes a aquel en que se les hubiere notificado la sentencia» -/
  | appealAgainstJudgment
  /-- [LECRIM art. 803] «El plazo para presentar el escrito de formalización será de cinco días.» -/
  | appealInFastTrial
  /-- [LECRIM art. 976] «La sentencia es apelable en el plazo de los cinco días siguientes al de su notificación.» -/
  | appealForLightOffence
  /-- [LECRIM art. 846-bis-b] «dentro de los diez días siguientes a la última notificación de la sentencia» -/
  | appealAgainstJury
  /-- [LECRIM art. 856] «dentro de los cinco días siguientes al de la última notificación de la sentencia o auto contra que se intente entablar el recurso» -/
  | preparationOfCassation
  /-- By the victim against the end of the case without trial. [LECRIM art. 779] «Las víctimas podrán recurrir el auto de sobreseimiento dentro del plazo de veinte días aunque no se hubieran mostrado como parte en la causa.» -/
  | victimAgainstDismissal
  deriving DecidableEq, Repr

def Remedy.days : Remedy → Nat
  | .reform => 3 | .appealAgainstOrder | .appealInFastTrial | .appealForLightOffence | .preparationOfCassation => 5
  | .appealAgainstJudgment | .appealAgainstJury => 10 | .victimAgainstDismissal => 20

/-- Last day. While the case is investigated every day counts, Sundays and August too; afterwards the days of court.
    [LECRIM art. 201] «Todos los días y horas del año serán hábiles para la instrucción de las causas criminales, sin necesidad de habilitación especial.»
    Reading adopted: that rule covers the time limits of the parties during the investigation too. -/
def Remedy.lastDay (r : Remedy) (p : Place) (underInvestigation urgent : Bool) (notified : Date) : Date :=
  if underInvestigation then civilExpiry notified (.days r.days) else courtDaysExpiry p urgent notified r.days

/-- The judgment notified on Friday 24 July 2026 can be appealed until 7 September; the order of the investigating judge of the same day until 29 July. -/
theorem august_counts_only_in_investigation :
    Remedy.appealAgainstJudgment.lastDay .plain false false ⟨2026, 7, 24⟩ = ⟨2026, 9, 7⟩ ∧ Remedy.appealAgainstOrder.lastDay .plain true false ⟨2026, 7, 24⟩ = ⟨2026, 7, 29⟩ := by decide

/-- The time for appeal stops while the recordings are copied, if they are asked for in three days.
    [LECRIM art. 790] «en el plazo de los tres días siguientes a la notificación de la sentencia podrán solicitar copia de los soportes en los que se hayan grabado las sesiones, con suspensión del plazo para la interposición del recurso. El cómputo del plazo se reanudará una vez hayan sido entregadas las copias solicitadas.»
    Result: working days still left of the `term` once the copies are delivered; `none`: asked too late, and nothing stopped. The term is five days in a fast trial, which follows the same article. -/
def daysLeftAfterCopies (term askedOnDay : Nat) : Option Nat := if askedOnDay ≤ 3 then some (term - askedOnDay) else none
theorem copies_cases : daysLeftAfterCopies 10 2 = some 8 ∧ daysLeftAfterCopies 5 3 = some 2 ∧ daysLeftAfterCopies 10 4 = none := by decide

/-- Days to appear before the Supreme Court. [LECRIM art. 859] «dentro del término improrrogable de 15 días, si se refiere a resoluciones dictadas por Tribunales con sede en la Península; de 20 días, si tienen sede en la Comunidad Autónoma de las Illes Balears y de 30, si tienen sede en la Comunidad Autónoma de Canarias o en las ciudades autónomas de Ceuta o Melilla» -/
inductive Seat where | peninsula | balearic | canariesCeutaMelilla
  deriving DecidableEq, Repr
def Seat.days : Seat → Nat | .peninsula => 15 | .balearic => 20 | .canariesCeutaMelilla => 30

/-- Where a judgment can still go.
    [LECRIM art. 846-ter] «las sentencias dictadas por las Audiencias Provinciales o la Sala de lo Penal de la Audiencia Nacional en primera instancia son recurribles en apelación ante las Salas de lo Civil y Penal de los Tribunales Superiores de Justicia de su territorio»
    [LECRIM art. 846-bis-a] «Las sentencias dictadas, en el ámbito de la Audiencia Provincial y en primera instancia, por el Magistrado-Presidente del Tribunal del Jurado, serán apelables para ante la Sala de lo Civil y Penal del Tribunal Superior de Justicia de la correspondiente Comunidad Autónoma.»
    [LECRIM art. 847] «Por infracción de ley y por quebrantamiento de forma contra: 1.º Las sentencias dictadas en única instancia o en apelación por la Sala de lo Civil y Penal de los Tribunales Superiores de Justicia.» «Por infracción de ley del motivo previsto en el número 1.º del artículo 849 contra las sentencias dictadas en apelación por las Audiencias Provinciales» «Quedan exceptuadas aquellas que se limiten a declarar la nulidad de las sentencias recaídas en primera instancia.»
    [LECRIM art. 977] «Contra la sentencia que se dicte en segunda instancia no habrá lugar a recurso alguno.»
    [LECRIM art. 790] «La sentencia dictada por el Juez de lo Penal es apelable ante la Audiencia Provincial correspondiente» -/
inductive Appeal where | provincialCourt | highCourt
  deriving DecidableEq, Repr
inductive Cassation where | none | onlySubstantiveLaw | lawAndForm
  deriving DecidableEq, Repr
def Court.appeal : Court → Appeal | .investigatingSection | .criminalSection => .provincialCourt | .provincialCourt | .jury => .highCourt
/-- `onlyAnnuls`: the judgment on appeal does no more than annul that of the first court. -/
def Court.cassation (onlyAnnuls : Bool) (c : Court) : Cassation :=
  if onlyAnnuls then .none else match c with | .investigatingSection => .none | .criminalSection => .onlySubstantiveLaw | .provincialCourt | .jury => .lawAndForm

/-- Every judgment has one appeal; only light offences, and mere annulments, end there. -/
theorem light_offence_ends_on_appeal (c : Court) (n : Bool) : c.cassation n = .none ↔ n = true ∨ c = .investigatingSection := by cases c <;> cases n <;> decide

/-- What the court of appeal can do for the accuser who says that the evidence was misjudged.
    [LECRIM art. 792] «La sentencia de apelación no podrá condenar al encausado que resultó absuelto en primera instancia ni agravar la sentencia condenatoria que le hubiera sido impuesta por error en la apreciación de las pruebas en los términos previstos en el tercer párrafo del artículo 790.2. No obstante, la sentencia, absolutoria o condenatoria, podrá ser anulada» -/
inductive OnAppeal where | upheld | convictedOrRaised | annulledAndTriedAgain
  deriving DecidableEq, Repr
def possibleForAccuser (errorInEvidence : Bool) : List OnAppeal := if errorInEvidence then [.upheld, .annulledAndTriedAgain] else [.upheld, .convictedOrRaised, .annulledAndTriedAgain]
theorem no_conviction_on_paper : .convictedOrRaised ∉ possibleForAccuser true := by decide

/-! ## The trial -/

/-- The accusation is the ceiling. [LECRIM art. 789] «La sentencia no podrá imponer pena más grave de la solicitada por las acusaciones, ni condenar por delito distinto cuando éste conlleve una diversidad de bien jurídico protegido o mutación sustancial del hecho enjuiciado, salvo que alguna de las acusaciones haya asumido el planteamiento previamente expuesto por el Juez o Tribunal» -/
def judgmentWithin (imposed : Nat) (asked : List Nat) (otherOffence substantialChange takenUpByAccuser : Bool) : Prop :=
  (∃ a ∈ asked, imposed ≤ a) ∧ (otherOffence = true → substantialChange = true → takenUpByAccuser = true)
instance (i : Nat) (l : List Nat) (a b c : Bool) : Decidable (judgmentWithin i l a b c) := inferInstanceAs (Decidable (_ ∧ _))

theorem without_accuser_no_penalty (i : Nat) (a b c : Bool) : ¬ judgmentWithin i [] a b c := by rintro ⟨⟨_, h, _⟩, _⟩; cases h

/-- The reform of 2025 binds only the cases opened since. For the older ones the former wording of arts. 786 and 787 goes on: absence without the ceiling of five years on the sum, agreement on six years of prison at most.
    [LO:2025:1 art. dt-9] «Las previsiones recogidas por la presente ley serán aplicables exclusivamente a los procedimientos incoados con posterioridad a su entrada en vigor.»
    In force since 3 April 2025; reading adopted: that day counts among the new ones. -/
def underReform (opened : Date) : Prop := ⟨2025, 4, 3⟩ ≤ opened
instance (d : Date) : Decidable (underReform d) := inferInstanceAs (Decidable (_ ≤ _))

/-- Trial without the accused; the defence lawyer must be there in any case. [LECRIM art. 787] «La celebración del juicio oral requiere preceptivamente la asistencia de la persona acusada y del abogado o abogada defensor.» «La ausencia injustificada de la persona acusada que hubiera sido citada personalmente, o en el domicilio o en la persona a que se refiere el artículo 775, no será causa de suspensión del juicio oral si el juez, la jueza o el tribunal, a solicitud del Ministerio Fiscal o de la parte acusadora, y oída la defensa, estima que existen elementos suficientes para el enjuiciamiento» «Que la pena más grave solicitada no exceda de dos años de privación de libertad, que no exceda de seis años si se trata de pena de distinta
    naturaleza o que se trate de pena de multa cualquiera que sea su cuantía o duración. b) Que, en todo caso, tratándose de penas privativas de libertad, la suma total de las penas solicitadas no exceda de cinco años.» -/
def trialInAbsence (opened : Date) (lawyerPresentAndHeard summoned unjustified askedByAccuser : Bool) (enough : Finding) (prisonAsked otherAsked : List Nat) : Prop :=
  lawyerPresentAndHeard = true ∧ summoned = true ∧ unjustified = true ∧ askedByAccuser = true ∧ enough.isEstablished = true
  ∧ (∀ p ∈ prisonAsked, p ≤ years 2) ∧ (∀ o ∈ otherAsked, o ≤ years 6) ∧ (underReform opened → prisonAsked.foldr (· + ·) 0 ≤ years 5)
instance (d : Date) (h a b c : Bool) (e : Finding) (l m : List Nat) : Decidable (trialInAbsence d h a b c e l m) := inferInstanceAs (Decidable (_ ∧ _))

/-- Three requests of two years each are too much together, though none is alone; in a case of 2024 they are not. -/
theorem absence_sum :
    trialInAbsence ⟨2025, 9, 1⟩ true true true true .established [years 2, years 2] [] ∧ ¬ trialInAbsence ⟨2025, 9, 1⟩ true true true true .established [years 2, years 2, years 2] []
    ∧ trialInAbsence ⟨2024, 9, 1⟩ true true true true .established [years 2, years 2, years 2] [] := by decide

/-- Articles that say when a trial can be held in absence, since 3 April 2025. -/
def absenceRules : List Nat := [787]

/-- FINDING: art. 793.1 has the judgment, and the right to seek its annulment, notified to those convicted in absence under the second paragraph of art. 786.1; the reform of 2025 moved that rule to art. 787 and put in art. 786 the calendar of the trials. The right itself, in art. 793.2, does not depend on the reference.
    [LECRIM art. 793] «el que hubiere sido condenado en ausencia conforme a lo dispuesto en el párrafo segundo del apartado 1 del artículo 786» -/
theorem annulment_points_to_empty_place : 786 ∉ absenceRules := by decide

/-! ## Judgment by agreement -/

/-- An agreement on the penalty in the abbreviated procedure.
    [LECRIM art. 787-ter] «Antes de iniciarse la práctica de la prueba, la defensa, con la conformidad del acusado presente, podrá pedir al juez, jueza o tribunal que proceda a dictar sentencia de conformidad con el escrito de acusación que contenga pena de mayor gravedad, o con el que se presentara en ese acto, que no podrá referirse a hecho distinto, ni contener calificación más grave que la del escrito de acusación anterior.» «Si a partir de la descripción de los hechos aceptada por todas las partes, el juez, la jueza o el tribunal entendiere que la calificación
    aceptada es correcta y que la pena es procedente según dicha calificación, dictará sentencia de conformidad.» «También podrá acordar la continuación del juicio cuando, no obstante la conformidad de la persona acusada, su defensor o defensora lo considere necesario y el juez, la jueza o el tribunal estime fundada su petición. El letrado o la letrada facilitará por escrito a la persona a quien defiende la información sobre el acuerdo alcanzado.» -/
structure PleaAgreement where
  beforeEvidence : Bool
  accusedAgreesPresent : Bool
  freeAndInformed : Finding
  /-- The accusation accepted is the gravest, or a new one of all accusers. -/
  gravestOrNewAccusation : Bool
  sameFacts : Bool
  graverThanBefore : Bool
  classificationCorrect : Finding
  penaltyLawful : Bool
  opened : Date
  /-- The prison agreed, in penalty days. -/
  prison : Nat
  defenceInsistsOnTrial : Finding
  deriving DecidableEq, Repr

/-- For cases opened since 3 April 2025 the article names no upper limit by the penalty: only the correctness of the penalty is checked. For older ones the limit was six years of prison. The same rules hold for an agreement at the preliminary hearing.
    [LECRIM art. 785] «las partes podrán pedir al juez, jueza o tribunal que proceda a dictar sentencia de conformidad con el escrito de acusación que contenga pena de mayor gravedad, o con el que se presentara en ese acto» -/
def PleaAgreement.binds (a : PleaAgreement) : Prop :=
  a.beforeEvidence = true ∧ a.accusedAgreesPresent = true ∧ a.freeAndInformed.isEstablished = true ∧ a.gravestOrNewAccusation = true ∧ a.sameFacts = true
  ∧ a.graverThanBefore = false ∧ a.classificationCorrect.isEstablished = true ∧ a.penaltyLawful = true ∧ a.defenceInsistsOnTrial.isEstablished = false
  ∧ (¬ underReform a.opened → a.prison ≤ years 6)
instance (a : PleaAgreement) : Decidable a.binds := inferInstanceAs (Decidable (_ ∧ _))

/-- Prosecutor and accused cannot agree on a penalty that the Code does not allow for the facts. -/
theorem unlawful_penalty_not_agreed (a : PleaAgreement) (h : a.penaltyLawful = false) : ¬ a.binds := by
  intro b; have := b.2.2.2.2.2.2.2.1; simp_all

/-- Agreement in the trial by jury, which has a ceiling of its own.
    [LO:1995:5 art. 50] «La pena conformada no podrá exceder de seis años de privación de libertad, sola o conjuntamente con las de multa y privación de derechos.» -/
def juryPleaPossible (prison : Nat) : Prop := prison ≤ years 6
instance (n : Nat) : Decidable (juryPleaPossible n) := inferInstanceAs (Decidable (_ ≤ _))

/-- FINDING: the reform of 2025 lifted the ceiling of six years on agreements in the abbreviated procedure and left it in the jury act: seven years can be agreed at the trial before professional judges, and not at the trial before a jury. -/
theorem ceiling_left_for_the_jury :
    (⟨true, true, .established, true, true, false, .established, true, ⟨2026, 1, 12⟩, years 7, .denied⟩ : PleaAgreement).binds ∧ ¬ juryPleaPossible (years 7)
    ∧ ¬ (⟨true, true, .established, true, true, false, .established, true, ⟨2024, 1, 12⟩, years 7, .denied⟩ : PleaAgreement).binds := by decide

/-- [LECRIM art. 787-ter] «Únicamente serán recurribles las sentencias de conformidad cuando no hayan respetado los requisitos o términos de la conformidad, sin que la persona acusada pueda impugnar por razones de fondo su conformidad libremente prestada.» «No vinculan al juez, jueza o tribunal las conformidades sobre la adopción de medidas protectoras» -/
def agreedJudgmentAppealable (termsRespected : Bool) : Bool := !termsRespected

/-- The company agrees through a person appointed for it with a special power, and binds nobody else.
    [LECRIM art. 787-ter] «Cuando la persona acusada sea una persona jurídica, la conformidad deberá prestarla su representante especialmente designado, siempre que cuente con poder especial. Dicha conformidad, que se sujetará a los requisitos enunciados en los apartados anteriores, podrá realizarse con independencia de la posición que adopten las demás personas acusadas, y su contenido no vinculará en el juicio que se celebre en relación con estas.» -/
def companyPlea (speciallyAppointed specialPower : Bool) : Bool := speciallyAppointed && specialPower
theorem general_power_is_not_enough : companyPlea true false = false := rfl

/-! ## Fast trial and its discount -/

/-- [LECRIM art. 795] «delitos castigados con pena privativa de libertad que no exceda de cinco años, o con cualesquiera otras penas, bien sean únicas, conjuntas o alternativas, cuya duración no exceda de diez años, cualquiera que sea su cuantía, siempre que el proceso penal se incoe en virtud de un atestado policial y que la Policía Judicial haya detenido a una persona y la haya puesto a disposición del Juzgado de guardia o que, aun sin detenerla, la haya citado» «Que se trate de delitos flagrantes.» «Que se trate de alguno de los siguientes delitos» «Que se trate de un hecho punible
    cuya instrucción sea presumible que será sencilla. 2. El procedimiento regulado en este Título no será de aplicación a la investigación y enjuiciamiento de aquellos delitos que fueren conexos con otro u otros delitos no comprendidos en el apartado anterior. 3. No se aplicará este procedimiento en aquellos casos en que sea procedente acordar el secreto de las actuaciones» -/
structure FastCase where
  prison : Nat
  other : Nat
  byPoliceReport : Bool
  arrestedOrSummoned : Bool
  flagrant : Bool
  listedOffence : Bool
  simple : Finding
  connectedWithOutside : Bool
  secret : Bool
  deriving DecidableEq, Repr
def FastCase.fast (c : FastCase) : Prop :=
  c.prison ≤ years 5 ∧ c.other ≤ years 10 ∧ c.byPoliceReport = true ∧ c.arrestedOrSummoned = true ∧ (c.flagrant = true ∨ c.listedOffence = true ∨ c.simple.isEstablished = true)
  ∧ c.connectedWithOutside = false ∧ c.secret = false
instance (c : FastCase) : Decidable c.fast := inferInstanceAs (Decidable (_ ∧ _))

/-- The offences of the list, by article, as far as the list names one. Letters i and j are of 3 April 2025.
    [LECRIM art. 795] «i) Delitos de allanamiento de morada del artículo 202 del Código Penal. j) Delitos de usurpación del artículo 245 del Código Penal.» -/
def listedForFastTrial : List Nat := [202, 245, 263, 270, 273, 274, 275, 368]

/-- FINDING: the reform put trespass in a dwelling on the list of the fast trial, before a single judge, and left it on that of the jury. Art. 795 yields to the other special procedures, so that the new letter has little to stand on.
    [LECRIM art. 795] «Sin perjuicio de lo establecido para los demás procesos especiales» -/
theorem trespass_claimed_twice : 202 ∈ listedForFastTrial ∧ juryOffence 202 false true false = true := by decide

/-- Agreed judgment before the court on duty: a third less, even below the minimum of the Code.
    [LECRIM art. 801] «Que no se hubiera constituido acusación particular y el Ministerio Fiscal hubiera solicitado la apertura del juicio oral» «Que los hechos objeto de acusación hayan sido calificados como delito castigado con pena de hasta tres años de prisión, con pena de multa cualquiera que sea su cuantía o con otra pena de distinta naturaleza cuya duración no exceda de 10 años. 3.º Que, tratándose de pena privativa de libertad, la pena solicitada o la suma de las penas solicitadas no supere, reducida en un tercio, los dos años de prisión.» «impondrá la pena solicitada reducida
    en un tercio, aun cuando suponga la imposición de una pena inferior al límite mínimo previsto en el Código Penal»
    With a private accuser it is given in the defence brief: «Si hubiere acusador particular en la causa, el acusado podrá, en su escrito de defensa, prestar su conformidad con la más grave de las acusaciones según lo previsto en los apartados anteriores.» -/
def reducedByThird (d : Nat) : Nat := d - d / 3
def dutyCourtPlea (statutoryPrison statutoryOther : Nat) (asked : List Nat) : Prop :=
  statutoryPrison ≤ years 3 ∧ statutoryOther ≤ years 10 ∧ reducedByThird (asked.foldr (· + ·) 0) ≤ years 2
instance (a b : Nat) (l : List Nat) : Decidable (dutyCourtPlea a b l) := inferInstanceAs (Decidable (_ ∧ _))

/-- For one offence the third condition adds nothing: whoever can plead there gets two years at most, the limit for a suspended sentence. It bites only on several penalties together. -/
theorem third_condition_only_for_several (s o a : Nat) (h : s ≤ years 3) (ho : o ≤ years 10) (ha : a ≤ s) : dutyCourtPlea s o [a] := by
  refine ⟨h, ho, ?_⟩
  simp only [List.foldr, reducedByThird, years] at *; omega

/-- Drink driving with the least prison of the law, three months, comes to two: under the least prison of the Code, so it must be replaced. -/
theorem below_the_minimum : reducedByThird (months 3) = months 2 ∧ (replacement (reducedByThird (months 3))).isSome := by decide

/-- Rules of the Criminal Code on suspension after 2015, by article and what art. 801 seeks in them. -/
inductive SuspensionRule where | damages | addiction
  deriving DecidableEq, Repr
def placeInCode : SuspensionRule → Nat × Nat | .damages => (80, 2) | .addiction => (80, 5)
def placeIn801 : SuspensionRule → Nat × Nat | .damages => (81, 3) | .addiction => (87, 1)

/-- FINDING: art. 801.3, on the suspension granted by the court on duty, cites the Code as it was before 2015. The commitment to pay the damages and the certificate of treatment are now in art. 80, and arts. 81 and 87 speak of other things.
    [LECRIM art. 801] «a los efectos de lo dispuesto en el artículo 81.3.ª del Código Penal» «en los casos en que de conformidad con el artículo 87.1.1.ª del Código Penal» -/
theorem stale_references (r : SuspensionRule) : placeIn801 r ≠ placeInCode r := by cases r <;> decide

/-! ## Penalty by accepted decree -/

/-- [LECRIM art. 803-bis-a] «Que el delito esté castigado con pena de multa o de trabajos en beneficio de la comunidad o con pena de prisión que no exceda de un año y que pueda ser suspendida de conformidad con lo dispuesto en el artículo 80 del Código Penal, con o sin privación del derecho a conducir vehículos a motor y ciclomotores. 2.º Que el Ministerio Fiscal entienda que la pena en concreto aplicable es la pena de multa o trabajos en beneficio de la comunidad» «Que no esté personada acusación popular o particular en la causa.»
    `otherPenalty`: the law threatens something besides, other than the loss of the right to drive. -/
def decreePossible (prison : Nat) (otherPenalty suspendable fineOrWorkIntended otherAccuser duringInvestigation : Bool) : Prop :=
  prison ≤ years 1 ∧ otherPenalty = false ∧ (prison = 0 ∨ suspendable = true) ∧ fineOrWorkIntended = true ∧ otherAccuser = false ∧ duringInvestigation = true
instance (a : Nat) (o b c d e : Bool) : Decidable (decreePossible a o b c d e) := inferInstanceAs (Decidable (_ ∧ _))

/-- [LECRIM art. 803-bis-c] «reducida hasta en un tercio respecto de la legalmente prevista, aun cuando suponga la imposición de una pena inferior al límite mínimo previsto en el Código Penal»
    [LECRIM art. 803-bis-h] «Si el encausado no comparece o rechaza la propuesta del Ministerio Fiscal, total o parcialmente en lo relativo a las penas o a la restitución o indemnización, quedará la misma sin efecto.»
    [LECRIM art. 803-bis-e] «Si el Juzgado de Instrucción no autoriza el decreto, éste quedará sin efecto.» -/
def decreeBinds (authorized appearsWithLawyer acceptsPenalties acceptsDamages understands : Bool) : Bool := authorized && appearsWithLawyer && acceptsPenalties && acceptsDamages && understands

theorem partial_acceptance_is_none (j a u : Bool) : decreeBinds j a true false u = false := by cases j <;> cases a <;> cases u <;> rfl

/-! ## Light offences -/

/-- The case can be dropped. [LECRIM art. 963] «El delito leve denunciado resulte de muy escasa gravedad a la vista de la naturaleza del hecho, sus circunstancias, y las personales del autor, y b) no exista un interés público relevante en la persecución del hecho. En los delitos leves patrimoniales, se entenderá que no existe interés público relevante en su persecución cuando se hubiere procedido a la reparación del daño y no exista denuncia del perjudicado.» -/
def droppedForSlightness (prosecutorAsks : Bool) (verySlight noPublicInterest : Finding) (property repaired complaint : Bool) : Bool :=
  prosecutorAsks && verySlight.isEstablished && (noPublicInterest.isEstablished || (property && repaired && !complaint))

/-- Lawyer needed. [LECRIM art. 967] «para el enjuiciamiento de delitos leves que lleven aparejada pena de multa cuyo límite máximo sea de al menos seis meses, se aplicarán las reglas generales de defensa y representación» -/
def lawyerNeededForLight (maxFine : Nat) : Prop := months 6 ≤ maxFine
instance (n : Nat) : Decidable (lawyerNeededForLight n) := inferInstanceAs (Decidable (_ ≤ _))

/-- A small theft can be defended alone, occupying an empty flat cannot. -/
theorem lawyer_cases : ¬ lawyerNeededForLight (months 3) ∧ lawyerNeededForLight (months 6) := by decide

/-! ## Reopening a final judgment -/

/-- [LECRIM art. 954] «Cuando haya sido condenada una persona en sentencia penal firme que haya valorado como prueba un documento o testimonio declarados después falsos» «Cuando sobre el mismo hecho y encausado hayan recaído dos sentencias firmes. d) Cuando después de la sentencia sobrevenga el conocimiento de hechos o elementos de prueba, que, de haber sido aportados, hubieran determinado la absolución o una condena menos grave.» -/
inductive Reopening where | falseEvidence | corruptJudge | twoJudgments | newFactsForAcquittalOrLess | contraryPreliminaryDecision | europeanCourt | newFactsAgainstAcquitted
  deriving DecidableEq, Repr
def Reopening.allowed (r : Reopening) : Bool := r != .newFactsAgainstAcquitted

/-- New evidence never reopens an acquittal. -/
theorem acquittal_is_final : Reopening.newFactsAgainstAcquitted.allowed = false := rfl

end SpanishLaw.Criminal.Procedure
