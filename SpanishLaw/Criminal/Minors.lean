import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Punishment

/-!
# Criminal liability of minors

COVERS LO:2000:5 1, 3, 5, 7-11, 14, 15, 17-19, 28, 40, 41, 47, 61
COVERS LO:1995:10 19, 69
LEFT OUT LO:1995:10 192: supervised freedom and disqualifications of adults
LEFT OUT LO:2000:5 5, 7, 14, 17, 18, 19, 28, 40, 41, 47, 61: hearings, reports of the technical team, content of the measures, change to a prison before 21, and paragraphs beyond the words quoted
LEFT OUT LO:2000:5 9, 11: the choice of the measure within the ceilings; those exempt for mental reasons, who can only get therapeutic measures
LEFT OUT LO:2000:5 2, 4, 6, 12, 13, 16: organs, rights of victims, joinder and change of the measure
-/

namespace SpanishLaw.Criminal.Minors

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Age -/

inductive Regime where | protection | minorsLaw | criminalCode
  deriving DecidableEq, Repr

/-- The age at the time of the act decides, whatever the age at the trial.
    [LO:2000:5 art. 1] «Esta Ley se aplicará para exigir la responsabilidad de las personas mayores de catorce años y menores de dieciocho por la comisión de hechos tipificados como delitos o faltas en el Código Penal o las leyes penales especiales.»
    [LO:2000:5 art. 3] «menor de catorce años, no se le exigirá responsabilidad con arreglo a la presente Ley, sino que se le aplicará lo dispuesto en las normas sobre protección de menores»
    [LO:2000:5 art. 5] «Las edades indicadas en el articulado de esta Ley se han de entender siempre referidas al momento de la comisión de los hechos»
    [LO:1995:10 art. 19] «Los menores de dieciocho años no serán responsables criminalmente con arreglo a este Código.»
    Reading adopted: over fourteen means the fourteenth birthday has come. -/
def regime (birth act : Date) : Regime :=
  let a := completedAgeYears birth act
  if a < 14 then .protection else if a < 18 then .minorsLaw else .criminalCode

theorem eve_and_birthday :
    regime ⟨2010, 5, 6⟩ ⟨2024, 5, 5⟩ = .protection ∧ regime ⟨2010, 5, 6⟩ ⟨2024, 5, 6⟩ = .minorsLaw ∧ regime ⟨2008, 5, 6⟩ ⟨2026, 5, 5⟩ = .minorsLaw ∧ regime ⟨2008, 5, 6⟩ ⟨2026, 5, 6⟩ = .criminalCode := by decide

/-- FINDING: art. 69 of the Code opens the law of minors to those between eighteen and twenty-one in the cases which that law lays down. That law applies to nobody who was eighteen at the time of the act, so the article has no case.
    [LO:1995:10 art. 69] «Al mayor de dieciocho años y menor de veintiuno que cometa un hecho delictivo, podrán aplicársele las disposiciones de la ley que regule la responsabilidad penal del menor en los casos y con los requisitos que ésta disponga.» -/
theorem young_adults_have_no_case (birth act : Date) (h : 18 ≤ completedAgeYears birth act) : regime birth act ≠ .minorsLaw := by
  simp only [regime]; split
  · simp
  · split
    · omega
    · simp

/-! ## Measures -/

inductive Measure where
  | closed | semiOpen | open_ | therapeutic | outpatient | dayCentre | weekends | supervisedFreedom | noContact | otherFamily | communityWork | educationalTasks | admonition | licences | absoluteDisqualification
  deriving DecidableEq, Repr

/-- Whether it takes liberty away, for the ceiling of the adult penalty. [LO:2000:5 art. 8] «Tampoco podrá exceder la duración de las medidas privativas de libertad contempladas en el artículo 7.1.ª), b), c), d) y g), en ningún caso, del tiempo que hubiera durado la pena privativa de libertad que se le hubiere impuesto por el mismo hecho, si el sujeto, de haber sido mayor de edad, hubiera sido declarado responsable» -/
def Measure.custodial : Measure → Bool | .closed | .semiOpen | .open_ | .therapeutic | .weekends => true | _ => false

/-- [LO:2000:5 art. 7] «Prestaciones en beneficio de la comunidad. La persona sometida a esta medida, que no podrá imponerse sin su consentimiento, ha de realizar las actividades no retribuidas que se le indiquen» -/
def Measure.needsConsent (m : Measure) : Bool := m == .communityWork

inductive Gravity where | light | lessGrave | grave
  deriving DecidableEq, Repr

structure Act where
  /-- Fourteen or fifteen; otherwise sixteen or seventeen. -/
  under16 : Bool
  gravity : Gravity
  violenceOrRiskToLife : Finding
  inGroupOrBand : Bool
  negligent : Bool
  /-- Homicide, murder, the graver sexual assaults, terrorism, or an offence with fifteen years of prison or more. -/
  listed : Bool
  extremeGravity : Finding
  repeatOffender : Bool
  deriving DecidableEq, Repr

/-- When the closed regime is open to the judge.
    [LO:2000:5 art. 9] «La medida de internamiento en régimen cerrado sólo podrá ser aplicable cuando: a) Los hechos estén tipificados como delito grave por el Código Penal o las leyes penales especiales. b) Tratándose de hechos tipificados como delito menos grave, en su ejecución se haya empleado violencia o intimidación en las personas o se haya generado grave riesgo para la vida o la integridad física de las mismas. c) Los hechos tipificados como delito se cometan en grupo» «Las acciones u omisiones imprudentes no podrán ser sancionadas con medidas de internamiento
    en régimen cerrado.» -/
def Act.serious (a : Act) : Bool := a.gravity == .grave || (a.gravity == .lessGrave && (a.violenceOrRiskToLife.isEstablished || a.inGroupOrBand))
def Act.closedPossible (a : Act) : Bool := a.serious && !a.negligent

/-- [LO:2000:5 art. 10] «cuando el hecho revista extrema gravedad, el Juez deberá imponer una medida de internamiento en régimen cerrado de uno a seis años, complementada sucesivamente con otra medida de libertad vigilada con asistencia educativa hasta un máximo de cinco años» «se entenderán siempre supuestos de extrema gravedad aquellos en los que se apreciara reincidencia» -/
def Act.closedCompulsory (a : Act) : Bool := a.listed || (!a.under16 && a.closedPossible && (a.extremeGravity.isEstablished || a.repeatOffender))

/-- Longest closed or other timed measure, in months.
    Custody before judgment counts in it. For a listed offence it is the closed regime. For a light one it is the general figure: see `allows` and `ceiling`.
    [LO:2000:5 art. 9] «Cuando los hechos cometidos sean calificados de falta, sólo se podrán imponer las medidas de libertad vigilada hasta un máximo de seis meses» «La duración de las medidas no podrá exceder de dos años»
    [LO:2000:5 art. 10] «si al tiempo de cometer los hechos el menor tuviere catorce o quince años de edad, la medida podrá alcanzar tres años de duración» «si al tiempo de cometer los hechos el menor tuviere dieciséis o diecisiete años de edad, la duración máxima de la medida será de seis años» «una medida de internamiento en régimen cerrado de uno a cinco años de duración, complementada en su caso por otra medida de libertad vigilada de hasta tres años» «una medida de internamiento en régimen cerrado de uno a ocho años de duración, complementada en su caso por otra
    de libertad vigilada con asistencia educativa de hasta cinco años» -/
def Act.maxMonths (a : Act) : Nat :=
  if a.listed then (if a.under16 then 60 else 96)
  else match a.gravity with
    | .light => 6
    | _ => if a.serious then (if a.under16 then 36 else 72) else 24

/-- [LO:2000:5 art. 9] «permanencia de fin de semana hasta un máximo de cuatro fines de semana, prestaciones en beneficio de la comunidad hasta cincuenta horas» «no podrá superar las cien horas. La medida de permanencia de fin de semana no podrá superar los ocho fines de semana»
    [LO:2000:5 art. 10] «dicho máximo será de ciento cincuenta horas, y de doce fines de semana» «de doscientas horas de prestaciones en beneficio de la comunidad o permanencia de dieciséis fines de semana» -/
def Act.maxHoursAndWeekends (a : Act) : Nat × Nat :=
  if a.gravity = .light then (50, 4) else if a.serious then (if a.under16 then (150, 12) else (200, 16)) else (100, 8)

/-- Which measures the act opens.
    [LO:2000:5 art. 9] «sólo se podrán imponer las medidas de libertad vigilada hasta un máximo de seis meses, amonestación, permanencia de fin de semana hasta un máximo de cuatro fines de semana, prestaciones en beneficio de la comunidad hasta cincuenta horas, privación del permiso de conducir o de otras licencias administrativas hasta un año, la prohibición de aproximarse o comunicarse con la víctima o con aquellos de sus familiares u otras personas que determine el Juez hasta seis meses, y la realización de tareas socio-educativas hasta seis meses»
    Absolute disqualification only for terrorism: `terrorismDisqualification`. -/
def Act.allows (a : Act) (m : Measure) : Bool :=
  if a.gravity = .light && !a.listed then m ∈ [.supervisedFreedom, .admonition, .weekends, .communityWork, .licences, .noContact, .educationalTasks]
  else match m with
    | .closed => a.listed || a.closedPossible
    | .absoluteDisqualification => false
    | _ => true

/-- No internment of any kind for a light offence, not even in the open regime. -/
theorem light_offence_no_internment (a : Act) (g : a.gravity = .light) (l : a.listed = false) (m : Measure) (h : m ∈ [Measure.closed, .semiOpen, .open_, .therapeutic]) :
    a.allows m = false := by
  cases m <;> simp_all [Act.allows]

/-- Extra years of supervised freedom after the closed regime. -/
def Act.supervisedAfter (a : Act) : Nat := if !a.closedCompulsory then 0 else if a.listed && a.under16 then 3 else 5

/-- The older group never has a lower ceiling than the younger. -/
theorem older_not_lower (a : Act) : ({ a with under16 := true } : Act).maxMonths ≤ ({ a with under16 := false } : Act).maxMonths := by
  have hs : ∀ b, ({ a with under16 := b } : Act).serious = a.serious := fun _ => rfl
  simp only [Act.maxMonths, hs]
  cases a.listed <;> cases a.gravity <;> cases a.serious <;> simp

/-- Never the closed regime for negligence alone, nor for a light offence outside the list. -/
theorem closed_excluded (a : Act) (h : a.negligent = true ∨ a.gravity = .light) (l : a.listed = false) : a.closedPossible = false ∧ a.closedCompulsory = false := by
  have : a.closedPossible = false := by
    rcases h with h | h
    · simp [Act.closedPossible, h]
    · have hs : a.serious = false := by simp only [Act.serious, h]; rfl
      simp [Act.closedPossible, hs]
  exact ⟨this, by simp [Act.closedCompulsory, this, l]⟩

/-- The three ceilings together: the law, what was asked, and for custody what an adult would have got. In months, so not for weekends and hours; nothing for a measure the act does not open.
    A licence can be taken for a year for a light offence too.
    [LO:2000:5 art. 8] «El Juez de Menores no podrá imponer una medida que suponga una mayor restricción de derechos ni por un tiempo superior a la medida solicitada por el Ministerio Fiscal o por el acusador particular.» -/
def Act.ceiling (a : Act) (m : Measure) (asked adultMonths : Nat) : Nat :=
  let law := if !a.allows m then 0 else if m = .licences && a.gravity = .light then 12 else a.maxMonths
  if m.custodial then min law (min asked adultMonths) else min law asked

theorem ceiling_cases :
    let a : Act := ⟨false, .light, .denied, false, false, false, .denied, false⟩
    a.ceiling .closed 12 12 = 0 ∧ a.ceiling .licences 18 0 = 12 ∧ a.ceiling .supervisedFreedom 18 0 = 6 := by decide

theorem never_worse_than_adult (a : Act) (m : Measure) (h : m.custodial = true) (asked adult : Nat) : a.ceiling m asked adult ≤ adult ∧ a.ceiling m asked adult ≤ asked := by
  simp only [Act.ceiling, h, ite_true]; omega

/-- FINDING: a minor of sixteen who for the second time takes part in an attempted theft by a group must get at least one year in the closed regime, since a repeated offence always counts as of extreme gravity. No custody may last longer than an adult's, and for that attempt an adult gets less than six months of prison, one degree at least below the six to eighteen of art. 234 of the Code. The least that the law orders is more than the most it allows, and neither article gives way to the other in words, though art. 8 says of its own ceiling that it holds in every case.
    [LO:2000:5 art. 8] «en ningún caso, del tiempo que hubiera durado la pena privativa de libertad que se le hubiere impuesto por el mismo hecho» -/
theorem compulsory_year_beyond_the_ceiling :
    let a : Act := ⟨false, .lessGrave, .denied, true, false, false, .denied, true⟩
    a.closedCompulsory = true ∧ a.ceiling .closed 12 6 < 12 := by decide

/-- Years of absolute disqualification beyond the internment, for terrorism. [LO:2000:5 art. 10] «En el caso de que el delito cometido sea alguno de los comprendidos en los artículos 571 a 580 del Código Penal, el Juez, sin perjuicio de las demás medidas que correspondan con arreglo a esta Ley, también impondrá al menor una medida de inhabilitación absoluta por un tiempo superior entre cuatro y quince años al de la duración de la medida de internamiento en régimen cerrado impuesta» -/
def terrorismDisqualification (internmentYears : Nat) : Nat × Nat := (internmentYears + 4, internmentYears + 15)

/-! ## Several offences -/

/-- One case or connected offences: the general ceilings stay, except with a listed offence. [LO:2000:5 art. 11] «la medida de internamiento en régimen cerrado podrá alcanzar una duración máxima de diez años para los mayores de dieciséis años y de seis años para los menores de esa edad, sin perjuicio de la medida de libertad vigilada que, de forma complementaria, corresponda imponer con arreglo a dicho artículo» -/
def connectedMax (a : Act) : Nat := if a.listed then (if a.under16 then 72 else 120) else a.maxMonths

/-- Measures of one kind from different judgments. [LO:2000:5 art. 47] «refundirá dichas medidas en una sola, sumando la duración de las mismas, hasta el límite del doble de la más grave de las refundidas» -/
def merged (ms : List Nat) : Nat := min (ms.foldr (· + ·) 0) (2 * ms.foldr max 0)

theorem merging_cases : merged [12, 6] = 18 ∧ merged [12, 10, 9] = 24 ∧ merged [24] = 24 := by decide
theorem merged_at_most_double (ms : List Nat) : merged ms ≤ 2 * ms.foldr max 0 := Nat.min_le_right _ _

/-! ## Limitation -/

inductive LimitationClass where | asInCode | over10Years | otherGrave | lessGrave | light
  deriving DecidableEq, Repr

/-- Months to limitation; `none`: the rules of the Criminal Code apply.
    [LO:2000:5 art. 15] «Con arreglo a las normas contenidas en el Código Penal, cuando se trate de los hechos delictivos tipificados en los artículos 138, 139, 179, 180 y 571 a 580 del Código Penal o cualquier otro sancionado en el Código Penal o en las leyes penales especiales con pena de prisión igual o superior a quince años. 2.º A los cinco años, cuando se trate de un delito grave sancionado en el Código Penal con pena superior a diez años. 3.º A los tres años, cuando se trate de cualquier otro delito grave. 4.º Al año, cuando se trate de un delito menos grave. 5.º A los tres meses,
    cuando se trate de una falta.»
    [LO:2015:1 art. da-2] «Las menciones contenidas en las leyes procesales a las faltas se entenderán referidas a los delitos leves.» Reading adopted: the law of minors counts among them. -/
def LimitationClass.months : LimitationClass → Option Nat | .asInCode => none | .over10Years => some 60 | .otherGrave => some 36 | .lessGrave => some 12 | .light => some 3

/-- Class of an offence by article and longest prison in penalty days. `graveOtherwise`: grave through another penalty than prison. -/
def limitationClass (article : Nat) (maxPrison : Nat) (light graveOtherwise : Bool) : LimitationClass :=
  if article ∈ [138, 139, 179, 180] ∨ (571 ≤ article ∧ article ≤ 580) ∨ years 15 ≤ maxPrison then .asInCode
  else if light then .light
  else if years 10 < maxPrison then .over10Years else if years 5 < maxPrison ∨ graveOtherwise = true then .otherGrave else .lessGrave

/-- Offences of the list for the compulsory closed regime. [LO:2000:5 art. 10] «Cuando el hecho sea constitutivo de alguno de los delitos tipificados en los artículos 138, 139, 178, apartados 2 y 3, 179, 180, 181, apartados 2, 4, 5 y 6, y 571 a 580 del Código Penal, o de cualquier otro delito que tenga señalada en dicho Código o en las leyes penales especiales pena de prisión igual o superior a quince años» -/
def compulsoryArticle (article paragraph : Nat) : Bool :=
  article ∈ [138, 139, 179, 180] || (article == 178 && paragraph ∈ [2, 3]) || (article == 181 && paragraph ∈ [2, 4, 5, 6]) || (571 ≤ article && article ≤ 580)

/-- FINDING: the reforms that put the violent sexual assault of art. 178.3, one to five years of prison for an adult, on the list of the compulsory closed regime did not touch the list for limitation. For art. 179 the times of the Code apply; for art. 178.3, with the same measure of up to eight years, the short ones of this law:
    one year if the prison decides the class, three if the disqualification that art. 192.3 adds makes the offence grave. Art. 192.3 itself speaks of less grave offences among those it burdens, which is for the first. When the time begins for a victim under eighteen (art. 132 of the Code) is not modelled here.
    [LO:1995:10 art. 192] «por un tiempo superior entre cinco y veinte años al de la duración de la pena de privación de libertad impuesta en la sentencia si el delito fuera grave, y entre dos y veinte años si fuera menos grave» -/
theorem assault_outside_the_limitation_list :
    compulsoryArticle 178 3 = true ∧ compulsoryArticle 179 1 = true ∧ (limitationClass 179 (years 12) false false).months = none
    ∧ (limitationClass 178 (years 5) false false).months = some 12 ∧ (limitationClass 178 (years 5) false true).months = some 36 := by decide

/-- A shoplifting by a minor is over in three months, by an adult in a year. -/
theorem light_offence_three_months : (limitationClass 234 0 true false).months = some 3 := by decide

/-- [LO:2000:5 art. 15] «Las medidas que tengan una duración superior a los dos años prescribirán a los tres años. Las restantes medidas prescribirán a los dos años, excepto la amonestación, las prestaciones en beneficio de la comunidad y la permanencia de fin de semana, que prescribirán al año.» -/
def measureLapsesYears (m : Measure) (mths : Nat) : Nat :=
  if 24 < mths then 3 else if m = .admonition ∨ m = .communityWork ∨ m = .weekends then 1 else 2

/-! ## Arrest, dropping the case, custody before judgment -/

/-- Hours. [LO:2000:5 art. 17] «dentro del plazo máximo de veinticuatro horas, el menor detenido deberá ser puesto en libertad o a disposición del Ministerio Fiscal» «dentro de las cuarenta y ocho horas a partir de la detención» -/
def policeHours : Nat := 24
def prosecutorHours : Nat := 48

/-- Statement of an arrested minor. [LO:2000:5 art. 17] «Toda declaración del detenido, se llevará a cabo en presencia de su letrado y de aquéllos que ejerzan la patria potestad, tutela o guarda del menor -de hecho o de derecho-, salvo que, en este último caso, las circunstancias aconsejen lo contrario. En defecto de estos últimos la declaración se llevará a cabo en presencia del Ministerio Fiscal, representado por persona distinta del instructor del expediente.» -/
def statementValid (lawyer parentOrGuardian otherProsecutor : Bool) : Bool := lawyer && (parentOrGuardian || otherProsecutor)
theorem parent_does_not_replace_lawyer (a b : Bool) : statementValid false a b = false := rfl

/-- Not opening the case. [LO:2000:5 art. 18] «cuando los hechos denunciados constituyan delitos menos graves sin violencia o intimidación en las personas o faltas» «No obstante, cuando conste que el menor ha cometido con anterioridad otros hechos de la misma naturaleza, el Ministerio Fiscal deberá incoar el expediente» -/
def mayNotOpen (g : Gravity) (violence sameBefore : Bool) : Bool := (g == .light || (g == .lessGrave && !violence)) && !sameBefore

/-- Dropping it after an agreement with the victim. [LO:2000:5 art. 19] «El desistimiento en la continuación del expediente sólo será posible cuando el hecho imputado al menor constituya delito menos grave o falta.» «no tendrá efecto de conciliación, a menos que la víctima lo solicite expresamente y que el menor, además, haya realizado la medida accesoria de educación sexual y de educación para la igualdad» «En los casos en los que la víctima del delito o falta fuere menor de edad o incapaz, el compromiso al que se refiere el presente artículo habrá de ser asumido por el representante legal de la misma, con la
    aprobación del Juez de Menores.» -/
structure Reconciliation where
  gravity : Gravity
  agreedOrRepaired : Bool
  sexualOrGenderViolence : Bool
  victimAskedExpressly : Bool
  educationDone : Bool
  victimMinorOrIncapable : Bool
  representativeAndJudgeApproved : Bool
  deriving DecidableEq, Repr
def Reconciliation.mayEndCase (r : Reconciliation) : Bool :=
  r.gravity != .grave && r.agreedOrRepaired && (!r.sexualOrGenderViolence || (r.victimAskedExpressly && r.educationDone)) && (!r.victimMinorOrIncapable || r.representativeAndJudgeApproved)

/-- An agreement of the parents alone does not bind where the victim is a child. -/
theorem child_victim_needs_judge (r : Reconciliation) (h : r.victimMinorOrIncapable = true) (j : r.representativeAndJudgeApproved = false) : r.mayEndCase = false := by
  simp [Reconciliation.mayEndCase, h, j]

/-- Custody before judgment in months. [LO:2000:5 art. 28] «El tiempo máximo de la medida cautelar de internamiento será de seis meses, y podrá prorrogarse, a instancia del Ministerio Fiscal, previa audiencia del letrado del menor y mediante auto motivado, por otros tres meses como máximo.» -/
def preTrialMonths (extended : Bool) : Nat := if extended then 9 else 6

/-- [LO:2000:5 art. 40] «cuando la medida impuesta no sea superior a dos años de duración, durante un tiempo determinado y hasta un máximo de dos años» «Se exceptúa de la suspensión el pronunciamiento sobre la responsabilidad civil derivada del delito o falta.»
    [LO:2000:5 art. 10] «cuando haya trascurrido, al menos, la mitad de la duración de la medida de internamiento impuesta» -/
def suspensionPossible (imposed served : Nat) (listed16 : Bool) : Prop := imposed ≤ 24 ∧ (listed16 = true → imposed ≤ 2 * served)
instance (a b : Nat) (c : Bool) : Decidable (suspensionPossible a b c) := inferInstanceAs (Decidable (_ ∧ _))
def damagesSuspended : Bool := false

/-- Appeal against the judgment and reform, in days. [LO:2000:5 art. 41] «en el plazo de cinco días a contar desde su notificación» «en el plazo de tres días a partir de la notificación» -/
def appealBy (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified 5
def reformBy (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified 3

/-! ## Coming of age, and the parents' liability -/

inductive ServedIn where | prison | minorsCentre | minorsCentreOrPrison | prisonUnlessExceptional
  deriving DecidableEq, Repr

/-- [LO:2000:5 art. 14] «Cuando el menor a quien se le hubiere impuesto una medida de las establecidas en esta Ley alcanzase la mayoría de edad, continuará el cumplimiento de la medida» «podrá ordenar en auto motivado que su cumplimiento se lleve a cabo en un centro penitenciario» «a quien haya cumplido veintiún años de edad o, habiendo sido impuestas con anterioridad, no hayan finalizado su cumplimiento al alcanzar la persona dicha edad» «ordenará su cumplimiento en centro penitenciario conforme al régimen general previsto en la Ley Orgánica General Penitenciaria, salvo que, excepcionalmente,»
    `alreadyServedInPrison`: «se cumplirá en un centro penitenciario conforme al régimen general previsto en la Ley Orgánica General Penitenciaria siempre que, con anterioridad al inicio de la ejecución de dicha medida, el responsable hubiera cumplido ya, total o parcialmente, bien una pena de prisión impuesta con arreglo al Código Penal, o bien una medida de internamiento ejecutada en un centro penitenciario» -/
def closedServedIn (age : Nat) (alreadyServedInPrison : Bool) : ServedIn := if alreadyServedInPrison then .prison else if age < 18 then .minorsCentre else if age < 21 then .minorsCentreOrPrison else .prisonUnlessExceptional

/-- Who pays the damages. [LO:2000:5 art. 61] «Cuando el responsable de los hechos cometidos sea un menor de dieciocho años, responderán solidariamente con él de los daños y perjuicios causados sus padres, tutores, acogedores y guardadores legales o de hecho, por este orden. Cuando éstos no hubieren favorecido la conducta del menor con dolo o negligencia grave, su responsabilidad podrá ser moderada por el Juez según los casos.» -/
inductive Carer where | parents | guardians | fosterCarers | custodians
  deriving DecidableEq, Repr
def Carer.rank : Carer → Nat | .parents => 0 | .guardians => 1 | .fosterCarers => 2 | .custodians => 3
/-- The first in the order among those there are. -/
def liableWithMinor (cs : List Carer) : Option Carer := [Carer.parents, .guardians, .fosterCarers, .custodians].find? (fun c => decide (c ∈ cs))
def reductionPossible (favouredByIntentOrGraveNegligence : Finding) : Bool := !favouredByIntentOrGraveNegligence.isEstablished

/-- Good parents are liable too; only the amount can be moderated. -/
theorem careful_parents_still_liable (cs : List Carer) (h : .parents ∈ cs) : liableWithMinor cs = some .parents ∧ reductionPossible .denied = true := by
  simp [liableWithMinor, h, reductionPossible, Finding.isEstablished]

/-- Under fourteen this law does not apply, nor does its rule on the parents: their liability is then that of the Civil Code. -/
def parentsUnderThisLaw (birth act : Date) : Bool := regime birth act == .minorsLaw

end SpanishLaw.Criminal.Minors
