import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Punishment

/-!
# End of criminal liability: limitation, pardon and the criminal record

When an offence and a penalty can no longer be pursued, what a complaint does to the time, when a record is cancelled, and what a pardon of the victim or of the Government can do.

COVERS LO:1995:10 130-137
COVERS BOE-A-1870-4759 1-18, 30
LEFT OUT LO:1995:10 130: mergers and sham dissolution of companies are in Criminal/CorporateLiability
LEFT OUT LO:1995:10 132: the interruption by decree of the European Public Prosecutor
LEFT OUT LO:1995:10 33, 92: classes of penalties and release from permanent prison; cited for the gap on permanent prison only
LEFT OUT LO:1995:10 137: records of security measures
LEFT OUT BOE-A-1870-4759 3: exempts from art. 2 the chapters of a repealed Code; what they are today the text does not say
LEFT OUT BOE-A-1870-4759 7, 8, 10, 12, 13, 14, 16, 17: scope and conditions of partial pardons and commutations
-/

namespace SpanishLaw.Criminal.Extinction

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Limitation of offences -/

/-- Never time-barred. [LO:1995:10 art. 131] «Los delitos de lesa humanidad y de genocidio y los delitos contra las personas y bienes protegidos en caso de conflicto armado, salvo los castigados en el artículo 614, no prescribirán en ningún
    caso. Tampoco prescribirán los delitos de terrorismo, si hubieren causado la muerte de una persona.» -/
inductive Special where
  | ordinary | insultOrSlander | crimeAgainstHumanityOrGenocide | armedConflict (onlyArticle614 : Bool) | terrorism (causedDeath : Bool)
  deriving DecidableEq, Repr

def Special.neverBarred : Special → Bool
  | .crimeAgainstHumanityOrGenocide => true
  | .armedConflict only614 => !only614
  | .terrorism death => death
  | _ => false

/-- Years that one penalty of the law asks for, from its longest duration.
    [LO:1995:10 art. 131] «A los veinte años, cuando la pena máxima señalada al delito sea prisión de quince o más años. A los quince, cuando la pena máxima señalada por la ley sea inhabilitación por más de diez años, o prisión por más de diez y menos de quince
    años. A los diez, cuando la pena máxima señalada por la ley sea prisión o inhabilitación por más de cinco años y que no exceda de diez. A los cinco, los demás delitos»
    Reading adopted: permanent prison counts with the first group, though that names a number of years. The day of the offence is not counted. -/
def yearsFor (k : Kind) (longest : Nat) : Nat :=
  match k with
  | .reviewablePermanentPrison => 20
  | .prison => if years 15 ≤ longest then 20 else if years 10 < longest then 15 else if years 5 < longest then 10 else 5
  | .absoluteDisqualification | .specialDisqualification | .animalDisqualification =>
      if years 10 < longest then 15 else if years 5 < longest then 10 else 5
  | _ => 5

def longestOf (penalties : List (Kind × Range)) : Nat := penalties.foldr (fun p m => max (yearsFor p.1 p.2.hi) m) 0

/-- Years after which the offence is time-barred; `none`: never.
    [LO:1995:10 art. 131] «los demás delitos, excepto los delitos leves y los delitos de injurias y calumnias, que prescriben al año. 2. Cuando la pena señalada por la ley fuere compuesta, se estará, para la aplicación de las reglas comprendidas en este artículo, a la que
    exija mayor tiempo para la prescripción.» -/
def limitationYears (penalties : List (Kind × Range)) (s : Special) : Option Nat :=
  if s.neverBarred then none
  else if s = .insultOrSlander ∨ offenceClassOf penalties = some .light then some 1
  else some (max 5 (longestOf penalties))

/-- [LO:1995:10 art. 131] «En los supuestos de concurso de infracciones o de infracciones conexas, el plazo de prescripción será el que corresponda al delito más grave.»
    Reading adopted: the one with the longest time is the most serious; `none` stands for no limit. -/
def connectedLimitation (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (max x y)
  | _, _ => none

/-- A minor offence connected with a serious one lives as long as that one. -/
theorem connected_offence_never_shorter (a b : Nat) : ∃ c, connectedLimitation (some a) (some b) = some c ∧ a ≤ c ∧ b ≤ c :=
  ⟨max a b, rfl, Nat.le_max_left .., Nat.le_max_right ..⟩

/-- A longer penalty of the same kind never shortens the time. -/
theorem limitation_monotone (k : Kind) (a b : Nat) (h : a ≤ b) : yearsFor k a ≤ yearsFor k b := by
  cases k <;> simp only [yearsFor, years] <;> grind

/-- An added penalty (a disqualification, a fine) never shortens the time either. -/
theorem compound_never_shorter (p : Kind × Range) (ps : List (Kind × Range)) : longestOf ps ≤ longestOf (p :: ps) := by
  simp only [longestOf, List.foldr_cons]; exact Nat.le_max_right ..

/-- The steps of the table: homicide (10 to 15 years) 20 years, bodily harm with loss of a principal organ (6 to 12) 15, aggravated fraud (1 to 6) 10, fraud (6 months to 3 years) 5, a light threat 1. Perversion of justice by an official
    has no prison, and its disqualification of nine to fifteen years alone brings fifteen. -/
theorem limitation_table :
    limitationYears [(.prison, .ofYears 10 15)] .ordinary = some 20 ∧ limitationYears [(.prison, .ofYears 6 12)] .ordinary = some 15
    ∧ limitationYears [(.prison, .ofYears 1 6), (.fine, .ofMonths 6 12)] .ordinary = some 10 ∧ limitationYears [(.prison, .ofMonths 6 36)] .ordinary = some 5
    ∧ limitationYears [(.fine, .ofMonths 1 3)] .ordinary = some 1 ∧ limitationYears [(.specialDisqualification, .ofYears 9 15)] .ordinary = some 15 := by decide

/-- Art. 133 for the penalties that it names. Permanent prison is not among them; here it is put with the remaining serious penalties, as if it were no prison of more than twenty years: see the finding below.
    [LO:1995:10 art. 133] «A los 30 años, las de prisión por más de 20 años.» «A los 10, las restantes penas graves.» -/
def literalPenaltyYears (k : Kind) (d : Nat) : Option Nat :=
  match k with
  | .prison =>
      if years 20 < d then some 30 else if years 15 ≤ d then some 25 else if years 10 < d then some 20 else if years 5 < d then some 15
      else (classOf k d).map fun _ => 5
  | .absoluteDisqualification | .specialDisqualification | .animalDisqualification =>
      if years 10 < d then some 20 else if years 6 < d then some 15 else (classOf k d).map fun c => match c with | .grave => 10 | .lessGrave => 5 | .light => 1
  | _ => (classOf k d).map fun c => match c with | .grave => 10 | .lessGrave => 5 | .light => 1


/-! ## When the time begins -/

/-- [LO:1995:10 art. 132] «desde el día en que se haya cometido la infracción punible. En los casos de delito continuado, delito permanente, así como en las infracciones que exijan habitualidad, tales términos se computarán, respectivamente, desde el día en
    que se realizó la última infracción, desde que se eliminó la situación ilícita o desde que cesó la conducta» -/
inductive Course where
  | single (on : Date) | continued (firstAct lastAct : Date) | permanent (began ended : Date) | habitual (began ceased : Date)
  deriving DecidableEq, Repr

def Course.start : Course → Date | .single d | .continued _ d | .permanent _ d | .habitual _ d => d
def Course.first : Course → Date | .single d | .continued d _ | .permanent d _ | .habitual d _ => d

/-- The two groups of offences against persons under eighteen.
    [LO:1995:10 art. 132] «En los delitos de aborto no consentido, lesiones, contra la libertad, de torturas y contra la integridad moral, contra la intimidad, el derecho a la propia imagen y la inviolabilidad del domicilio, y contra las relaciones familiares, excluidos los
    delitos contemplados en el párrafo siguiente, cuando la víctima fuere una persona menor de dieciocho años, los términos se computarán desde el día en que ésta haya alcanzado la mayoría de edad, y si falleciere antes de alcanzarla, a partir de la fecha del
    fallecimiento. En los delitos de tentativa de homicidio, de lesiones de los artículos 149 y 150, en el delito de maltrato habitual previsto en el artículo 173.2, en los delitos contra la libertad sexual y en los delitos de trata de seres humanos, cuando la víctima fuere
    una persona menor de dieciocho años, los términos se computarán desde que la víctima cumpla los treinta y cinco años de edad, y si falleciere antes de alcanzar esa edad, a partir de la fecha del fallecimiento.» -/
inductive YouthRule where | none | fromEighteen | fromThirtyFive
  deriving DecidableEq, Repr

structure Victim where
  birth : Date
  death : Option Date
  deriving DecidableEq, Repr

/-- The day from which the time runs. Reading adopted: the victim was under eighteen if so on the first act, and the time never begins before the offence has ended. -/
def limitationStart (c : Course) (y : YouthRule) (v : Victim) : Date :=
  if 18 ≤ completedAgeYears v.birth c.first then c.start
  else
    let birthday := match y with | .none => c.start | .fromEighteen => v.birth.addYears 18 | .fromThirtyFive => v.birth.addYears 35
    Date.max c.start (match v.death, y with
    | some d, .fromEighteen | some d, .fromThirtyFive => Date.min d birthday
    | _, _ => birthday)

/-- Abuse from the age of fifteen to that of nineteen runs from the thirty-fifth birthday, like abuse that ended at seventeen. -/
theorem abuse_past_eighteen :
    limitationStart (.continued ⟨2015, 1, 1⟩ ⟨2019, 6, 1⟩) .fromThirtyFive ⟨⟨2000, 1, 1⟩, none⟩ = ⟨2035, 1, 1⟩
    ∧ limitationStart (.continued ⟨2015, 1, 1⟩ ⟨2017, 6, 1⟩) .fromThirtyFive ⟨⟨2000, 1, 1⟩, none⟩ = ⟨2035, 1, 1⟩ := by decide

/-- Last day on which the offence is not yet time-barred. -/
def lastDay (start : Date) (yrs : Nat) : Date := civilExpiry start (.years yrs)

/-- One day in the age of the victim moves the start by more than seventeen years: an assault on the eve of the eighteenth birthday runs from the thirty-fifth, on the birthday itself from the act. -/
theorem eve_of_eighteenth_birthday :
    let v : Victim := ⟨⟨2008, 3, 10⟩, none⟩
    limitationStart (.single ⟨2026, 3, 9⟩) .fromThirtyFive v = ⟨2043, 3, 10⟩ ∧ limitationStart (.single ⟨2026, 3, 10⟩) .fromThirtyFive v = ⟨2026, 3, 10⟩ := by decide

/-- For a continued offence the last act counts for all: fraud from 2015 to 2022 with a time of five years is open until 2027, for its first acts too. -/
theorem continued_offence_revives_old_acts :
    lastDay (Course.continued ⟨2015, 6, 1⟩ ⟨2022, 6, 1⟩).start 5 = ⟨2027, 6, 1⟩ ∧ lastDay (Course.single ⟨2015, 6, 1⟩).start 5 = ⟨2020, 6, 1⟩ := by decide

/-! ## Complaint and interruption -/

/-- A criminal complaint against a named person, and the first reasoned decision of a court that attributes the act to him, if there is one. A complaint to the police is not one of these: the article asks for a court. -/
structure Pursuit where
  complaintInCourt : Option Date
  attributed : Option Date
  /-- A final decision not to admit the complaint or not to proceed. -/
  refused : Bool
  deriving DecidableEq, Repr

/-- The day on which the time is cut.
    [LO:1995:10 art. 132] «La prescripción se interrumpirá, quedando sin efecto el tiempo transcurrido, cuando el procedimiento se dirija contra la persona indiciariamente responsable del delito» «desde el momento en que, al incoar la causa o con posterioridad, se dicte resolución
    judicial motivada en la que se le atribuya su presunta participación en un hecho que pueda ser constitutivo de delito. 2.ª No obstante lo anterior, la presentación de querella o la denuncia formulada ante un órgano judicial, en la que se atribuya a una persona
    determinada su presunta participación en un hecho que pueda ser constitutivo de delito, suspenderá el cómputo de la prescripción por un plazo máximo de seis meses, a contar desde la misma fecha de presentación de la querella o de formulación de la denuncia. Si
    dentro de dicho plazo se dicta contra el querellado o denunciado, o contra cualquier otra persona implicada en los hechos, alguna de las resoluciones judiciales mencionadas en la regla 1.ª, la interrupción de la prescripción se entenderá retroactivamente producida,
    a todos los efectos, en la fecha de presentación de la querella o denuncia.» -/
def Pursuit.interruptedOn (p : Pursuit) : Option Date :=
  match p.complaintInCourt, p.attributed with
  | some c, some a => if a ≤ c then some a else if p.refused = false ∧ a ≤ civilExpiry c (.months 6) then some c else some a
  | none, a => a
  | some _, none => none

/-- Whether the offence is time-barred on day `on`, before any stop of the proceedings.
    [LO:1995:10 art. 132] «el cómputo del término de prescripción continuará desde la fecha de presentación de la querella o denuncia si, dentro del plazo de seis meses, recae resolución judicial firme de inadmisión a trámite de la querella o denuncia o por la que se acuerde no dirigir el
    procedimiento contra la persona querellada o denunciada. La continuación del cómputo se producirá también si, dentro de dicho plazo, el juez de instrucción no adoptara ninguna de las resoluciones previstas en este artículo.»
    While the six months of a complaint filed in time still run, the offence is open. -/
def barred (start : Date) (yrs : Nat) (p : Pursuit) (on : Date) : Prop :=
  let last := lastDay start yrs
  last < on ∧
  (match p.interruptedOn with | some i => ¬ i ≤ last | none => True) ∧
  (match p.complaintInCourt with | some c => ¬ (c ≤ last ∧ on ≤ civilExpiry c (.months 6) ∧ p.refused = false) | none => True)
instance (s : Date) (n : Nat) (p : Pursuit) (o : Date) : Decidable (barred s n p o) := by
  unfold barred; simp only; cases p.interruptedOn <;> cases p.complaintInCourt <;> infer_instance

/-- FINDING: whether a complaint filed in time saves the case depends on the court alone. Filed on the last day, it holds if the judge signs within six months, and is lost if he signs a day later, though the victim did the same in both cases. -/
theorem complaint_depends_on_the_judge :
    let s : Date := ⟨2021, 5, 4⟩
    ¬ barred s 5 ⟨some ⟨2026, 5, 4⟩, some ⟨2026, 11, 4⟩, false⟩ ⟨2027, 1, 1⟩ ∧ barred s 5 ⟨some ⟨2026, 5, 4⟩, some ⟨2026, 11, 5⟩, false⟩ ⟨2027, 1, 1⟩ := by decide

/-- A report to the police alone, or none at all, stops nothing: after the last day the offence is barred. -/
theorem without_court_nothing_stops (s : Date) (n : Nat) (on : Date) (h : lastDay s n < on) : barred s n ⟨none, none, false⟩ on := ⟨h, trivial, trivial⟩

/-- After a stop of the proceedings, or an end without conviction, the whole time runs again.
    [LO:1995:10 art. 132] «comenzando a correr de nuevo desde que se paralice el procedimiento o termine sin condena» -/
def lastDayAfterStop (stopped : Date) (yrs : Nat) : Date := lastDay stopped yrs

theorem interruption_never_shortens (start stopped : Date) (yrs : Nat) (hs : Real start) (ht : Real stopped) (h : start ≤ stopped) :
    lastDay start yrs ≤ lastDayAfterStop stopped yrs := addMonths_mono_start start stopped hs ht h _

/-! ## Limitation of penalties and measures -/

/-- Years after which a final penalty lapses; `none`: no class, or never.
    [LO:1995:10 art. 133] «A los 30 años, las de prisión por más de 20 años. A los 25 años, las de prisión de 15 o más años sin que excedan de 20. A los 20, las de inhabilitación por más de 10 años y las de prisión por más de 10 y menos de 15. A los 15, las de inhabilitación por más de seis
    años y que no excedan de 10, y las de prisión por más de cinco años y que no excedan de 10. A los 10, las restantes penas graves. A los cinco, las penas menos graves. Al año, las penas leves.» «salvo los castigados en el artículo 614, no prescribirán en ningún caso.
    Tampoco prescribirán las penas impuestas por delitos de terrorismo, si estos hubieren causado la muerte de una persona»
    Reading adopted: permanent prison gets the thirty years of the longest prison, not the literal ten. -/
def penaltyYears (k : Kind) (d : Nat) (s : Special) : Option Nat :=
  if s.neverBarred then none else if k = .reviewablePermanentPrison then some 30 else literalPenaltyYears k d

/-- FINDING: neither art. 131 nor art. 133 was completed when reviewable permanent prison came into the Code, and neither says where it belongs. Arts. 33 and 35 list it beside prison as another penalty; taken so, it would lapse with the remaining grave penalties after ten years, twenty years before one of twenty years and a day.
    The other reading, adopted here, takes it for prison of more than twenty years, for nobody leaves it before twenty-five years served. The gap is certain, the ten years are not.
    [LO:1995:10 art. 33] «La prisión permanente revisable. b) La prisión superior a cinco años.»
    [LO:1995:10 art. 92] «Que el penado haya cumplido veinticinco años de su condena» -/
theorem permanent_prison_not_named :
    literalPenaltyYears .reviewablePermanentPrison 0 = some 10 ∧ penaltyYears .reviewablePermanentPrison 0 .ordinary = some 30 ∧ penaltyYears .prison (years 20 + 1) .ordinary = some 30 := by decide

theorem penalty_table :
    penaltyYears .prison (years 15) .ordinary = some 25 ∧ penaltyYears .prison (years 10) .ordinary = some 15 ∧ penaltyYears .prison (years 5) .ordinary = some 5
    ∧ penaltyYears .specialDisqualification (years 6) .ordinary = some 10 ∧ penaltyYears .fine (months 2) .ordinary = some 1
    ∧ penaltyYears .prison (years 30) (.terrorism true) = none := by decide

/-- [LO:1995:10 art. 134] «desde la fecha de la sentencia firme, o desde el quebrantamiento de la condena, si ésta hubiese comenzado a cumplirse» «Durante el período de suspensión de la ejecución de la pena. b) Durante el cumplimiento de otras penas, cuando resulte aplicable lo
    dispuesto en el artículo 75.» `suspendedDays`: the days for which the time stood still. -/
def penaltyLastDay (final : Date) (escaped : Option Date) (yrs suspendedDays : Nat) : Date :=
  (civilExpiry (escaped.getD final) (.years yrs)).addDays suspendedDays

/-- [LO:1995:10 art. 135] «a los diez años, si fueran privativas de libertad superiores a tres años, y a los cinco años si fueran privativas de libertad iguales o inferiores a tres años o tuvieran otro contenido» -/
def measureYears (custodial : Bool) (d : Nat) : Nat := if custodial ∧ years 3 < d then 10 else 5

/-! ## The criminal record -/

/-- Time without a new offence after which the record is cancelled.
    [LO:1995:10 art. 136] «Seis meses para las penas leves. b) Dos años para las penas que no excedan de doce meses y las impuestas por delitos imprudentes. c) Tres años para las restantes penas menos graves inferiores a tres años. d) Cinco años para las restantes penas menos graves iguales o
    superiores a tres años. e) Diez años para las penas graves.» -/
def recordMonths (c : Class) (d : Nat) (negligent : Bool) : Nat :=
  if c = .light then 6 else if d ≤ months 12 ∨ negligent then 24 else if c = .grave then 120 else if d < years 3 then 36 else 60

/-- How the penalty ended. [LO:1995:10 art. 136] «se contarán desde el día siguiente a aquel en que quedara extinguida la pena, pero si ello ocurriese mediante la remisión condicional, el plazo, una vez obtenida la remisión definitiva, se computará retrotrayéndolo al día siguiente a aquel en que hubiere
    quedado cumplida la pena si no se hubiere disfrutado de este beneficio. En este caso, se tomará como fecha inicial para el cómputo de la duración de la pena el día siguiente al del otorgamiento de la suspensión.» -/
inductive Ended where
  | on (extinguished : Date)
  | suspendedAndRemitted (granted : Date) (length : Span)
  deriving DecidableEq, Repr

def Ended.countFrom : Ended → Date
  | .on d => d.addDays 1
  | .suspendedAndRemitted granted length => (length.lastDay (granted.addDays 1)).addDays 1

/-- [LO:1995:10 art. 136] «cuando hayan transcurrido sin haber vuelto a delinquir los siguientes plazos» «a pesar de cumplirse los requisitos establecidos en este artículo para la cancelación, ésta no se haya producido, el juez o tribunal, acreditadas tales circunstancias, no tendrá en cuenta
    dichos antecedentes» So the answer does not depend on whether the registry has acted. -/
def recordGone (e : Ended) (mths : Nat) (newOffence : Option Date) (on : Date) : Prop :=
  civilExpiry e.countFrom (.months mths) ≤ on ∧ (match newOffence with | some o => ¬ (o < civilExpiry e.countFrom (.months mths)) | none => True)
instance (e : Ended) (n : Nat) (o : Option Date) (d : Date) : Decidable (recordGone e n o d) := by
  unfold recordGone; cases o <;> infer_instance

/-- A longer penalty of the same class never has a shorter wait. -/
theorem record_monotone_in_length (c : Class) (a b : Nat) (n : Bool) (h : a ≤ b) : recordMonths c a n ≤ recordMonths c b n := by
  cases c <;> cases n <;> simp only [recordMonths, months, years] <;> grind

/-- FINDING: the wait jumps by years at one day of the sentence. Prison of three years clears after five, of a day less after three; five years and a day after ten. -/
theorem record_cliffs :
    recordMonths .lessGrave (years 3 - 1) false = 36 ∧ recordMonths .lessGrave (years 3) false = 60 ∧ recordMonths .lessGrave (years 5) false = 60
    ∧ recordMonths .grave (years 5 + 1) false = 120 := by decide

/-- A suspended sentence of a year granted on 1 March 2024 is clean two years after the day on which it would have been served; the time counts back once the penalty is remitted. -/
theorem suspended_sentence_record :
    recordGone (.suspendedAndRemitted ⟨2024, 3, 1⟩ (.years 1)) (recordMonths .lessGrave (years 1) false) none ⟨2027, 3, 3⟩
    ∧ ¬ recordGone (.suspendedAndRemitted ⟨2024, 3, 1⟩ (.years 1)) (recordMonths .lessGrave (years 1) false) none ⟨2027, 3, 2⟩ := by decide

/-- For companies dissolved or banned for ever. [LO:1995:10 art. 136] «salvo que se hubiese acordado la disolución o la prohibición definitiva de actividades. En estos casos, se cancelarán las anotaciones transcurridos cincuenta años computados desde el día siguiente a la firmeza de la sentencia» -/
def companyRecordEnds (final : Date) : Date := civilExpiry (final.addDays 1) (.years 50)

/-! ## Forgiveness of the victim -/

/-- Offences by what the law says of forgiveness.
    [LO:1995:10 art. 191] «En estos delitos el perdón del ofendido o del representante legal no extingue la acción penal ni la responsabilidad de esa clase.»
    [LO:1995:10 art. 201] «El perdón del ofendido o de su representante legal, en su caso, extingue la acción penal sin perjuicio de lo dispuesto en el artículo 130.1.5.º, párrafo segundo.»
    [LO:1995:10 art. 215] «El perdón de la persona ofendida extingue la acción penal, sin perjuicio de lo dispuesto en el artículo 130.1.5.º, párrafo segundo de este Código.» -/
inductive Forgivable where
  | lightAtVictimsRequest | privacy | insultOrSlander | otherwiseProvided | sexual | publicOffence
  deriving DecidableEq, Repr

/-- Whether forgiveness ends the liability.
    [LO:1995:10 art. 130] «Por el perdón de la persona ofendida, cuando se trate de delitos leves perseguibles a instancias de la persona agraviada o la ley así lo prevea. El perdón habrá de ser otorgado de forma expresa antes de que se haya dictado sentencia» «En los delitos cometidos contra personas menores
    de edad o personas con discapacidad necesitadas de especial protección que afecten a bienes jurídicos eminentemente personales, el perdón de la persona ofendida no extingue la responsabilidad criminal.» -/
def forgivenessExtinguishes (f : Forgivable) (express : Bool) (forgiven judgment : Date) (minorOrProtected eminentlyPersonal : Bool) : Prop :=
  f ≠ .sexual ∧ f ≠ .publicOffence ∧ express = true ∧ forgiven < judgment ∧ ¬ (minorOrProtected = true ∧ eminentlyPersonal = true)
instance (f : Forgivable) (e : Bool) (g j : Date) (a b : Bool) : Decidable (forgivenessExtinguishes f e g j a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- A clause by which the victim of an ordinary offence (fraud, injury, sexual assault) forgives the offender leaves criminal liability untouched. -/
theorem forgiveness_of_public_offence_is_empty (e : Bool) (g j : Date) (a b : Bool) :
    ¬ forgivenessExtinguishes .publicOffence e g j a b ∧ ¬ forgivenessExtinguishes .sexual e g j a b :=
  ⟨fun h => h.2.1 rfl, fun h => h.1 rfl⟩

/-- The other causes. [LO:1995:10 art. 130] «Por la muerte del reo. 2.º Por el cumplimiento de la condena. 3.º Por la remisión definitiva de la pena, conforme a lo dispuesto en los apartados 1 y 2 del artículo 87. 4.º Por la amnistía o el indulto.» «Por la prescripción del delito. 7.º Por la prescripción de la pena
    o de la medida de seguridad.» -/
inductive Cause where | death | served | remitted | amnestyOrPardon | forgiveness | offenceBarred | penaltyBarred
  deriving DecidableEq, Repr

/-- Causes that leave a conviction behind; the others end the matter before or without one. -/
def Cause.afterConviction : Cause → Bool | .served | .remitted | .penaltyBarred => true | _ => false

/-! ## Pardon by the Government, law of 1870 -/

structure PardonRequest where
  convictedByFinalJudgment : Bool
  atDisposalOfCourt : Bool
  recidivist : Bool
  /-- For recidivists: sufficient reasons of justice, equity or public interest, in the opinion of the sentencing court. -/
  reasonsForRecidivist : Finding
  /-- For a full pardon: reasons of justice, equity or public utility, in the opinion of the sentencing court. -/
  reasonsForFull : Finding
  privateOffence : Bool
  victimHeard : Bool
  harmsThirdParty : Finding
  namesPrincipalPenalty : Bool
  byRoyalDecree : Bool
  deriving DecidableEq, Repr

/-- [BOE-A-1870-4759 art. 1] «Los reos de toda clase de delitos podrán ser indultados, con arreglo a las disposiciones de esta Ley, de toda o parte de la pena en que por aquéllos hubiesen incurrido.»
    [BOE-A-1870-4759 art. 2] «Se exceptúan de lo establecido en el artículo anterior: 1.º Los procesados criminalmente que no hubieren sido aún condenados por sentencia firme. 2.º Los que no estuvieren a disposición del Tribunal sentenciador para el cumplimiento de la condena. 3.º Los reincidentes en el mismo o en otro cualquiera delito por el cual hubiesen
    sido condenados por sentencia firme. Se exceptúa, sin embargo, el caso en que, a juicio del Tribunal sentenciador hubiera razones suficientes de justicia, equidad o conveniencia pública para otorgarle la gracia.»
    [BOE-A-1870-4759 art. 5] «Será nula y no producirá efecto ni deberá ejecutarse por el Tribunal a quien corresponda la concesión del indulto en que no se hiciese mención expresa a lo menos de la pena principal sobre que recaiga la gracia.»
    [BOE-A-1870-4759 art. 15] «Que no cause perjuicio a tercera persona, o no lastime sus derechos. 2.ª Que haya sido oída la parte ofendida, cuando el delito por que hubiese sido condenado el reo fuere de los que solamente se persiguen a instancia de parte.»
    [BOE-A-1870-4759 art. 30] «La concesión de los indultos, cualquiera que sea su clase, se hará en Real Decreto» -/
def PardonRequest.possible (r : PardonRequest) : Prop :=
  r.convictedByFinalJudgment = true ∧ r.atDisposalOfCourt = true ∧ (r.recidivist = true → r.reasonsForRecidivist.isEstablished = true)
  ∧ (r.privateOffence = true → r.victimHeard = true) ∧ r.harmsThirdParty.isEstablished = false ∧ r.namesPrincipalPenalty = true ∧ r.byRoyalDecree = true
instance (r : PardonRequest) : Decidable r.possible := inferInstanceAs (Decidable (_ ∧ _))

/-- [BOE-A-1870-4759 art. 4] «Será indulto total la remisión de todas las penas a que hubiese sido condenado y que todavía no hubiese cumplido el delincuente. Será indulto parcial la remisión de alguna o algunas de las penas impuestas, o de parte de todas»
    [BOE-A-1870-4759 art. 11] «El indulto total se otorgará a los penados tan sólo en el caso de existir a su favor razones de justicia, equidad o utilidad pública, a juicio del Tribunal sentenciador.» -/
def PardonRequest.fullPossible (r : PardonRequest) : Prop := r.possible ∧ r.reasonsForFull.isEstablished = true
instance (r : PardonRequest) : Decidable r.fullPossible := inferInstanceAs (Decidable (_ ∧ _))

/-- What a pardon of the principal penalty leaves standing.
    [BOE-A-1870-4759 art. 6] «llevará consigo el de las accesorias que con ella se hubiesen impuesto al penado, a excepción de las de inhabilitación para cargos públicos y derechos políticos y sujeción a la vigilancia de la Autoridad, las cuales no se tendrán por comprendidas si de ellas no se hubiese hecho
    mención especial en la concesión. Tampoco se comprenderá nunca en ésta la indemnización civil.»
    [BOE-A-1870-4759 art. 9] «El indulto no se extenderá a las costas procesales.»
    [BOE-A-1870-4759 art. 18] «La concesión del indulto es por su naturaleza irrevocable con arreglo a las cláusulas con que hubiere sido otorgado.» -/
inductive Consequence where | principalPenalty | otherAccessory | publicOfficeDisqualification | civilDamages | costs
  deriving DecidableEq, Repr

def survivesPardon (mentioned : List Consequence) : Consequence → Bool
  | .principalPenalty | .otherAccessory => false
  | .publicOfficeDisqualification => !(mentioned.contains .publicOfficeDisqualification)
  | .civilDamages | .costs => true

/-- Nobody can be pardoned before the judgment is final, and no pardon can take the damages from the victim. -/
theorem pardon_limits (r : PardonRequest) (m : List Consequence) (h : r.convictedByFinalJudgment = false) :
    ¬ r.possible ∧ survivesPardon m .civilDamages = true := ⟨fun k => by have := k.1; simp_all, rfl⟩

end SpanishLaw.Criminal.Extinction
