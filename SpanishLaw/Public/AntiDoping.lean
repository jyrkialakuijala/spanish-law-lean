import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Doping in sport: controls, whereabouts, infringements, suspension, fines, effects on contracts, limitation

Ley Orgánica 11/2021, for infringements since 30 December 2021. Labour contracts of professionals are in `Labour/SportsWork`, other rules of sport in `Sport`.

COVERS LO:2021:11 3, 4, 10, 15, 17-30, 32, 33, 37-39, 41-43, 48, 49, dt-1, dt-3
LEFT OUT LO:2021:11 3: files of foreign licence holders follow international rules
LEFT OUT LO:2021:11 34: help in uncovering other cases, which can suspend up to three quarters of a sanction, in exceptional cases all of it
LEFT OUT LO:2021:11 4: list of the marks that make an athlete of national level
LEFT OUT LO:2021:11 10: form and storage of the data on whereabouts
LEFT OUT LO:2021:11 15: information and data protection at the control
LEFT OUT LO:2021:11 17: athletes of international level and their federations
LEFT OUT LO:2021:11 18: who may analyse the samples and share them
LEFT OUT LO:2021:11 23: notice to the professional bodies
LEFT OUT LO:2021:11 29: results of teams, delay without fault of the athlete
LEFT OUT LO:2021:11 30: recognition of foreign decisions, educational programmes
LEFT OUT LO:2021:11 38: contents of the opening act, except the reference shown below
LEFT OUT LO:2021:11 39: proof by laboratories and the passport, beyond the A and B samples
LEFT OUT LO:2021:11 49: who may appeal
-/

namespace SpanishLaw.Public.AntiDoping

open SpanishLaw.Core

/-! ## Who -/

inductive Level where
  | international | national | amateur
  deriving DecidableEq, Repr

/-- Level on the day of the act. Leaving the elite does not make an amateur at once: five years must pass. `eliteUntil`: last day at national or international level, in a registered control group, or on which the person represented a country in an international competition in the absolute or open category; `none` for one of whom none of this was ever true, or who still is at that level, as `now` says.
    [LO:2021:11 art. 4] «Se considera deportista aficionado al deportista que no es de nivel nacional, ni internacional.» «En ningún caso tendrá esta condición quien, en los cinco años anteriores a la comisión de una infracción de las normas antidopaje, haya sido deportista de nivel internacional o bien deportista de nivel nacional, haya representado a algún país en una competición de carácter internacional en una categoría absoluta o abierta» «o haya sido incluido en cualquier grupo registrado de control» -/
def isAmateur (now : Level) (eliteUntil : Option Date) (act : Date) : Bool :=
  now == .amateur && match eliteUntil with
    | none => true
    | some d => decide (d.addYears 5 < act)

theorem retired_three_years : isAmateur .amateur (some ⟨2024, 6, 30⟩) ⟨2027, 3, 1⟩ = false ∧ isAmateur .amateur none ⟨2027, 3, 1⟩ = true := by decide

/-- Holders of a licence, also a past or suspended one, and those who asked for one; holders of a foreign licence who compete, may compete or train in Spain; support staff; clubs, leagues, organisers, federations.
    [LO:2021:11 art. 3] «Los y las deportistas que estén o hayan estado en posesión de licencia federativa estatal o autonómica homologada, aunque se encuentre suspendida, o quienes la hayan solicitado» «Los y las deportistas con licencia no española que participen o puedan participar en competiciones oficiales o autorizadas en España o que se encuentren entrenando en territorio español.» «El personal de apoyo al deportista» «Los clubes, equipos deportivos, ligas profesionales» -/
def underAct (licenceNowOrOnceOrAskedFor foreignLicenceCompetingOrTrainingHere supportStaff clubOrOrganiser : Bool) : Bool :=
  licenceNowOrOnceOrAskedFor || foreignLicenceCompetingOrTrainingHere || supportStaff || clubOrOrganiser

/-! ## Controls and whereabouts -/

/-- Is a control out of competition lawful at this hour (0 to 23)? Between 23 and 6 only in the slot the athlete has named, or for reasons told at the control.
    [LO:2021:11 art. 15] «dentro de la franja horaria comprendida entre las 23:00 y las 06:00 horas no se procederá a la realización de controles de dopaje fuera de competición, salvo que el deportista, en cumplimiento de la obligación prevista en el artículo 10.3 de esta ley fijare su localización en un horario comprendido en aquella franja horaria» «No obstante, en casos debidamente justificados, y de acuerdo con el principio de proporcionalidad, será posible su realización siempre que en el momento de llevarlo a cabo se informe al deportista de las razones» -/
def controlHourLawful (hour : Nat) (inCompetition ownSlot : Bool) (justified : Finding) (reasonsTold : Bool) : Option Bool :=
  if inCompetition || (decide (6 ≤ hour) && decide (hour < 23)) || ownSlot then some true
  else if !reasonsTold then some false else justified.decide true false

theorem at_two_without_reasons (f : Finding) : controlHourLawful 2 false false f false = some false := rfl

/-- Refusal: only an injury that prevents the control or a grave risk of the control for health excuses it. A cause sought by the athlete does not.
    [LO:2021:11 art. 15] «Se considera justificación válida la imposibilidad de acudir al control de dopaje como consecuencia acreditada de lesión que impida objetivamente someterse al mismo, o cuando la realización del control ponga en grave riesgo la salud del deportista.» «que hayan sido buscadas o decididas intencionadamente por el deportista» -/
def refusalExcused (provenInjury graveRisk soughtByAthlete : Bool) : Bool := (provenInjury || graveRisk) && !soughtByAthlete

/-- Therapeutic use: a month without an answer opens the appeal and no more; the substance stays forbidden. A grant covers from its date to the end it names, and only if registered with the agency or known to it through the world agency. `granted`: first and last day. [LO:2021:11 art. 17] «determinará que la misma se considere denegada, a los exclusivos efectos de poder recurrir ante el Comité Sancionador Antidopaje» «surtirán efecto desde la fecha de su concesión y por el periodo de tiempo que en ellas se establezca» «no podrán considerar válidas las autorizaciones de uso terapéutico que no se encuentren debidamente registradas» -/
def therapeuticUseCovers (granted : Option (Date × Date)) (registered : Bool) (used : Date) : Bool :=
  match granted with
  | none => false
  | some (a, b) => registered && decide (a ≤ used) && decide (used ≤ b)

theorem silence_covers_nothing (r : Bool) (used : Date) : therapeuticUseCovers none r used = false := rfl

/-- An authorisation of six months does not cover the seventh. -/
theorem authorisation_ends : therapeuticUseCovers (some (⟨2026, 1, 10⟩, ⟨2026, 7, 10⟩)) true ⟨2026, 8, 1⟩ = false := by decide

/-- Three failures of the duty on whereabouts within twelve months, counted from the day of the first that counts: any earlier one that has fallen out of the window is dropped. The list is in order of time. The twelve months begin on the day of the first itself, so the same day a year later is outside.
    [LO:2021:11 art. 20] «Se considerará que existe infracción cuando el deportista haya faltado a las obligaciones en materia de localización en tres ocasiones durante un plazo de doce meses. El plazo empezará a computarse desde el día del primer incumplimiento que haya de tenerse en cuenta.»
    [LO:2021:11 art. 10] «deberán facilitar» […] «los datos que permitan la localización habitual de los y las deportistas» -/
def threeWithinYear : List Date → Bool
  | a :: b :: c :: rest => decide (c < a.addMonths 12) || threeWithinYear (b :: c :: rest)
  | _ => false

theorem two_failures_are_none (a b : Date) : threeWithinYear [a, b] = false := rfl

/-- Failures in January and March 2026, and one on 10 January 2027: the first has fallen away. A fourth in February makes three again, counted from March. -/
theorem window_moves : threeWithinYear [⟨2026, 1, 10⟩, ⟨2026, 3, 1⟩, ⟨2027, 1, 10⟩] = false ∧
    threeWithinYear [⟨2026, 1, 10⟩, ⟨2026, 3, 1⟩, ⟨2027, 1, 10⟩, ⟨2027, 2, 15⟩] = true := by decide

/-- One more failure never helps. -/
theorem one_more_never_helps (l : List Date) (d : Date) (h : threeWithinYear l = true) : threeWithinYear (l ++ [d]) = true := by
  fun_induction threeWithinYear l with
  | case1 a b c rest ih =>
    simp only [threeWithinYear, Bool.or_eq_true, List.cons_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using ih h)
  | case2 => simp at h

/-! ## Infringements and suspension -/

/-- The letters of article 20. -/
inductive Act where
  /-- a) -/
  | presence
  /-- b) -/
  | use
  /-- c) -/
  | evasionOrRefusal
  /-- d) -/
  | complicity
  /-- e) -/
  | tampering
  /-- f) -/
  | possession
  /-- g) -/
  | administration
  /-- h) -/
  | trafficking
  /-- i) -/
  | breachOfSanction
  /-- j), for trafficking or administration -/
  | attemptToTrafficOrAdminister
  /-- j), for the others -/
  | otherAttempt
  /-- k) -/
  | intimidationOfWitness
  /-- l), reprisals at work, in business or sport against one who reported in good faith -/
  | reprisal
  /-- m) -/
  | whereabouts
  /-- n), services of a person who is serving a suspension or was convicted for doping -/
  | forbiddenAssociation
  deriving DecidableEq, Repr

/-- What the athlete or the agency has proved, for presence, use and possession. -/
structure Proof where
  specified : Bool
  /-- By the agency, for a specified substance. -/
  intentProvedByAgency : Bool
  /-- By the athlete, for one that is not specified. -/
  noIntentProved : Bool
  /-- By the athlete. -/
  noGrossFaultProved : Bool
  contaminatedProduct : Bool
  protectedOrAmateur : Bool
  /-- Substance of abuse, used out of competition and not to perform better, proved by the athlete. -/
  abuseOutOfCompetition : Bool
  /-- Substance found in a sample taken in competition, but used out of competition, not to perform better and in a setting unrelated to it, proved by the athlete: the act then finds no intent. -/
  usedOutOfCompetition : Bool
  programmeCompleted : Bool
  deriving DecidableEq, Repr

/-- Months of suspension: least and most. `none` as the most: for life. 0 as the least: a warning is possible. For letters a), b) and f). A use out of competition unrelated to performance is by law without intent, whatever the agency holds. Where the text says that a sanction may be reduced, the least is the reduced one and the most the full one.
    [LO:2021:11 art. 21] «La imposición de la suspensión de licencia federativa por un período de cuatro años y la imposibilidad de obtenerla durante ese mismo periodo de tiempo cuando la infracción se refiera a una sustancia o método prohibido no específico. En el caso de que la persona infractora pruebe que la presencia, uso o consumo, o posesión no fue intencional, la sanción podrá ser reducida a dos años. En el caso de que la persona infractora pruebe que la presencia, uso o consumo, o posesión no se debe a una culpa o negligencia graves, el periodo de sanción podrá ser reducido en un máximo de la mitad de la duración de la sanción que de otro modo hubiera correspondido.» «resulte acreditado por la Agencia Estatal Comisión Española para la Lucha Antidopaje en el Deporte que su presencia, uso o consumo, o posesión, fue intencional, en otro caso, la sanción será de dos años» «se castigará con una amonestación, sin retirada de licencia, o con la imposición de suspensión de licencia federativa de hasta dos años» «que la sustancia prohibida detectada proviniera de un producto contaminado» «En el caso de que la persona infractora sea una persona protegida o un deportista aficionado, y probase ausencia de culpa o negligencia grave» «no se apreciará intencionalidad en el deportista cuando el resultado analítico adverso lo fuera por la detección de una sustancia prohibida o sus metabolitos o marcadores en una muestra tomada en competición y el presunto infractor acredite que la sustancia fue empleada fuera de competición, sin el propósito de aumentar su rendimiento deportivo y en un contexto no relacionado con dicho rendimiento» «se sancionará con la imposición de la suspensión de la licencia federativa y la imposibilidad de obtenerla por un periodo de tres meses. La suspensión podrá ser reducida a un mes si la persona infractora completa un programa educativo» -/
def substanceMonths (p : Proof) : Nat × Nat :=
  if p.abuseOutOfCompetition then (if p.programmeCompleted then 1 else 3, 3)
  else if p.noGrossFaultProved && (p.specified || p.contaminatedProduct || p.protectedOrAmateur) then (0, 24)
  else if p.specified then (if p.intentProvedByAgency && !p.usedOutOfCompetition then (48, 48) else (24, 24))
  else
    let least := if p.noIntentProved || p.usedOutOfCompetition then 24 else 48
    (if p.noGrossFaultProved then least / 2 else least, 48)

/-- The burden of proof on intent turns with the class of the substance: with nothing proved, four years for one that is not specified and two for a specified one. -/
theorem burden_turns : substanceMonths ⟨false, false, false, false, false, false, false, false, false⟩ = (48, 48) ∧
    substanceMonths ⟨true, false, false, false, false, false, false, false, false⟩ = (24, 24) := by decide

/-- A specified substance used out of competition and unrelated to performance: two years, though the agency holds that it was intentional. -/
theorem use_out_of_competition_is_no_intent : substanceMonths ⟨true, true, false, false, false, false, false, true, false⟩ = (24, 24) := by decide

/-- Never more than four years for a first infringement of this kind, before any aggravation (`aggravationMonths`). -/
theorem four_years_at_most (p : Proof) : (substanceMonths p).1 ≤ (substanceMonths p).2 ∧ (substanceMonths p).2 ≤ 48 := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;> decide

/-- The other letters. `other`: length of the sanction that was broken, or of the finished act that was tried. `noIntent`: proved by the person. For letters c) and e) proved mitigating circumstances can bring the least down further (`shortest`). `lastMinute`: changes of place at the last moment, to escape the controls.
    [LO:2021:11 art. 21] «por un período de dos a cuatro años» «Si la persona infractora acredita que la infracción no fue intencionada, la suspensión tendrá una duración de dos años.» «la de advertencia sin periodo de suspensión o la de suspensión de licencia por un periodo máximo de dos años» «entre cuatro años e inhabilitación definitiva» «por un periodo de tiempo igual al que correspondería a la conducta consumada» «por un periodo entre dos años e inhabilitación definitiva» «por un periodo de tiempo igual al periodo de sanción impuesto en la sanción quebrantada o al periodo de suspensión provisional» «por un periodo de uno a dos años» «se les sancionará con suspensión de licencia federativa por un periodo de dos años» -/
def otherMonths (a : Act) (noIntent protectedOrAmateur lastMinute : Bool) (other : Nat) : Option (Nat × Option Nat) :=
  match a with
  | .presence | .use | .possession => none
  | .evasionOrRefusal | .tampering => some (if protectedOrAmateur then (0, some 24) else if noIntent then (24, some 24) else (24, some 48))
  | .administration | .trafficking | .attemptToTrafficOrAdminister => some (48, none)
  | .complicity | .intimidationOfWitness | .reprisal => some (24, none)
  | .breachOfSanction | .otherAttempt => some (other, some other)
  | .whereabouts => some (if lastMinute then (24, some 24) else (12, some 24))
  | .forbiddenAssociation => some (12, some 24)

/-- A club president who dismisses a player for reporting doping stands under the heaviest classes. -/
theorem reprisal_up_to_life : otherMonths .reprisal false false false 0 = some (24, none) := rfl

/-! ### Exemption, mitigation, aggravation -/

/-- No fault at all exempts, and so does an authorisation for therapeutic use, for what it covers (not a stock so far above the need that it points to trafficking, article 20 f); not for a third infringement, and the athlete whose sample had the substance has to show how it came there.
    [LO:2021:11 art. 26] «para ese caso concreto, no ha existido culpa o negligencia alguna por su parte. Esta circunstancia eximente no será de aplicación en el supuesto previsto en el artículo 28.7 para terceras o ulteriores infracciones.» «deberá justificar la forma en que se introdujo la sustancia prohibida en su organismo» «alcanzando la eximente únicamente a las sustancias o métodos prohibidos que se contengan en la autorización» -/
def exempt (a : Act) (noFaultAtAll originShown therapeuticUse third : Bool) : Bool :=
  therapeuticUse || (noFaultAtAll && !third && (a != .presence || originShown))

/-- Mitigating circumstances of article 26.3. -/
structure Mitigation where
  noGrossFault : Bool
  /-- Admitted before any notice. -/
  admittedBeforeNotice : Bool
  /-- Confessed within twenty days of the notice of the opening, fine paid. -/
  confessedAndPaid : Bool
  deriving DecidableEq, Repr
def Mitigation.count (m : Mitigation) : Nat := m.noGrossFault.toNat + m.admittedBeforeNotice.toNat + m.confessedAndPaid.toNat

/-- The shortest suspension the committee may come to, in months, from the sanction that would apply (`none`: for life). A confession takes off a year at most; the text could also be read as down to a year, which is left aside. For a sanction for life the figure after any reduction is eight years. This is the floor, not a right: the committee decides.
    [LO:2021:11 art. 26] «En este caso, se podrá reducir la sanción hasta la mitad de la que fuera aplicable de no concurrir tal circunstancia.» «podrá reducirse la sanción de suspensión de la licencia federativa hasta un máximo de un año» «En caso de que concurran dos o más circunstancias atenuantes de las previstas en el presente artículo, se podrá reducir la sanción hasta la cuarta parte» «no podrá ser inferior a ocho años» «el período de suspensión será, al menos, la cuarta parte» -/
def shortest (m : Mitigation) (sanction : Option Nat) : Option Nat :=
  if m.count = 0 then sanction else
    match sanction with
    | none => some 96
    | some n => some (if 2 ≤ m.count then (n + 3) / 4 else if m.confessedAndPaid then n - min 12 (3 * n / 4) else (n + 1) / 2)

theorem never_below_a_quarter (m : Mitigation) (n k : Nat) (h : shortest m (some n) = some k) : n ≤ 4 * k := by
  unfold shortest at h
  split at h
  · simp at h; omega
  · simp only [Option.some.injEq] at h
    subst h
    split
    · omega
    · split <;> omega

/-- Four years, admitted at once and no gross fault: down to one year. -/
theorem to_one_year : shortest ⟨true, true, false⟩ (some 48) = some 12 ∧ shortest ⟨false, true, false⟩ (some 48) = some 24 := by decide

/-- Aggravating circumstances add up to two years, unless the person shows there was no intent; not for complicity, trafficking, intimidation and reprisals.
    [LO:2021:11 art. 27] «En infracciones distintas de las previstas en el artículo 20 letras d), h), k) o l), serán circunstancias agravantes» «incrementadas en un periodo adicional de hasta dos años» «a menos que la persona sancionada pueda demostrar que no cometió la infracción de manera intencional» -/
def aggravationMonths (a : Act) (circumstance noIntentShown : Bool) : Nat :=
  match a with
  | .complicity | .trafficking | .intimidationOfWitness | .reprisal => 0
  | _ => if circumstance && !noIntentShown then 24 else 0

/-! ### Second and third infringement -/

/-- A second counts as repeated only if committed after the opening of the first file, and the first is sanctioned by a final decision. One committed before that opening is one with the first, with the graver sanction (`treatedAsOne`). For one committed after it, while the first sanction is not yet final, the article says neither.
    [LO:2021:11 art. 28] «con posterioridad a la apertura del correspondiente expediente sancionador por la comisión de una infracción anterior» «No obstante lo establecido en el párrafo anterior, para apreciar esta circunstancia será preciso que la infracción anterior haya sido sancionada en virtud de resolución firme en vía administrativa.» «todas las infracciones serán tratadas como una única infracción y la sanción aplicable será la más grave de las previstas para las infracciones en concurso» -/
def repeats (firstFileOpened secondCommitted : Date) (firstSanctionFinal : Bool) : Bool := decide (firstFileOpened < secondCommitted) && firstSanctionFinal
/-- [LO:2021:11 art. 28] «se hubiese producido con anterioridad a la apertura del expediente sancionador» -/
def treatedAsOne (firstFileOpened secondCommitted : Date) : Bool := decide (secondCommitted < firstFileOpened)

theorem never_both (o s : Date) (f : Bool) (h : treatedAsOne o s = true) : repeats o s f = false := by
  simp only [treatedAsOne, decide_eq_true_eq] at h
  have k : ¬ o < s := fun k => Int.lt_irrefl _ (Int.lt_trans h k)
  simp [repeats, k]

/-- Months for the second within ten years: the greater of six months and a period between the sum of both and twice the second. -/
structure Second where
  /-- Suspension imposed for the first. -/
  first : Nat
  /-- What the second would bring if it were the first. -/
  secondAsFirst : Nat
  deriving DecidableEq, Repr
/-- [LO:2021:11 art. 28] «dentro de los diez años posteriores a la comisión de la primera» «el mayor de los siguientes periodos» «Seis meses, al menos, o» «la suma del periodo de suspensión impuesto a causa de la primera infracción más el periodo que conllevaría la segunda, si se tomase como primera; y el doble del periodo de suspensión que habría de aplicarse a la segunda infracción considerada como si fuera una primera» -/
def Second.sum (s : Second) : Nat := s.first + s.secondAsFirst
def Second.double (s : Second) : Nat := 2 * s.secondAsFirst
/-- The range as the text gives it, sum to double, when there is one. -/
def Second.range (s : Second) : Option (Nat × Nat) := if s.sum ≤ s.double then some (max 6 s.sum, max 6 s.double) else none

/-- The range exists only when the second is at least as grave as the first. -/
theorem range_iff (s : Second) : s.range.isSome = true ↔ s.first ≤ s.secondAsFirst := by
  unfold Second.range Second.sum Second.double; split <;> simp <;> omega

/-- FINDING: the period for a second infringement lies “between” the sum of the two and twice the second. When the first was the graver, the sum is above the double and the bounds stand the wrong way round. After four years for a steroid and then one year for whereabouts the sum is five years and the double two. Read as a mere interval it runs from two years to five; read as least and most it is empty. The text does not choose, so no figure is given. -/
theorem second_lighter_than_first : (Second.mk 48 12).sum = 60 ∧ (Second.mk 48 12).double = 24 ∧ (Second.mk 48 12).range = none := by decide

/-- A third within ten years of the first: for life; at least eight years for whereabouts or without gross fault. An earlier infringement under the act of 2013 counts, its length worked out anew by this act.
    [LO:2021:11 art. 28] «dará lugar a la inhabilitación de la licencia deportiva definitiva. Si se trata de una infracción correspondiente al artículo 20.m), o si no hay negligencia o culpabilidad grave, la duración de la suspensión será de un mínimo de ocho años, hasta suspensión definitiva»
    [LO:2021:11 art. dt-3] «el periodo de sanción para esta primera infracción se calculará aplicando las normas de la presente ley» -/
def third (first thirdAct : Date) (a : Act) (grossFault : Bool) : Option (Option Nat) :=
  if first.addYears 10 < thirdAct then none else some (if a == .whereabouts || !grossFault then some 96 else none)

/-- A new suspension runs after the old one, never with it. [LO:2021:11 art. 28] «el cumplimiento de los periodos de suspensión impuesto será sucesivo y no simultáneo, comenzando el cumplimiento de la segunda sanción el primer día siguiente al final del primer periodo de suspensión»
    [LO:2021:11 art. 30] «será sucesivo y no simultáneo» -/
def secondBegins (firstEnds : Date) : Date := firstEnds.addDays 1

/-! ## Fines and other effects -/

/-- Fine in cents. An athlete pays only if there is or was income from sport.
    [LO:2021:11 art. 24] «Las sanciones personales de multa, en los casos de deportistas, sólo podrán imponerse cuando éstos obtengan o hayan obtenido ingresos que estén asociados a la actividad deportiva desarrollada.» «letras a), b), f), j), m) y n), se impondrá la multa de 3.001 a 12.000 euros» «letras c), d), e), k) y l), se impondrá la multa de 12.001 a 40.000 euros» «letras g), h) e i), se impondrá multa de 40.001 a 100.000 euros» -/
def personalFine (a : Act) (athlete incomeFromSport : Bool) : NatCents × NatCents :=
  if athlete && !incomeFromSport then (0, 0) else
    match a with
    | .presence | .use | .possession | .otherAttempt | .attemptToTrafficOrAdminister | .whereabouts | .forbiddenAssociation => (euros 3001, euros 12000)
    | .evasionOrRefusal | .complicity | .tampering | .intimidationOfWitness | .reprisal => (euros 12001, euros 40000)
    | .administration | .trafficking | .breachOfSanction => (euros 40001, euros 100000)

/-- Fine of a club, league, organiser or federation, with loss of points or relegation as further sanctions. `minorOrRepeated`: a minor or protected person involved, or a case of article 28.
    [LO:2021:11 art. 24] «multa de 30.001 a 300.000 euros» «la sanción será de 40.000 a 400.000 euros» «multa de 10.000 a 30.000 euros»
    [LO:2021:11 art. 22] «Pérdida de puntos, eliminatoria o puestos en la clasificación de la competición.» «Descenso de categoría o división.» -/
def clubFine (a : Act) (minorOrRepeated : Bool) : NatCents × NatCents :=
  match a with
  | .whereabouts | .forbiddenAssociation => (euros 10000, euros 30000)
  | _ => if minorOrRepeated then (euros 40000, euros 400000) else (euros 30001, euros 300000)

/-- Clubs, associations and federations that do not help the agency, as with information it asks for: least and most. [LO:2021:11 art. 24] «El incumplimiento de las obligaciones de colaboración con la Agencia Estatal Comisión Española para la Lucha Antidopaje en el Deporte» «con multa de 10.000 a 100.000 euros» -/
def noCollaborationFine : NatCents × NatCents := (euros 10000, euros 100000)

/-- Reductions of the common procedure for recognising guilt and paying at once apply to the fines. [LO:2021:11 art. 24] «Serán de aplicación los porcentajes de reducción de la sanción establecidos en el artículo 85 de la Ley 39/2015» -/
def commonReductionsApply : Bool := true

/-- Support staff: besides, four years out of all work with athletes and clubs, whatever the length of the suspension; for life when they gave or sold substances that are not specified and protected persons were involved.
    [LO:2021:11 art. 23] «conllevarán la inhabilitación para el ejercicio de funciones sanitarias o profesionales vinculadas a deportistas, entidades, clubes, equipos, federaciones o establecimientos deportivos por un período de cuatro años» «se emplearan sustancias no específicas y fueran cometidas por personal de apoyo estando implicadas personas protegidas se impondrá a dicho personal de apoyo la sanción de inhabilitación definitiva»
    [LO:2021:11 art. 27] «se impondrá a dicho personal de apoyo la sanción de inhabilitación de por vida» -/
def supportStaffMonths (a : Act) (notSpecified protectedInvolved : Bool) : Option Nat :=
  match a with
  | .administration | .trafficking | .attemptToTrafficOrAdminister | .otherAttempt => if notSpecified && protectedInvolved then none else some 48
  | _ => some 48

/-- No post, paid or not, in bodies that organise, promote or finance sport, for as long as the suspension. [LO:2021:11 art. 25] «conllevará la inhabilitación para desempeñar cargos o empleos, remunerados o no, en cualesquiera entidades o instituciones que, directa o indirectamente, organicen, promuevan, participen, disciplinen, desarrollen o financien actividades deportivas por un periodo igual al de la suspensión de licencia o inhabilitación que se hubiere impuesto» -/
def postsBarredMonths (suspension : Nat) : Nat := suspension

/-- Every infringement of article 20 is by law a breach of good faith under the labour contract, whereabouts included: the club need not prove that. Whether it is grave and culpable enough for the dismissal at hand remains to be judged. The contract may add nothing that takes the ground away from the law, nor does it need a clause.
    [LO:2021:11 art. 25] «Las infracciones mencionadas en el artículo 20 serán consideradas como transgresión de la buena fe contractual a los efectos del artículo 54.2.d) del texto refundido de la Ley del Estatuto de los Trabajadores»
    [RDLEG:2015:2 art. 54] «mediante despido basado en un incumplimiento grave y culpable del trabajador» «La transgresión de la buena fe contractual» -/
def breachOfGoodFaith (_ : Act) : Bool := true
def dismissalFair (a : Act) (graveAndCulpable : Finding) : Option Bool := if breachOfGoodFaith a then graveAndCulpable.decide true false else some false

/-- An athlete may not work with a person who serves a suspension or was convicted for doping: a contract with such an agent, coach or doctor is itself an infringement. For persons outside the act the bar lasts six years at least from the sanction.
    [LO:2021:11 art. 19] «no podrán recibir prestación de servicios relacionados con el deporte, ni mantener relación profesional de cualquier clase, incluida la representación, el asesoramiento, formación o colaboración, medie o no remuneración económica, con cualquier persona que esté cumpliendo un periodo de suspensión» «la prohibición tendrá una duración de seis años desde la imposición de una condena o sanción profesional o disciplinaria, si la duración de la condena o sanción efectivamente impuesta tuviese una duración inferior» «sin perjuicio de las demás obligaciones y del régimen sancionador establecido en la presente ley» -/
def associationBarredUntil (imposed sanctionEnds : Date) (personUnderAct : Bool) : Date :=
  if personUnderAct then sanctionEnds else Date.max sanctionEnds (imposed.addYears 6)

theorem unlicensed_adviser_six_years (i e : Date) : i.addYears 6 ≤ associationBarredUntil i e false := by
  exact Date.le_max_right e (i.addYears 6)

/-- What the sanctioned person loses: results of an individual competition in which the control was made, always, with medals and prizes, even if exempt from the sanction, and all later ones; all support from public funds.
    [LO:2021:11 art. 29] «será causa de nulidad automática de los resultados obtenidos en esa competición, con la pérdida de todas la medallas, puntos, premios» «con independencia de que concurra una causa de atenuación de responsabilidad o de que, por concurrir una causa de exención, no se llegare a imponer sanción» «serán anulados todos los demás resultados obtenidos en las competiciones celebradas desde la fecha en que se produjo el control»
    [LO:2021:11 art. 30] «se verán privadas de la totalidad del apoyo financiero otorgado directamente por las Administraciones Públicas» -/
def resultStands (positiveInThatCompetition _exempted : Bool) : Bool := !positiveInThatCompetition

theorem prize_lost_without_fault : resultStands true true = false := rfl

/-- First day back in training with the team: the last two months, or the last quarter if shorter. Days are counted on the length in days, two months taken as 60; the quarter is rounded down, against the athlete. Apart from training, one suspended for more than four years may after these compete below the State level, only outside the bodies of the World Code, in nothing that qualifies for a national championship or an international event, and without work with protected persons.
    [LO:2021:11 art. 30] «El deportista podrá regresar al entrenamiento con su equipo o al uso de las instalaciones de un club o entidad deportiva durante los dos últimos meses del periodo de suspensión o durante el último cuarto del periodo de suspensión si este tiempo fuera inferior.» «después de cumplir los primeros cuatro años de su sanción, podrá tomar parte en competiciones deportivas de ámbito inferior al estatal que no estén bajo la autoridad de un signatario del Código Mundial Antidopaje» «siempre que dicha competición no sirva como calificación» -/
def daysOfEarlyTraining (suspensionDays : Nat) : Nat := min 60 (suspensionDays / 4)

theorem three_month_ban_three_weeks (n : Nat) (h : n ≤ 92) : daysOfEarlyTraining n ≤ 23 := by unfold daysOfEarlyTraining; omega

/-! ## Limitation and procedure -/

/-- Infringements: ten years from the act; the opening, known to the person, interrupts. Sanctions: five years from the day after they are final, so to the same date five years on; the opening of enforcement, known to the person, interrupts. The samples are kept for the same ten years.
    [LO:2021:11 art. 33] «prescribirán a los diez años» «comenzará a contarse desde el día en que la infracción se hubiera cometido. Interrumpirá la prescripción la iniciación, con conocimiento del interesado, del procedimiento sancionador.» «Las sanciones de multa prescribirán a los cinco años.» «Las sanciones de suspensión de licencia, inhabilitación o privación de derechos prescribirán a los cinco años.» «comenzará a contarse desde el día siguiente a aquel en que adquiera firmeza la resolución» «Interrumpirá la prescripción la iniciación, con conocimiento del interesado, del procedimiento de ejecución.»
    [LO:2021:11 art. 18] «durante un periodo de diez años desde su recogida»
    [LO:2021:11 art. 32] «Por el cumplimiento de la sanción.» «Por prescripción.» -/
def infringementLastDay (committed : Date) : Date := civilExpiry committed (.years 10)
def sanctionLastDay (final : Date) : Date := civilExpiry final (.years 5)
def timeBarred (committed openedAndKnown : Date) : Bool := decide (infringementLastDay committed < openedAndKnown)

/-- The case must end within twelve months of the opening or lapses; a last day that is not a working day moves on, as in all administrative procedure (local holidays aside). A new one is open while the ten years run, and the lapsed one has not interrupted them.
    [LO:2021:11 art. 42] «deberá concluir en el plazo máximo de doce meses a contar desde la adopción del acuerdo de incoación del procedimiento» «Sin perjuicio de lo anterior, la caducidad que se hubiere acordado no impedirá iniciar un nuevo procedimiento sancionador dentro del plazo legal de prescripción de la correspondiente infracción.» «los procedimientos caducados no interrumpirán el plazo de prescripción» -/
def lapsed (opened ended : Date) : Bool := decide (adminExpiry .plain opened (.months 12) < ended)
def mayBeginAnew (committed newOpening : Date) : Bool := !timeBarred committed newOpening

theorem lapse_is_no_acquittal : lapsed ⟨2026, 1, 15⟩ ⟨2027, 1, 16⟩ = true ∧ mayBeginAnew ⟨2025, 11, 2⟩ ⟨2027, 3, 1⟩ = true := by decide

/-- Which act rules: that of the day of the infringement. A file opened before 30 December 2021 stays under the former one unless the person chooses this. [LO:2021:11 art. dt-1] «Las que se cometan a partir del día de su entrada en vigor se regirán por la presente ley.» «se regirán por la normativa anterior, salvo que el interesado opte voluntariamente por la aplicación de la presente ley» -/
def ruledByThisAct (committed opened : Date) (chosen : Bool) : Bool :=
  decide ((⟨2021, 12, 30⟩ : Date) ≤ committed) || (decide (opened < (⟨2021, 12, 30⟩ : Date)) && chosen)

/-- Days: pleas and proof after the opening; pleas after the proposal; calendar days to oppose the provisional suspension; silence there is a refusal.
    [LO:2021:11 art. 39] «el plazo común e improrrogable de quince días» «No obstante lo dispuesto en el apartado anterior, serán de inexcusable aplicación las siguientes reglas especiales de prueba»
    [LO:2021:11 art. 41] «para formular alegaciones en el plazo de diez días»
    [LO:2021:11 art. 37] «en el plazo improrrogable de los diez días naturales siguientes a la recepción de la notificación» «Transcurrido dicho plazo sin resolución expresa, los interesados podrán entender desestimada su oposición.» -/
def pleaDays : Nat := 15
def oppositionLastDay (received : Date) : Date := received.addDays 10

/-- Provisional suspension is set off against the final one only if kept whole; one asked for by the athlete also counts.
    [LO:2021:11 art. 37] «su duración será de abono para la sanción definitiva que se imponga, siempre y cuando la misma se haya respetado plena e íntegramente» «no será de abono ninguno de los periodos efectivamente cumplidos de suspensión provisional» «salvo que se acuerde su levantamiento en atención a circunstancias no conocidas en el momento de su adopción» -/
def daysLeft (sanction provisional : Nat) (respected : Bool) : Nat := if respected then sanction - provisional else sanction

theorem one_race_costs_all (s p : Nat) : daysLeft s p false = s := rfl

/-- A positive sample proves presence and use when the athlete gives up the B sample or it confirms the A. [LO:2021:11 art. 39] «cuando éste renuncie al análisis de la muestra B y ésta no se analice» «el análisis confirme la presencia de la sustancia prohibida» «el deportista u otra persona pueden demostrar que el laboratorio ha contravenido la regulación aplicable» -/
inductive SampleB where
  | waived | confirms | contradicts
  deriving DecidableEq, Repr
def enoughProof (sampleAPositive : Bool) (b : SampleB) : Bool := sampleAPositive && b != .contradicts

/-- Sanctions run from their notice; an appeal does not stay them by itself. They go to the administrative courts, with a voluntary *reposición* before; an athlete of international level, or one sanctioned in an international competition, may instead use the system of the World Code. The special appeal, against the acts of the agency listed in article 47, has a month.
    [LO:2021:11 art. 43] «Las sanciones impuestas son inmediatamente ejecutivas desde la fecha en que se notifique la correspondiente resolución administrativa, salvo que el órgano que deba conocer del recurso que contra las mismas pudiera interponerse acuerde su suspensión»
    [LO:2021:11 art. 49] «ponen fin a la vía administrativa y podrán ser recurridas directamente ante la jurisdicción contencioso-administrativa, sin perjuicio de poder hacer uso potestativo del recurso administrativo de reposición» «también podrán ser recurridas, alternativamente, ante el órgano y con arreglo al sistema de resolución de conflictos contemplado en la normativa prevista en el Código Mundial Antidopaje»
    [LO:2021:11 art. 48] «El plazo para la interposición del recurso será de un mes si el acto fuera expreso.» -/
def suspensionRuns (notified stayedByAppealBody : Bool) : Bool := notified && !stayedByAppealBody

/-- Letters of article 26.3 on mitigation. -/
def mitigatingLetters : List Char := ['a', 'b', 'c']
/-- FINDING: the opening act must tell the person of the effects of letters c) and d) of article 26.3, which has no letter d). What was meant, the voluntary admission of b) or a letter that was dropped, cannot be told from the text; the notice can speak only of the confession of c).
    [LO:2021:11 art. 38] «indicando la posibilidad de que el presunto responsable pueda reconocer voluntariamente su responsabilidad, con los efectos previstos en el artículo 26.3.c) y d) de esta ley» -/
theorem no_letter_d : 'c' ∈ mitigatingLetters ∧ 'd' ∉ mitigatingLetters := by decide

end SpanishLaw.Public.AntiDoping
