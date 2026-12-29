import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Unemployment benefit and subsidy

General Act on Social Security (Real Decreto Legislativo 8/2015), title III: the benefit from contributions (*prestación*) and the assistance after or without it
(*subsidio*), in the wording of Real Decreto-ley 2/2024. Money is by the month; the public index IPREM and the minimum wage are inputs.

COVERS RDLEG:2015:8 262, 266-272, 274-285
LEFT OUT RDLEG:2015:8 166: other situations treated like registration, and the liability of the employer who failed to register
LEFT OUT RDLEG:2015:8 262: definitions of total and partial unemployment, but for the limits of 10 and 70 per cent
LEFT OUT RDLEG:2015:8 264, 287: public offices, returning emigrants, casual farm workers
LEFT OUT RDLEG:2015:8 267: fraud in temporary contracts claimed by the institution; proof of the situation; public offices
LEFT OUT L:2015:39 30: hours, months and calendar days; see `Core.Terms`
LEFT OUT RDLEG:2015:8 268: what employer and institution settle after a dismissal was judged
LEFT OUT RDLEG:2015:8 269: part-time work; contributions already used
LEFT OUT RDLEG:2015:8 270: two part-time contracts and hours cut for care
LEFT OUT RDLEG:2015:8 271: prison, stays abroad, missing documents; how each suspension ends
LEFT OUT RDLEG:2015:8 272: retirement and permanent incapacity pensions, stays abroad
LEFT OUT RDLEG:2015:8 273: contributions during unemployment
LEFT OUT RDLEG:2015:8 275: what counts as income in detail; registered couples
LEFT OUT RDLEG:2015:8 276, 279: renewals and resumption after work, sickness or birth
LEFT OUT RDLEG:2015:8 280: suspension and yearly statement of income; the pension contributions paid
LEFT OUT RDLEG:2015:8 281: claims against the employer; see `Contributions`
LEFT OUT RDLEG:2015:8 282: firms and relatives for whom the supplement is excluded; training; self-employment
LEFT OUT RDLEG:2015:8 283: relapse and sickness that begins during unemployment
LEFT OUT RDLEG:2015:8 da-51, da-57, da-58: artists, returning emigrants, victims of violence
LEFT OUT RDLEG:2015:8 da-59: withdrawal from the supplement; benefits born before April 2025
-/

namespace SpanishLaw.Labour.Unemployment

open SpanishLaw.Core

/-! ## Who is unemployed in law (*situación legal de desempleo*) -/

/-- How work ended or stopped. -/
inductive Ending where
  | collectiveDismissal | dismissal | objectiveCauses
  | employerDiedRetiredIncapacitated
  /-- the worker's own ending under Workers' Statute arts. 40, 41.3, 49.1.m or 50 -/
  | resignationForCause
  | plainResignation
  | fixedTermExpired (byWorkersNotice : Bool)
  /-- during the trial, by the employer: how the job before had ended, and the months since then -/
  | trialByEmployer (earlierEndingCounted : Bool) (monthsSinceEarlierEnding : Nat)
  | trialByWorker
  | domesticServiceEnded              -- RD 1620/2011 art. 11.2
  | suspendedOrReducedByEmployer      -- Workers' Statute art. 47
  | suspendedAsVictimOfViolence
  | seasonOver                        -- idle time of permanent seasonal workers
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 267] «Por despido» «Por extinción del contrato por causas objetivas.» «Por resolución voluntaria por parte del trabajador, en los supuestos previstos
    en los artículos 40, 41.3, 49.1.m) y 50 del texto refundido de la Ley del Estatuto de los Trabajadores.» «siempre que dichas causas no hayan actuado por denuncia del
    trabajador» «Por resolución de la relación laboral durante el período de prueba a instancia del empresario, siempre que la extinción de la relación laboral anterior se
    hubiera debido a alguno de los supuestos contemplados en este apartado o haya transcurrido un plazo de tres meses desde dicha extinción.» «Durante los períodos de
    inactividad productiva de los trabajadores fijos-discontinuos.» «a) Cuando cesen voluntariamente en el trabajo, salvo lo previsto en el apartado 1.a) 5.º.» -/
def Ending.legallyUnemployed : Ending → Bool
  | .plainResignation | .trialByWorker => false
  | .fixedTermExpired byWorker => !byWorker
  | .trialByEmployer counted months => counted || decide (3 ≤ months)
  | _ => true

/-- Who resigns for a better job and fails the trial there within three months is not unemployed in law, though the employer ended it. -/
theorem failed_trial_after_resignation (m : Nat) : (Ending.trialByEmployer (Ending.legallyUnemployed .plainResignation) m).legallyUnemployed = true ↔ 3 ≤ m := by
  simp [Ending.legallyUnemployed]

/-- A dismissal opens the benefit whether or not the worker goes to court.
    [RDLEG:2015:8 art. 268] «la decisión del empresario de extinguir dicha relación se entenderá, por sí misma y sin necesidad de impugnación, como causa de situación legal
    de desempleo» -/
theorem dismissal_is_enough : Ending.legallyUnemployed .dismissal = true := rfl

/-! ## The benefit from contributions -/

/-- Days of benefit for days of contributions in the last six years. Zero: no benefit.
    [RDLEG:2015:8 art. 269] «Desde 360 hasta 539 | 120» «Desde 540 hasta 719 | 180» «Desde 720 hasta 899 | 240» «Desde 900 hasta 1.079 | 300» «Desde 1.080 hasta 1.259 |
    360» «Desde 1.260 hasta 1.439 | 420» «Desde 1.440 hasta 1.619 | 480» «Desde 1.620 hasta 1.799 | 540» «Desde 1.800 hasta 1.979 | 600» «Desde 1.980 hasta 2.159 | 660»
    «Desde 2.160 | 720» -/
def benefitDays (contributed : Nat) : Nat :=
  if contributed < 360 then 0 else min 720 (contributed / 180 * 60)

/-- The scale line by line. -/
theorem scale_as_printed :
    [359, 360, 539, 540, 720, 900, 1080, 1260, 1440, 1620, 1800, 1980, 2159, 2160, 9000].map benefitDays =
    [0, 120, 120, 180, 240, 300, 360, 420, 480, 540, 600, 660, 660, 720, 720] := by decide

theorem benefit_days_mono {a b : Nat} (h : a ≤ b) : benefitDays a ≤ benefitDays b := by
  unfold benefitDays
  have := Nat.div_le_div_right (c := 180) h
  repeat' split
  all_goals omega

/-- One day of benefit for three of work at the best. -/
theorem at_most_one_day_for_three (c : Nat) : 3 * benefitDays c ≤ c := by
  unfold benefitDays; split <;> omega

/-- A person who asks for the benefit. -/
structure Applicant where
  /-- in social security, registered or treated as such. For unemployment an employee is registered by law, also when the employer reported nothing:
      [RDLEG:2015:8 art. 166] «se considerarán, de pleno derecho, en situación de alta a efectos de accidentes de trabajo, enfermedades profesionales y desempleo, aunque su
      empresario hubiera incumplido sus obligaciones» -/
  registered : Bool
  ending : Ending
  contributedDays : Nat                   -- in the last six years and not yet used
  jobSeekerAndActivityAgreement : Bool
  ordinaryRetirementAge : Bool
  contributionsForPension : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 266] «Encontrarse en situación legal de desempleo, acreditar disponibilidad para buscar activamente empleo y para aceptar colocación adecuada» «No
    haber cumplido la edad ordinaria que se exija en cada caso para causar derecho a la pensión contributiva de jubilación, salvo que el trabajador no tuviera acreditado el
    período de cotización requerido para ello o se trate de supuestos de suspensión de contrato o reducción de jornada.» «Estar inscrito como demandante de empleo» -/
def Applicant.entitled (a : Applicant) : Bool :=
  a.registered && a.ending.legallyUnemployed && decide (0 < benefitDays a.contributedDays) && a.jobSeekerAndActivityAgreement &&
  (!a.ordinaryRetirementAge || !a.contributionsForPension || decide (a.ending = .suspendedOrReducedByEmployer) || decide (a.ending = .suspendedAsVictimOfViolence))

theorem entitled_needs_a_year (a : Applicant) (h : a.entitled = true) : 360 ≤ a.contributedDays := by
  simp only [Applicant.entitled, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1.2
  unfold benefitDays at this
  split at this <;> omega

/-- Day on which the unemployment begins in law: untaken paid holidays come first.
    [RDLEG:2015:8 art. 268] «la situación legal de desempleo y el nacimiento del derecho a las prestaciones se producirá una vez transcurrido dicho período» -/
def unemployedFrom (dayAfterEnd : Date) (untakenHolidays : Nat) : Date := dayAfterEnd.addDays untakenHolidays

/-- Last day to ask without loss. `from_`: the last day of work or, if holidays were left, the last of these; the count begins on the day after. The act says days and nothing more here, so business days count under the general rule (the subsidy says so itself).
    [RDLEG:2015:8 art. 268] «siempre que se solicite dentro del plazo de los quince días siguientes»
    [L:2015:39 art. 30] «cuando los plazos se señalen por días, se entiende que éstos son hábiles» -/
def askBy (p : Place) (from_ : Date) : Date := adminDaysExpiry p from_ 15

/-- Work ended on Friday 27 February 2026: fifteen business days end on Friday 20 March. -/
example : askBy Place.plain ⟨2026, 2, 27⟩ = ⟨2026, 3, 20⟩ := by decide

/-- Days of benefit left to one who asks `late` days after the right arose; `late` is zero if he kept the time limit.
    [RDLEG:2015:8 art. 268] «perdiendo tantos días de prestación como medien entre la fecha en que hubiera tenido lugar el nacimiento del derecho de haberse solicitado en
    tiempo y forma y aquella en que efectivamente se hubiese formulado la solicitud» -/
def daysAfterLateClaim (days : Nat) (inTime : Bool) (late : Nat) : Nat := if inTime then days else days - late

/-- Children for whom the worker pays. -/
def maxBps (children : Nat) : BasisPoints := if children = 0 then 17500 else if children = 1 then 20000 else 22500
def minBps (children : Nat) : BasisPoints := if children = 0 then 8000 else 10700

/-- Monthly benefit in the `day`-th day of benefit. `hours`: average share of full time worked in the last 180 days, in basis points.
    [RDLEG:2015:8 art. 270] «el 70 por ciento durante los ciento ochenta primeros días y el 60 por ciento a partir del día ciento ochenta y uno» «La cuantía máxima de la
    prestación por desempleo será del 175 por ciento del indicador público de rentas de efectos múltiples, salvo cuando el trabajador tenga uno o más hijos a su cargo, en cuyo
    caso la cuantía será, respectivamente, del 200 por ciento o del 225 por ciento de dicho indicador. La cuantía mínima de la prestación por desempleo será del 107 por
    ciento o del 80 por ciento del indicador público en rentas de efectos múltiples, según que el trabajador tenga o no, respectivamente, hijos a su cargo.» «calculado en
    función del promedio de las horas trabajadas durante el período de los últimos 180 días» «incrementado en una sexta parte» -/
def monthlyBenefit (monthlyBase iprem : NatCents) (children : Nat) (hours : BasisPoints) (day : Nat) : NatCents :=
  let index := applyBpsFloor (iprem * 7 / 6) hours
  min (applyBpsFloor index (maxBps children)) (max (applyBpsFloor index (minBps children)) (applyBpsFloor monthlyBase (if day ≤ 180 then 7000 else 6000)))

/-- The benefit never rises with time, and a higher base never lowers it. -/
theorem benefit_never_rises (b i : NatCents) (c : Nat) (h : BasisPoints) {d e : Nat} (k : d ≤ e) : monthlyBenefit b i c h e ≤ monthlyBenefit b i c h d := by
  have r : applyBpsFloor b (if e ≤ 180 then 7000 else 6000) ≤ applyBpsFloor b (if d ≤ 180 then 7000 else 6000) :=
    applyBpsFloor_mono_rate b (by simp only [BasisPoints] at *; split <;> split <;> omega)
  simp only [monthlyBenefit, NatCents] at *
  omega

theorem benefit_mono_base {a b : NatCents} (i : NatCents) (c : Nat) (h : BasisPoints) (d : Nat) (k : a ≤ b) : monthlyBenefit a i c h d ≤ monthlyBenefit b i c h d := by
  have r := applyBpsFloor_mono_amount (if d ≤ 180 then 7000 else 6000) k
  simp only [monthlyBenefit, NatCents] at *
  omega

/-- The floor stays below the ceiling, whatever the children, so the order in which the two are applied does not matter. -/
theorem floor_below_ceiling (index : NatCents) (c : Nat) : applyBpsFloor index (minBps c) ≤ applyBpsFloor index (maxBps c) := by
  apply applyBpsFloor_mono_rate
  unfold minBps maxBps
  by_cases a : c = 0 <;> by_cases b : c = 1 <;> simp [a, b]

/-! ## Work during the benefit -/

/-- A new job of this many months, or work on one's own account.
    [RDLEG:2015:8 art. 271] «Mientras el titular del derecho realice un trabajo por cuenta ajena, a tiempo completo o a tiempo parcial, de duración inferior a doce meses,
    salvo en los supuestos y durante el periodo máximo previstos en el artículo 282.2 y 3 o mientras el titular del derecho realice un trabajo por cuenta propia de duración
    inferior a sesenta meses»
    [RDLEG:2015:8 art. 272] «c) Realización de un trabajo por cuenta ajena de duración igual o superior a doce meses, sin perjuicio del derecho de opción establecido en el
    artículo 269.3 o realización de un trabajo por cuenta propia, por tiempo igual o superior a sesenta meses» «o a veinticuatro meses, en el caso de actividades con alta en
    alguna mutualidad de previsión social alternativa»
    [RDLEG:2015:8 art. 269] «podrá optar, en el caso de que se le reconozca una nueva prestación, entre reabrir el derecho inicial por el período que le restaba y las bases y
    tipos que le correspondían, o percibir la prestación generada por las nuevas cotizaciones efectuadas» -/
inductive NewWork where
  | employed (months : Nat)
  | selfEmployed (months : Nat) (alternativeMutual : Bool)
  deriving DecidableEq, Repr

inductive OldRight where
  | suspended | endedWithChoice | ended
  deriving DecidableEq, Repr

def NewWork.effect : NewWork → OldRight
  | .employed m => if m < 12 then .suspended else .endedWithChoice
  | .selfEmployed m alt => if m < (if alt then 24 else 60) then .suspended else .ended

/-- A right that nobody resumes ends after six years.
    [RDLEG:2015:8 art. 272] «Transcurso del plazo de seis años desde la fecha de baja de la prestación sin haber reanudado el derecho.» -/
def lapsesOn (stopped : Date) : Date := stopped.addYears 6

/-- The self-employed keep the old right five times as long as the employee, who has a choice instead. -/
theorem employee_loses_first (m : Nat) (h : 12 ≤ m) (k : m < 60) :
    (NewWork.employed m).effect = .endedWithChoice ∧ (NewWork.selfEmployed m false).effect = .suspended := by
  have : ¬ m < 12 := by omega
  simp [NewWork.effect, this, k]

/-- Benefit kept with a part-time job, by request.
    [RDLEG:2015:8 art. 282] «La prestación por desempleo será incompatible con el trabajo por cuenta ajena, excepto cuando éste se realice a tiempo parcial y se haya
    solicitado la compatibilidad por el trabajador, en cuyo caso se deducirá del importe de la prestación, la parte proporcional al tiempo trabajado.» -/
def benefitWithPartTime (benefit : NatCents) (worked : BasisPoints) (asked : Bool) : NatCents :=
  if asked && decide (worked < 10000) then benefit - applyBpsFloor benefit worked else 0

/-! ## Sickness when the contract ends -/

/-- Days of benefit left to one who was ill when the contract ended and stayed so for `ill` days.
    [RDLEG:2015:8 art. 283] «En tal caso, se descontará del período de percepción de la prestación por desempleo, como ya consumido, el tiempo que hubiera permanecido en la
    situación de incapacidad temporal a partir de la fecha de la extinción del contrato de trabajo.» «sin que, en este caso, proceda descontar del período de percepción de la
    misma el tiempo que hubiera permanecido en situación de incapacidad temporal tras la extinción del contrato» -/
def daysAfterSickness (days ill : Nat) (occupational : Bool) : Nat := if occupational then days else days - ill

/-- Birth leave never consumes the benefit.
    [RDLEG:2015:8 art. 284] «En este caso no se descontará del período de percepción de la prestación por desempleo de nivel contributivo el tiempo que hubiera permanecido en
    situación de nacimiento, adopción, guarda con fines de adopción o acogimiento.» -/
def daysAfterBirthLeave (days _onLeave : Nat) : Nat := days

theorem common_illness_consumes (days ill : Nat) : daysAfterSickness days ill false ≤ daysAfterSickness days ill true := by simp [daysAfterSickness]

/-! ## The subsidy -/

/-- Why the subsidy is asked. -/
inductive Route where
  | benefitExhausted (days : Nat) (ageThen : Nat)     -- days that benefit had lasted
  | tooFewContributions (days : Nat)
  deriving DecidableEq, Repr

/-- Whether the route is open. `family`: family responsibilities are proved.
    [RDLEG:2015:8 art. 274] «En caso de ser menor de cuarenta y cinco años sin responsabilidades familiares se exigirá, además, que la prestación por desempleo agotada haya
    tenido una duración igual o superior a trescientos sesenta días.» «siempre que hayan cotizado al menos noventa días» «no tener derecho a la prestación contributiva por
    desempleo» -/
def Route.opens (family : Bool) : Route → Bool
  | .benefitExhausted days age => family || decide (45 ≤ age) || decide (360 ≤ days)
  | .tooFewContributions days => decide (90 ≤ days) && decide (days < 360)

/-- Longest subsidy in months, as the two tables give it. A line reached by nobody is `none`.
    [RDLEG:2015:8 art. 277] «No. | <45 | >= 360 días | 6 meses. // >45 | >= 120 días // Sí. | Indiferente | >= 120 días | 24 meses. // >=180 días | 30 meses.» «90 días. |
    Indiferente. | 3 meses. // 120 días. | Indiferente. | 4 meses. // 150 días. | Indiferente. | 5 meses. // 180 días. | No. | 6 meses. // Sí. | 21 meses.» -/
def Route.months (family : Bool) : Route → Option Nat
  | .benefitExhausted days age =>
    if family then (if 180 ≤ days then some 30 else if 120 ≤ days then some 24 else none)
    else if age < 45 ∧ 360 ≤ days then some 6
    else if 45 < age ∧ 120 ≤ days then some 6
    else none
  | .tooFewContributions days =>
    if days < 90 ∨ 360 ≤ days then none
    else if days < 120 then some 3
    else if days < 150 then some 4
    else if days < 180 then some 5
    else some (if family then 21 else 6)

/-- FINDING: the table forgets the age of 45, counted in whole years as article 274 does. Article 274 opens the subsidy to a person of 45 without family, and article 277 gives it no duration. -/
theorem forty_five_is_missing (days : Nat) :
    (Route.benefitExhausted days 45).opens false = true ∧ (Route.benefitExhausted days 45).months false = none := by
  simp [Route.opens, Route.months]

/-- At every other age an open route has a duration, once the exhausted benefit had its shortest length of 120 days. -/
theorem other_ages_have_a_line (family : Bool) (days age : Nat) (h : (Route.benefitExhausted days age).opens family = true) (k : 120 ≤ days) (n : age ≠ 45) :
    ((Route.benefitExhausted days age).months family).isSome = true := by
  cases family
  · simp only [Route.opens, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Route.months, Bool.false_eq_true, ite_false]
    by_cases a : age < 45 ∧ 360 ≤ days
    · simp [a]
    · have : 45 < age ∧ 120 ≤ days := by omega
      simp [a, this]
  · by_cases a : 180 ≤ days <;> simp [Route.months, a, k]

/-- Family responsibilities never shorten the subsidy. -/
theorem family_never_shortens (r : Route) (m n : Nat) (h : r.months false = some m) (k : r.months true = some n) : m ≤ n := by
  cases r with
  | benefitExhausted d a =>
    simp only [Route.months, ite_true, Bool.false_eq_true, ite_false] at h k
    repeat' split at h
    all_goals (repeat' split at k)
    all_goals simp_all
    all_goals omega
  | tooFewContributions d =>
    simp only [Route.months, ite_true, Bool.false_eq_true, ite_false] at h k
    repeat' split at h
    all_goals simp_all
    all_goals omega

/-- Income test on the day of the request, by the income of the month before. `minimumWage`: the monthly wage without the two extra payments.
    [RDLEG:2015:8 art. 275] «no superen el 75 por ciento del salario mínimo interprofesional, excluida la parte proporcional de dos pagas extraordinarias» «dividida entre el
    número de miembros que la componen, no supere el 75 por ciento del salario mínimo interprofesional» «se entenderá por unidad familiar la compuesta por la persona
    solicitante o beneficiaria, su cónyuge o pareja de hecho y los hijos e hijas menores de veintiséis años»
    Reading adopted: a person alone is no family unit, so at least two members with the applicant. -/
def ownIncomeLow (income minimumWage : NatCents) : Bool := decide (income * 4 ≤ minimumWage * 3)
def familyResponsibilities (householdIncome minimumWage : NatCents) (members : Nat) : Bool :=
  decide (2 ≤ members) && decide (householdIncome * 4 ≤ minimumWage * 3 * members)

/-- Right to the ordinary subsidy.
    [RDLEG:2015:8 art. 274] «no encontrase en supuesto de incompatibilidad y carecer de rentas propias, o bien, alternativamente, acreditar responsabilidades familiares» «el
    reconocimiento del derecho al subsidio exigirá la inscripción como demandante de empleo, así como la suscripción del acuerdo de actividad» -/
def subsidyDue (r : Route) (lowIncome family jobSeekerAndActivityAgreement : Bool) : Bool :=
  r.opens family && (lowIncome || family) && jobSeekerAndActivityAgreement

/-- Monthly amount on the `day`-th day; over 52 it is flat.
    [RDLEG:2015:8 art. 278] «el 95 por ciento durante los ciento ochenta primeros días, el 90 por ciento desde el día ciento ochenta y uno al día trescientos sesenta, y el 80
    por ciento a partir del día trescientos sesenta y uno»
    [RDLEG:2015:8 art. 280] «igual al 80 por ciento del indicador público de rentas de efectos múltiples mensual vigente en cada momento» -/
def subsidyBps (over52 : Bool) (day : Nat) : BasisPoints :=
  if over52 then 8000 else if day ≤ 180 then 9500 else if day ≤ 360 then 9000 else 8000

/-- For the first 360 days the special subsidy for those over 52 is the lower one. Its worth lies in its length and the pension contributions. -/
theorem over_52_is_lower_for_a_year (day : Nat) : subsidyBps true day < subsidyBps false day ↔ day ≤ 360 := by
  unfold subsidyBps; simp only [ite_true, Bool.false_eq_true, ite_false]
  by_cases a : day ≤ 180 <;> by_cases b : day ≤ 360 <;> simp [a, b] <;> omega

/-- The subsidy for those over 52, which lasts until the ordinary age of retirement.
    [RDLEG:2015:8 art. 280] «tengan cumplida dicha edad y además en la fecha del hecho causante del subsidio establecido en el artículo 276.1, acrediten todos los requisitos,
    salvo la edad, para acceder a cualquier tipo de pensión contributiva de jubilación en el sistema de la Seguridad Social, hayan cotizado efectivamente en España por
    desempleo durante al menos seis años a lo largo de su vida laboral» «que carecen de rentas propias, en los términos previstos en el artículo 275.1» «podrán solicitar el
    acceso a este subsidio a partir de la fecha en que cumplan dicha edad, siempre que cumplan el resto de requisitos establecidos en el párrafo primero y que hayan
    permanecido inscritos ininterrumpidamente como demandantes de empleo»
    Here family responsibilities do not replace low income of one's own. -/
structure Over52 where
  route : Bool                               -- exhausted the benefit, or short contributions, under art. 274.1
  age : Nat                                  -- on the day of the request
  ageThen : Nat                              -- when the route opened
  registeredAllAlongSince : Bool
  pensionRequirementsButAge : Bool
  yearsOfUnemploymentContributions : Nat
  lowOwnIncome : Bool
  deriving DecidableEq, Repr

def Over52.due (o : Over52) : Bool :=
  o.route && decide (52 ≤ o.age) && (decide (52 ≤ o.ageThen) || o.registeredAllAlongSince) && o.pensionRequirementsButAge &&
  decide (6 ≤ o.yearsOfUnemploymentContributions) && o.lowOwnIncome

/-- First day of the subsidy, `none` if refused as too late. `event`: the day the benefit ran out or the work ended.
    [RDLEG:2015:8 art. 276] «nace a partir del día siguiente al del hecho causante siempre que se solicite en los quince días hábiles siguientes a la fecha del mismo.
    Solicitado fuera de dicho plazo, pero dentro de los seis meses siguientes a la fecha del hecho causante, nacerá el día de presentación de la solicitud.» «una vez
    transcurridos los seis meses desde la fecha del hecho causante, la solicitud será denegada» «salvo que en el último día de este plazo el solicitante se encontrara
    realizando trabajos por cuenta propia o ajena, o percibiendo la prestación por incapacidad temporal o por nacimiento y cuidado de menor, en cuyo caso se ampliará el plazo
    de solicitud hasta los quince días hábiles siguientes a la finalización del trabajo o extinción de la prestación»
    `busyUntil`: the end of such work or benefit, if it covered the last day of the six months. -/
def subsidyStart (p : Place) (event asked : Date) (busyUntil : Option Date) : Option Date :=
  if asked ≤ adminDaysExpiry p event 15 then some (event.addDays 1)
  else if asked ≤ event.addMonths 6 then some asked
  else match busyUntil with
    | none => none
    | some e => if event.addMonths 6 ≤ e ∧ asked ≤ adminDaysExpiry p e 15 then some asked else none

/-- First day of the subsidy for those over 52, which has no last day to ask. `event`: as before, or the 52nd birthday of one who waited for it.
    [RDLEG:2015:8 art. 280] «siempre que se solicite en el plazo de quince días hábiles siguientes a la fecha del mismo. Solicitado fuera de dicho plazo, el derecho el subsidio
    nacerá el día de presentación de la solicitud.» -/
def subsidyStartOver52 (p : Place) (event asked : Date) : Date := if asked ≤ adminDaysExpiry p event 15 then event.addDays 1 else asked

/-! ## Subsidy with a job (*complemento de apoyo al empleo*) -/

inductive Job where
  | fullTime | from75 | from50 | below50
  deriving DecidableEq, Repr

/-- Per cent of the monthly index, by quarter since the subsidy began.
    [RDLEG:2015:8 art. 282] «En el 1 trimestre. | 80 | 75 | 70 | 60 // En el 2 trimestre. | 60 | 50 | 45 | 40 // En el 3 trimestre. | 40 | 35 | 30 | 25 // En el 4 trimestre. |
    30 | 25 | 20 | 15 // En el 5 trimestre y siguientes. | 20 | 15 | 10 | 5» -/
def supplementPercent (quarter : Nat) : Job → Nat
  | .fullTime => if quarter ≤ 1 then 80 else if quarter = 2 then 60 else if quarter = 3 then 40 else if quarter = 4 then 30 else 20
  | .from75 => if quarter ≤ 1 then 75 else if quarter = 2 then 50 else if quarter = 3 then 35 else if quarter = 4 then 25 else 15
  | .from50 => if quarter ≤ 1 then 70 else if quarter = 2 then 45 else if quarter = 3 then 30 else if quarter = 4 then 20 else 10
  | .below50 => if quarter ≤ 1 then 60 else if quarter = 2 then 40 else if quarter = 3 then 25 else if quarter = 4 then 15 else 5

/-- [RDLEG:2015:8 art. 282] «Su duración máxima será de ciento ochenta días, que podrán percibirse en uno o sucesivos periodos de compatibilidad» -/
def supplementDays (used subsidyDaysLeft : Nat) : Nat := min (180 - used) subsidyDaysLeft

/-- More work brings a higher supplement in every quarter, and waiting never pays. -/
theorem supplement_rewards_work (q : Nat) :
    supplementPercent q .below50 < supplementPercent q .from50 ∧ supplementPercent q .from50 < supplementPercent q .from75 ∧
    supplementPercent q .from75 < supplementPercent q .fullTime := by
  unfold supplementPercent
  by_cases a : q ≤ 1 <;> by_cases b : q = 2 <;> by_cases c : q = 3 <;> by_cases d : q = 4 <;> simp [a, b, c, d]

theorem supplement_never_rises (j : Job) (q : Nat) : supplementPercent (q + 1) j ≤ supplementPercent q j := by
  unfold supplementPercent
  cases j <;> (dsimp only; repeat' split) <;> omega

/-- The benefit from contributions has the supplement too, from the tenth month of a right of more than twelve; its longest duration in days by the month in which the job
    begins. A wage above 375 per cent of the index excludes it.
    [RDLEG:2015:8 art. da-59] «cuyo periodo reconocido de derecho fuera superior a doce meses, una vez devengados los primeros nueve meses, serán compatibles con el trabajo por
    cuenta ajena a tiempo completo y a tiempo parcial» «10.ª | 80 | 75 | 70 | 60 | 30 // 11.ª | 80 | 75 | 70 | 60 | 60 // 12.ª | 80 | 75 | 70 | 60 | 90 // 13.º a 15.º | 80 | 75
    | 70 | 60 | 180» «será incompatible con el trabajo por cuenta ajena cuando el salario bruto mensual sea superior al 375 por ciento del IPREM» -/
def benefitSupplementDays (rightMonths month : Nat) (grossWage iprem : NatCents) : Nat :=
  if rightMonths ≤ 12 ∨ month < 10 ∨ iprem * 375 < grossWage * 100 then 0
  else if month = 10 then 30 else if month = 11 then 60 else if month = 12 then 90 else 180

/-! ## References to paragraphs that moved -/

/-- FINDING: article 285 speaks of the subsidy for those over 52 as that of article 274.4. Since 2024 that subsidy stands in 274.3, and 274.4 is on registration.
    [RDLEG:2015:8 art. 285] «Cuando el trabajador perciba el subsidio por desempleo previsto en el artículo 274.4 y alcance la edad ordinaria que le permita acceder a la pensión
    contributiva de jubilación, los efectos económicos de la citada pensión se retrotraerán a la fecha de efectos de la extinción del subsidio por alcanzar dicha edad.»
    [RDLEG:2015:8 art. 274] «3. Serán beneficiarios del subsidio para trabajadores mayores de cincuenta y dos años quienes cumplan los requisitos establecidos en el artículo
    280. 4. En todos los casos, el reconocimiento del derecho al subsidio exigirá la inscripción como demandante de empleo»
    In the same way article 284.2 sends to 271.4.b), and article 271 has three paragraphs.
    [RDLEG:2015:8 art. 284] «en los términos recogidos en el artículo 271.4.b)» -/
def subsidyParagraph (over52 : Bool) : Nat := if over52 then 3 else 1
theorem reference_misses_the_subsidy (b : Bool) : subsidyParagraph b ≠ 4 := by cases b <;> decide

/-- Effect of the retirement pension after that subsidy ends by age: back to the end of the subsidy, if asked within three months of the final decision.
    [RDLEG:2015:8 art. 285] «Para ello será necesario que la solicitud de la jubilación se produzca en el plazo de los tres meses siguientes a la resolución firme de extinción. En
    otro caso, tendrá una retroactividad máxima de tres meses desde la solicitud.» -/
def pensionWorksFrom (subsidyEnded decisionFinal asked threeMonthsBeforeAsked : Date) : Date :=
  if asked ≤ decisionFinal.addMonths 3 then subsidyEnded else Date.max subsidyEnded threeMonthsBeforeAsked

/-! ## Worked cases -/

/-- Eight hundred days of contributions, a base of 1800 euros, no children, an index of 600 euros: 240 days; 1225 euros is the ceiling, 1080 from day 181. -/
example : benefitDays 800 = 240 ∧ monthlyBenefit (euros 1800) (euros 600) 0 10000 1 = euros 1225 ∧
    monthlyBenefit (euros 1800) (euros 600) 0 10000 181 = euros 1080 := by decide
/-- Asked thirty days late: 90 of 120 days are left. -/
example : daysAfterLateClaim 120 false 30 = 90 := by decide
example : (Route.tooFewContributions 200).months true = some 21 ∧ (Route.benefitExhausted 150 30).months false = none := by decide
example : subsidyStart Place.plain ⟨2026, 3, 2⟩ ⟨2026, 3, 10⟩ none = some ⟨2026, 3, 3⟩ ∧ subsidyStart Place.plain ⟨2026, 3, 2⟩ ⟨2026, 5, 4⟩ none = some ⟨2026, 5, 4⟩ ∧
    subsidyStart Place.plain ⟨2026, 3, 2⟩ ⟨2026, 9, 3⟩ none = none ∧
    subsidyStart Place.plain ⟨2026, 3, 2⟩ ⟨2026, 11, 9⟩ (some ⟨2026, 10, 30⟩) = some ⟨2026, 11, 9⟩ ∧
    subsidyStartOver52 Place.plain ⟨2026, 3, 2⟩ ⟨2026, 11, 9⟩ = ⟨2026, 11, 9⟩ := by decide
example : familyResponsibilities (euros 1500) (euros 1200) 2 = true ∧ ownIncomeLow (euros 901) (euros 1200) = false := by decide

end SpanishLaw.Labour.Unemployment
