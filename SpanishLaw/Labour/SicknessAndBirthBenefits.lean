import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Social security: sick pay, birth benefit, risk in pregnancy, care of a sick child

General Act on Social Security (Real Decreto Legislativo 8/2015) for employees of the general scheme, in the wording in force from 1 December 2026;
`payerOfDay` also has the rules for sick notes begun before.
Absence from work itself is in `ParentsAndLeave` and `Suspension`.

COVERS RDLEG:2015:8 169-192
LEFT OUT RDLEG:2015:8 166: other situations treated like registration, and what the employer who failed to register must pay
LEFT OUT RDLEG:2015:8 169: medical reports that prove violence by a partner; leave with an abortion caused at work counts as occupational
LEFT OUT RDLEG:2015:8 170: which medical service issues or ends the sick note, and who pays while the note is under review
LEFT OUT RDLEG:2015:8 173: pregnancy risk benefit that already runs in week 39
LEFT OUT RDL:2026:31 dt-1, df-4: changes to other acts and dates that matter to other modules
LEFT OUT L:2026:4 dt-unica: procedure of the review
LEFT OUT RDLEG:2015:8 174: a sick note reopened after permanent incapacity was refused, and contributions after the end
LEFT OUT RDLEG:2015:8 176, 180, 183, 186, 188: definitions and duties that add no figure
LEFT OUT RDLEG:2015:8 178: international adoption with an earlier leave
LEFT OUT RDLEG:2015:8 177: the protected events; see `ParentsAndLeave`
LEFT OUT RDLEG:2015:8 179: work begun in the month before or of the birth; provisional decisions
LEFT OUT RDLEG:2015:8 184: public servants
LEFT OUT RDLEG:2015:8 189: return to work before the child is nine months old
LEFT OUT RDLEG:2015:8 190: the lists of illnesses, stays in a care home, attendance at school
LEFT OUT RDLEG:2015:8 191: separated parents and the spouse of the sick person; public servants
-/

namespace SpanishLaw.Labour.SicknessAndBirthBenefits

open SpanishLaw.Core

/-! ## Sick pay (*incapacidad temporal*) -/

/-- Why the worker cannot work. The last six are the special situations; the menopause and violence by a partner are new in 2026 (`newSickRulesFrom`), before that they were
    common illness or accident.
    [RDLEG:2015:8 art. 169] «1.ª Aquellas en que pueda encontrarse la mujer en caso de menstruación incapacitante secundaria, así como la debida a la interrupción del
    embarazo, voluntaria o no» «2.ª La de gestación de la mujer trabajadora desde el día primero de la semana trigésima novena.» «3.ª Aquella en la que se encuentre la
    persona trabajadora donante de órganos o tejidos para su trasplante.» «4.ª Aquellas en las que pueda encontrarse la mujer en caso de patología limitante por trastorno
    menopáusico secundario codificado a tal efecto» «5.ª Aquellas en las que pueda encontrarse la mujer como consecuencia de lesiones causadas por el hombre que sea o haya
    sido su cónyuge o esté o haya estado ligado a ella por relación similar de afectividad, aun sin convivencia» -/
inductive Cause where
  | workAccident | occupationalDisease | commonIllness | otherAccident
  | menstruation | abortion | pregnancyWeek39 | donation | menopause | partnerViolence
  deriving DecidableEq, Repr

def Cause.occupational : Cause → Bool
  | .workAccident | .occupationalDisease => true
  | _ => false

def Cause.special : Cause → Bool
  | .menstruation | .abortion | .pregnancyWeek39 | .donation | .menopause | .partnerViolence => true
  | _ => false

/-- Contributions before the birth of the child or, for week 39, before the sick note, at the age reached then: days within seven years or, instead, in the whole
    working life. `none`: no period is asked.
    [RDLEG:2015:8 art. 178] «a) Si la persona trabajadora tiene menos de veintiún años de edad en la fecha del nacimiento, […] no se exigirá período mínimo de
    cotización.» «b) Si la persona trabajadora tiene cumplidos veintiún años de edad y es menor de veintiséis en la fecha del nacimiento, […] noventa días cotizados dentro
    de los siete años inmediatamente anteriores al momento de inicio del descanso. Se considerará cumplido el mencionado requisito si, alternativamente, acredita ciento
    ochenta días cotizados a lo largo de su vida laboral» «ciento ochenta días cotizados dentro de los siete años inmediatamente anteriores al momento de inicio del
    descanso. Se considerará cumplido el mencionado requisito si, alternativamente, acredita trescientos sesenta días cotizados a lo largo de su vida laboral» -/
def birthContribution (age : Nat) : Option (Nat × Nat) :=
  if age < 21 then none else if age < 26 then some (90, 180) else some (180, 360)

def birthContributionMet (age inSevenYears inLife : Nat) : Bool :=
  match birthContribution age with
  | none => true
  | some (a, b) => decide (a ≤ inSevenYears) || decide (b ≤ inLife)

/-- Days of contributions of a sick worker. -/
structure Record where
  registered : Bool            -- registered (*alta*) by the employer or treated as such
  age : Nat
  inFiveYears : Nat
  inSevenYears : Nat
  inLife : Nat
  deriving DecidableEq, Repr

/-- Right to sick pay.
    [RDLEG:2015:8 art. 172] «a) En caso de enfermedad común, 180 días dentro de los cinco años inmediatamente anteriores al hecho causante. En las situaciones especiales
    previstas en el artículo 169.1.a).1.ª, 3.ª, 4.ª y 5.ª no se exigirán periodos mínimos de cotización.» «se exigirá que la persona interesada acredite los periodos mínimos
    de cotización señalados en el artículo 178.1» «b) En caso de accidente, sea o no de trabajo, y de enfermedad profesional, no se exigirá ningún período previo de
    cotización.»
    [RDLEG:2015:8 art. 166] «se considerarán, de pleno derecho, en situación de alta a efectos de accidentes de trabajo, enfermedades profesionales y desempleo, aunque su
    empresario hubiera incumplido sus obligaciones» -/
def sickPayDue (c : Cause) (r : Record) (strikeOrLockout : Bool) : Bool :=
  (r.registered || c.occupational) && !strikeOrLockout &&
  match c with
  | .commonIllness => decide (180 ≤ r.inFiveYears)
  | .pregnancyWeek39 => birthContributionMet r.age r.inSevenYears r.inLife
  | _ => true

/-- [RDLEG:2015:8 art. 173] «Durante las situaciones de huelga y cierre patronal el trabajador no tendrá derecho a la prestación económica por incapacidad temporal.» -/
theorem no_sick_pay_in_a_strike (c : Cause) (r : Record) : sickPayDue c r true = false := by
  simp [sickPayDue]

/-- Who bears a day of absence. -/
inductive Payer where
  | employerFullWage     -- the wage of that day
  | employerBenefit      -- the benefit, at the cost of the employer
  | institution          -- the social security body or the mutual insurer
  /-- the same, but as a prolonged effect after day 545, until the decision on permanent incapacity is notified -/
  | institutionUntilDecision
  | nobody
  deriving DecidableEq, Repr

/-- The new rules on the special situations are for processes begun from 21 October 2026, but the changed articles work only from 1 December.
    [RDL:2026:31 art. dt-1] «serán aplicables a los procesos de incapacidad temporal iniciados a partir de su entrada en vigor»
    [RDL:2026:31 art. df-4] «producirán efectos el día primero del segundo mes siguiente al de la publicación» Reading adopted: a process begun between the two dates has the
    old rules for its days until 30 November and the new ones from 1 December. -/
def newSickRulesFrom : Date := ⟨2026, 12, 1⟩
def newSickProcessesFrom : Date := ⟨2026, 10, 21⟩

/-- Who bears the `n`-th day since the sick note of `note`; the day of the note is the first.
    [RDLEG:2015:8 art. 173] «En caso de accidente de trabajo o enfermedad profesional, el subsidio se abonará desde el día siguiente al de la baja en el trabajo, estando a
    cargo del empresario el salario íntegro correspondiente al día de la baja. En caso de enfermedad común o de accidente no laboral, el subsidio se abonará a partir del
    cuarto día de baja en el trabajo, si bien desde el día cuarto al decimoquinto de baja, ambos inclusive, el subsidio estará a cargo del empresario. En las situaciones
    especiales de incapacidad temporal previstas en el artículo 169.1.a), el subsidio se abonará, a cargo de la entidad gestora o colaboradora que cubra la incapacidad
    temporal por contingencias comunes, desde el día siguiente al de la baja en el trabajo, estando a cargo del empresario el salario íntegro correspondiente al día de la
    baja.»
    [RDLEG:2015:8 art. 174] «El derecho al subsidio se extinguirá por el transcurso del plazo máximo de quinientos cuarenta y cinco días naturales desde la baja médica» «el trabajador estará en la situación de prolongación de efectos económicos de la incapacidad temporal hasta que se notifique la resolución en la
    que se califique la incapacidad permanente»
    Before: [RDLEG:2015:8@2026-11-30 art. 173] «por menstruación incapacitante secundaria y por donación de órganos o tejidos para su trasplante» «desde el mismo día de
    baja» «En la situación especial de incapacidad temporal por interrupción del embarazo» «así como en la situación especial de gestación desde el día primero de la semana
    trigésima novena» «desde el día siguiente al de la baja en el trabajo» -/
def payerOfDay (c : Cause) (note : Date) (n : Nat) : Payer :=
  let common : Payer := if n ≤ 3 then .nobody else if n ≤ 15 then .employerBenefit else .institution
  let fromNextDay : Payer := if n = 1 then .employerFullWage else .institution
  let newRules : Bool := decide (newSickProcessesFrom ≤ note) && decide (newSickRulesFrom ≤ note.addDays (n - 1 : Int))
  if n = 0 then .nobody
  else if 545 < n then .institutionUntilDecision
  else match c with
    | .workAccident | .occupationalDisease | .abortion | .pregnancyWeek39 => fromNextDay
    | .commonIllness | .otherAccident => common
    | .menstruation | .donation => if newRules then fromNextDay else .institution
    | .menopause | .partnerViolence => if newRules then fromNextDay else common

/-- Outside common illness and private accidents no day of a process begun from 1 December 2026 goes unpaid. -/
theorem no_gap_for_special_causes (c : Cause) (note : Date) (n : Nat) (h : c.occupational || c.special) (h1 : 1 ≤ n)
    (new : newSickProcessesFrom ≤ note ∧ newSickRulesFrom ≤ note.addDays (n - 1 : Int)) : payerOfDay c note n ≠ .nobody := by
  have h0 : n ≠ 0 := by omega
  unfold payerOfDay
  simp only [h0, new.1, new.2, ite_false, decide_true, Bool.and_self, ite_true]
  cases c <;> simp [Cause.occupational, Cause.special] at h <;> by_cases k : 545 < n <;> by_cases j : n = 1 <;> simp [k, j]

/-- For common illness the first three days are unpaid by this act (an agreement may improve on it) and the employer bears twelve. -/
theorem common_illness_days : ((List.range 20).map (fun k => payerOfDay .commonIllness ⟨2026, 12, 1⟩ (k + 1))).count .nobody = 3 ∧
    ((List.range 20).map (fun k => payerOfDay .commonIllness ⟨2026, 12, 1⟩ (k + 1))).count .employerBenefit = 12 := by decide

/-- The reform moved the first day of the disabling menstruation from the institution to the employer, and that of the menopause from the worker to him. -/
example : payerOfDay .menstruation ⟨2026, 11, 30⟩ 1 = .institution ∧ payerOfDay .menstruation ⟨2026, 12, 1⟩ 1 = .employerFullWage ∧
    payerOfDay .menopause ⟨2026, 11, 25⟩ 1 = .nobody ∧ payerOfDay .menopause ⟨2026, 11, 25⟩ 6 = .employerBenefit ∧
    payerOfDay .menopause ⟨2026, 11, 25⟩ 7 = .institution ∧ payerOfDay .menopause ⟨2026, 12, 1⟩ 1 = .employerFullWage := by decide

/-- Rate of the benefit on the daily base. The rate for common causes is an input: the regulation that lowers it for the first days
    is not among the consolidated texts, and the article quoted states the general 75 per cent only.
    [D:1966:3158 art. 2] «un subsidio equivalente al setenta y cinco por ciento de la base de cotización del trabajador»
    [RDLEG:2015:8 art. 171] «la prestación consistirá en un subsidio equivalente al cien por ciento de la base reguladora establecida para la prestación de incapacidad
    temporal derivada de contingencias comunes. Por su parte, en las situaciones previstas en el artículo 169.1.a).1.ª, 2.ª, 4.ª y 5.ª la prestación consistirá en un
    subsidio de cuantía equivalente a la del subsidio de incapacidad temporal por contingencias comunes» -/
def rate (c : Cause) (commonRate : BasisPoints) : BasisPoints :=
  if c.occupational then 7500 else if c = .donation then 10000 else commonRate

/-- Daily base for common causes, in cents.
    [RDLEG:2015:8 art. 171] «será el resultado de dividir el importe de la base de cotización por dichas contingencias del mes inmediatamente anterior al mes previo al del
    hecho causante, por el número de días a que dicha cotización se refiera.» «cuando la persona trabajadora perciba retribución mensual y haya permanecido en alta en la
    empresa todo el mes natural, la base de cotización correspondiente se dividirá entre treinta»
    For work begun last month or this month other months count (para. 3): the caller gives the month that applies. -/
def commonDailyBase (monthBase : NatCents) (contributedDays : Nat) (monthlyPayWholeMonth : Bool) : NatCents :=
  monthBase / (if monthlyPayWholeMonth then 30 else contributedDays)

/-- Daily base for occupational causes: overtime comes from a whole year.
    [RDLEG:2015:8 art. 171] «sin horas extraordinarias, dividida por el número de días a que corresponda dicha cotización, más las horas extraordinarias realizadas en el año
    anterior al mes previo al del hecho causante divididas entre 365 días» -/
def occupationalDailyBase (monthBaseNoOvertime : NatCents) (contributedDays : Nat) (overtimeOfYear : NatCents) : NatCents :=
  monthBaseNoOvertime / contributedDays + overtimeOfYear / 365

/-- The month whose base counts, for a worker who was there already: two months before the sick note. -/
def baseMonth (year month : Nat) : Nat × Nat :=
  if month ≤ 2 then (year - 1, month + 10) else (year, month - 2)

theorem base_month_of_march_and_january : baseMonth 2026 3 = (2026, 1) ∧ baseMonth 2026 1 = (2025, 11) := by decide

/-- Whether a new sick note continues the old process.
    [RDLEG:2015:8 art. 169] «Se considerará que existe recaída en un mismo proceso cuando se produzca una nueva baja médica por la misma o similar patología dentro de los
    ciento ochenta días naturales siguientes a la fecha de efectos de alta médica anterior, salvo los procesos por bajas médicas por menstruación incapacitante secundaria en
    los que cada proceso se considerará nuevo» -/
def relapse (sameOrSimilar menstruation : Bool) (discharged newNote : Date) : Prop :=
  sameOrSimilar = true ∧ menstruation = false ∧ discharged ≤ newNote ∧ newNote ≤ discharged.addDays 180

instance (a b : Bool) (c d : Date) : Decidable (relapse a b c d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Days left of the longest duration, extension included, after `used` days in the same process.
    [RDLEG:2015:8 art. 169] «con una duración máxima de trescientos sesenta y cinco días, prorrogables por otros 180 días cuando se presuma que durante ellos puede el
    trabajador ser dado de alta médica por curación» «se computarán los períodos de recaída y de observación» -/
def daysLeft (used : Nat) (extended : Bool) : Nat := (if extended then 545 else 365) - used

/-- Longest stay on sick pay and its prolonged effects.
    [RDLEG:2015:8 art. 174] «se examinará necesariamente, en el plazo máximo de noventa días naturales, el estado del incapacitado» «sin que en ningún caso se puedan
    rebasar los setecientos treinta días naturales sumados los de incapacidad temporal y los de prolongación de sus efectos» -/
def assessmentWithin (delayedForRecovery : Bool) : Nat := if delayedForRecovery then 730 else 545 + 90

/-- After the full 545 days a new right for the same illness needs more than 180 days.
    [RDLEG:2015:8 art. 174] «solo podrá generarse un nuevo derecho a la prestación de incapacidad temporal por la misma o similar patología, si media un período superior a
    ciento ochenta días naturales, a contar desde la resolución de la incapacidad permanente» «podrá iniciarse un nuevo proceso de incapacidad temporal, por una sola vez,
    cuando el Instituto Nacional de la Seguridad Social, a través de los órganos competentes para evaluar, calificar y revisar la situación de incapacidad permanente del
    trabajador, considere que el trabajador puede recuperar su capacidad laboral» -/
def newRightAfterFullTerm (sameOrSimilar : Bool) (daysSinceDecision : Nat) (onceAllowedByInstitute : Bool) : Bool :=
  !sameOrSimilar || decide (180 < daysSinceDecision) || onceAllowedByInstitute

/-- Last day to object to a discharge by the Institute after day 365, and the day it works if nobody objects.
    [RDLEG:2015:8 art. 170] «en el plazo máximo de cuatro días naturales» «si no se produjera pronunciamiento alguno en los once días naturales siguientes a la fecha de la
    resolución, la mencionada alta médica adquirirá plenos efectos» «se considerará prorrogada la situación de incapacidad temporal» -/
def objectBy (discharged : Date) : Date := discharged.addDays 4
def dischargeWorksAfter (discharged : Date) : Date := discharged.addDays 11

/-- What a sick worker does that puts the benefit at risk.
    [RDLEG:2015:8 art. 175] «podrá ser denegado, anulado o suspendido: a) Cuando el beneficiario haya actuado fraudulentamente para obtener o conservar dicha prestación. b)
    Cuando el beneficiario trabaje por cuenta propia o ajena. 2. También podrá ser suspendido el derecho al subsidio cuando, sin causa razonable, el beneficiario rechace o
    abandone el tratamiento que le fuere indicado.» «producirá la suspensión cautelar del derecho»
    When it turns out that there was no good reason to miss the examination, the benefit ends:
    [RDLEG:2015:8 art. 174] «por la incomparecencia injustificada a cualquiera de las convocatorias para los exámenes y reconocimientos» -/
inductive Lapse where
  | fraud | works | refusesTreatmentWithoutReason | missesExamination | missedExaminationWithoutReason
  deriving DecidableEq, Repr

inductive Effect where
  | mayBeRefusedAnnulledOrSuspended | mayBeSuspended | suspendedForNow | ends
  deriving DecidableEq, Repr

def Lapse.effect : Lapse → Effect
  | .fraud | .works => .mayBeRefusedAnnulledOrSuspended
  | .refusesTreatmentWithoutReason => .mayBeSuspended
  | .missesExamination => .suspendedForNow
  | .missedExaminationWithoutReason => .ends

/-! ## Birth and care of a child (*nacimiento y cuidado de menor*) -/

/-- A parent at the start of a period of rest. -/
structure Parent where
  registered : Bool
  age : Nat                     -- at the start of the rest for the mother, at the birth for the other parent
  inSevenYears : Nat
  inLife : Nat
  dailyBase : NatCents          -- as for sick pay from common causes
  deriving DecidableEq, Repr

inductive BirthBenefit where
  | contributory (daily : NatCents)                -- for the whole rest
  | nonContributory (daily : NatCents) (days : Nat)
  | noBenefit
  deriving DecidableEq, Repr

/-- Circumstances that lengthen the benefit without contributions; several count once.
    [RDLEG:2015:8 art. 182] «La duración del subsidio de cada una de las personas beneficiarias de este subsidio únicamente podrá incrementarse en catorce días naturales,
    aun cuando concurran dos o más circunstancias de las señaladas.» -/
structure Family where
  large : Bool                  -- large family, or becoming one
  singleParent : Bool
  multipleBirth : Bool
  disability65 : Bool           -- of the parent or the child
  deriving DecidableEq, Repr

def Family.extended (f : Family) : Bool := f.large || f.singleParent || f.multipleBirth || f.disability65

/-- Benefit of a parent. `compulsoryDays` is the compulsory rest of the Workers' Statute; `iprem` the daily public index.
    [RDLEG:2015:8 art. 179] «un subsidio equivalente al 100 por ciento de la base reguladora correspondiente»
    [RDLEG:2015:8 art. 178] «Al inicio de cada uno de los periodos de descanso la persona trabajadora deberá encontrarse en situación de alta o asimilada a la de alta.»
    [RDLEG:2015:8 art. 181] «reúnan todos los requisitos establecidos para acceder a la prestación por nacimiento y cuidado de menor regulada en la sección anterior, salvo
    el período mínimo de cotización establecido en el artículo 178»
    [RDLEG:2015:8 art. 182] «La cuantía de la prestación será igual al 100 por ciento del indicador público de renta de efectos múltiples (IPREM) vigente en cada momento,
    salvo que la base reguladora calculada conforme al artículo 179 o al artículo 248 fuese de cuantía inferior, en cuyo caso se estará a esta.» «La duración de la
    prestación será la que se corresponda con el periodo de descanso obligatorio» «Dicha duración se incrementará en catorce días naturales» -/
def birthBenefit (p : Parent) (f : Family) (iprem : NatCents) (compulsoryDays : Nat) : BirthBenefit :=
  if !p.registered then .noBenefit
  else if birthContributionMet p.age p.inSevenYears p.inLife then .contributory p.dailyBase
  else .nonContributory (min iprem p.dailyBase) (compulsoryDays + if f.extended then 14 else 0)

/-- Registration is the only thing nobody is spared. -/
theorem registered_parent_always_has_a_benefit (p : Parent) (f : Family) (i : NatCents) (d : Nat) :
    birthBenefit p f i d = .noBenefit ↔ p.registered = false := by
  unfold birthBenefit; cases p.registered <;> simp; split <;> simp

/-- Without the contributions the daily amount is never higher than with them. -/
theorem non_contributory_not_more (p : Parent) (f : Family) (i : NatCents) (d a n : Nat)
    (h : birthBenefit p f i d = .nonContributory a n) : a ≤ p.dailyBase ∧ n ≤ d + 14 := by
  unfold birthBenefit at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [BirthBenefit.nonContributory.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.min_le_right _ _, by split <;> omega⟩

/-- One day of contributions decides between the whole rest at the full base and six weeks at the public index. -/
example : birthBenefit ⟨true, 30, 180, 180, euros 60⟩ ⟨false, false, false, false⟩ (euros 20) 42 = .contributory (euros 60) := by decide
example : birthBenefit ⟨true, 30, 179, 179, euros 60⟩ ⟨false, true, true, false⟩ (euros 20) 42 = .nonContributory (euros 20) 56 := by decide

/-- A birthday can take the right away: the same contributions suffice at 25 and not at 26. -/
theorem older_parent_may_lose : birthContributionMet 25 90 90 = true ∧ birthContributionMet 26 90 90 = false := by decide

theorem birth_contribution_by_age (a b seven life : Nat) (h : a ≤ b) (k : birthContributionMet b seven life = true) :
    birthContributionMet a seven life = true := by
  unfold birthContributionMet birthContribution at *
  by_cases h1 : a < 21
  · simp [h1]
  · have h2 : ¬ b < 21 := by omega
    by_cases h3 : a < 26 <;> by_cases h4 : b < 26 <;> simp only [h1, h2, h3, h4, ite_true, ite_false, Bool.or_eq_true, decide_eq_true_eq] at k ⊢ <;> omega

/-! ## Nursing, risk in pregnancy, sick child -/

/-- Benefit for both parents' half hour less of work, from nine to twelve months of the child, paid to one of them. `cutBps`: share of the day given up.
    `conditionsMet`: registration and contributions as for the birth benefit (`birthContributionMet`).
    [RDLEG:2015:8 art. 184] «se exigirán los mismos requisitos y en los mismos términos y condiciones que los establecidos para la prestación por nacimiento y cuidado de
    menor» «el derecho a percibirla solo podrá ser reconocido a favor de uno de ellos»
    [RDLEG:2015:8 art. 185] «un subsidio equivalente al 100 por ciento de la base reguladora establecida para la prestación de incapacidad temporal derivada de contingencias
    comunes, y en proporción a la reducción que experimente la jornada de trabajo. 2. Esta prestación se extinguirá cuando el o la menor cumpla doce meses de edad.» -/
def nursingCareBenefit (conditionsMet bothReduceAlike bothWork otherParentReceives : Bool) (childBorn day : Date) (dailyBase : NatCents) (cutBps : BasisPoints) : NatCents :=
  if conditionsMet && bothReduceAlike && bothWork && !otherParentReceives && decide (childBorn.addMonths 9 ≤ day) && decide (day < childBorn.addMonths 12) then
    applyBpsFloor dailyBase cutBps
  else 0

/-- Pay while the contract is suspended for risk in pregnancy or nursing.
    [RDLEG:2015:8 art. 187] «un subsidio equivalente al 100 por cien de la base reguladora correspondiente» «equivalente a la que esté establecida para la prestación de
    incapacidad temporal derivada de contingencias profesionales» «finalizará el día anterior a aquel en que se inicie la suspensión del contrato de trabajo por maternidad o
    al de reincorporación»
    [RDLEG:2015:8 art. 189] «se extinguirá en el momento en que el hijo cumpla nueve meses» -/
def riskBenefit (occupationalBase : NatCents) : NatCents := occupationalBase
def pregnancyRiskEnds (birthRestStarts : Date) : Date := birthRestStarts.addDays (-1)
def nursingRiskEnds (childBorn : Date) : Date := childBorn.addMonths 9

/-- Changing from risk benefit to nursing care benefit leaves no hole: one ends when the other begins. -/
theorem nursing_benefits_meet (b : Date) (base : NatCents) (cut : BasisPoints) (h : Real b) :
    nursingCareBenefit true true true false b (nursingRiskEnds b) base cut = applyBpsFloor base cut := by
  have := addMonths_strict b h (show 9 < 12 by omega)
  simp [nursingCareBenefit, nursingRiskEnds, this, Date.le_refl]

/-- The seriously ill person who is cared for. -/
structure SickPerson where
  age : Nat
  /-- the illness was found before the age of eighteen, and the need of hospital care or treatment goes on -/
  diagnosedAsMinorStillNeedsCare : Bool
  /-- 65 per cent or more -/
  disability65 : Bool
  /-- that disability was proved before the age of 23 -/
  disabilityProvedBefore23 : Bool
  dependencyIII : Bool
  livesWithCarer : Bool
  /-- beyond 26: the benefit ran until that birthday, or was lost by age and is reviewed under the act of October 2026 -/
  heldOrReviewed : Bool
  deriving DecidableEq, Repr

/-- Whether care of the person is still covered. Need of care itself is assumed for a minor.
    [RDLEG:2015:8 art. 190] «prestación de cuidado de menores de 18 años afectados por cáncer u otra enfermedad grave la reducción de la jornada de trabajo de, al menos, un
    50 por ciento» «Se mantendrá la prestación económica hasta los 23 años» «se mantendrá la prestación económica hasta que la persona causante cumpla 26 años si antes de
    alcanzar los 23 años acreditara, además, un grado de discapacidad igual o superior al 65 por ciento» «más allá de los 26 años en aquellos casos en los que las personas
    causantes acrediten una discapacidad igual o superior al 65 por ciento, o bien tengan reconocido el grado III de dependencia, siempre que persista la convivencia»
    Beyond 26 the text speaks of a prolongation: [RDLEG:2015:8 art. 190] «Excepcionalmente se prevé la prórroga del derecho a la prestación»
    [L:2026:4 art. dt-unica] «Las personas que hubieran perdido el derecho a la prestación por cuidado de menores afectados por cáncer u otra enfermedad grave como
    consecuencia del cumplimiento del límite de edad podrán solicitar la revisión de su situación» -/
def SickPerson.covered (s : SickPerson) : Bool :=
  if s.age < 18 then true
  else s.diagnosedAsMinorStillNeedsCare &&
    (if s.age < 23 then true
     else if s.age < 26 then s.disability65 && s.disabilityProvedBefore23
     else (s.disability65 || s.dependencyIII) && s.livesWithCarer && s.heldOrReviewed)

/-- FINDING: a person with the highest degree of dependency but no certified disability is covered at 22, not from 23 to 25, and named again from 26. As the law
    speaks there of a prolongation, whoever turns 23 from now on cannot reach it by dependency alone: only those who lost the benefit by age before can, by the
    review. The same gap as in the Workers' Statute, art. 37.6. -/
theorem dependency_gap (s : SickPerson) (h : s.diagnosedAsMinorStillNeedsCare) (d : s.dependencyIII) (nd : s.disability65 = false) (l : s.livesWithCarer) :
    s.covered = (decide (s.age < 23) || (decide (26 ≤ s.age) && s.heldOrReviewed)) := by
  unfold SickPerson.covered
  by_cases h1 : s.age < 18
  · have : s.age < 23 := by omega
    simp [h1, this]
  · by_cases h2 : s.age < 23
    · simp [h1, h2, h]
    · by_cases h3 : s.age < 26
      · have : ¬ 26 ≤ s.age := by omega
        simp [h1, h2, h3, nd, this]
      · have : 26 ≤ s.age := by omega
        simp [h1, h2, h3, h, d, l, this]

/-- Daily benefit of one carer; `cutBps` is the share of the working day given up, at least one half. `bothWorkOrSingle`: both parents work, or there is only one.
    [RDLEG:2015:8 art. 190] «cuando ambas trabajen, o cuando solo haya una persona progenitora por tratarse de familias monoparentales»
    Registration and contributions are asked as for the birth benefit (`birthContributionMet`).
    [RDLEG:2015:8 art. 191] «el derecho a percibirla podrá ser reconocido a favor de una de ellas o a favor de ambas de forma alternativa o simultánea»
    [RDLEG:2015:8 art. 192] «un subsidio equivalente al 100 por ciento de la base reguladora establecida para la prestación de incapacidad temporal derivada de contingencias
    profesionales, y en proporción a la reducción que experimente la jornada de trabajo» «la prestación económica para cada una de ellas consistirá en un subsidio equivalente
    al 50 por ciento de su respectiva base reguladora» «con independencia del porcentaje de reducción que cada una experimente en su jornada de trabajo» -/
def carerBenefit (occupationalBase : NatCents) (cutBps : BasisPoints) (bothWorkOrSingle bothAtOnce : Bool) : Option NatCents :=
  if cutBps < 5000 || !bothWorkOrSingle then none
  else some (applyBpsFloor occupationalBase (if bothAtOnce then 5000 else cutBps))

/-- A parent who cuts the day by more than one half loses benefit when the other joins in, and gets nothing for the further cut. -/
theorem second_carer_lowers_the_first : carerBenefit (euros 80) 9000 true false = some (euros 72) ∧ carerBenefit (euros 80) 9000 true true = some (euros 40) := by decide

theorem alone_never_less (b : NatCents) (cut : BasisPoints) (x y : NatCents) (h : carerBenefit b cut true false = some x) (k : carerBenefit b cut true true = some y) :
    y ≤ x := by
  unfold carerBenefit at h k
  by_cases c : cut < 5000
  · simp [c] at h
  · simp only [c, decide_false, Bool.not_true, Bool.or_self, ite_false, ite_true, Option.some.injEq, Bool.false_eq_true] at h k
    subst h; subst k
    exact applyBpsFloor_mono_rate b (Nat.not_lt.1 c)

/-! ## Worked cases -/

/-- A cold of ten days: three unpaid days, seven at the cost of the employer. -/
example : (List.range 10).map (fun k => payerOfDay .commonIllness ⟨2027, 1, 11⟩ (k + 1)) =
    [.nobody, .nobody, .nobody, .employerBenefit, .employerBenefit, .employerBenefit, .employerBenefit, .employerBenefit, .employerBenefit, .employerBenefit] := by decide
example : rate .workAccident 6000 = 7500 ∧ rate .menopause 6000 = 6000 ∧ rate .donation 6000 = 10000 := by decide
example : commonDailyBase (euros 1800) 30 true = euros 60 := by decide
/-- Ill for the same reason 180 days after discharge: the old process goes on; a day later it is a new one. -/
example : relapse true false ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ ∧ ¬ relapse true false ⟨2026, 1, 1⟩ ⟨2026, 7, 1⟩ := by decide
/-- Never registered by the employer: covered for an accident at work, not for an illness. -/
example : sickPayDue .workAccident ⟨false, 30, 0, 0, 0⟩ false = true ∧ sickPayDue .otherAccident ⟨false, 30, 0, 0, 0⟩ false = false := by decide
example : sickPayDue .commonIllness ⟨true, 22, 100, 100, 100⟩ false = false ∧ sickPayDue .otherAccident ⟨true, 22, 0, 0, 0⟩ false = true := by decide

end SpanishLaw.Labour.SicknessAndBirthBenefits
