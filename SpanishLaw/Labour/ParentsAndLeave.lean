import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Paid absences, care of children and relatives, leave for birth and parental leave

Workers' Statute (Real Decreto Legislativo 2/2015) in the wording in force from 26 November 2026: absences with pay, nursing hour, reduced hours for
care, leave of absence (*excedencia*) for care, suspension for birth and adoption, parental leave, and the protection against dismissal.

COVERS RDLEG:2015:2 37, 48, 48-bis
LEFT OUT RDLEG:2015:2 37: weekly rest and public holidays (paras. 1 and 2); reduced or rearranged hours of victims of violence or terrorism (para. 8)
LEFT OUT RDLEG:2015:2 34: all but the request to adapt the hours of para. 8; of it, the return to the old hours
LEFT OUT RDLEG:2015:2 46: voluntary and compulsory leave of absence, in the module Suspension
LEFT OUT RDLEG:2015:2 48: incapacity, public office and victims of violence (paras. 2, 3 and 8), in the module Suspension
LEFT OUT RDLEG:2015:2 45: the other causes of suspension
LEFT OUT RDLEG:2015:2 53, 55: form and effects of dismissal; only the protected periods of parents are taken from here, not those of victims of violence
-/

namespace SpanishLaw.Labour.ParentsAndLeave

open SpanishLaw.Core

/-! ## No waiver by contract -/

/-- Whether a clause of the individual contract that grants `agreed` where the law grants at least `legal` (days, weeks, minutes) holds.
    [RDLEG:2015:2 art. 3] «sin que en ningún caso puedan establecerse en perjuicio del trabajador condiciones menos favorables o contrarias a las
    disposiciones legales y convenios colectivos antes expresados» «Los trabajadores no podrán disponer válidamente, antes o después de su
    adquisición, de los derechos que tengan reconocidos por disposiciones legales de derecho necesario.» -/
def clauseHolds (legal agreed : Nat) : Prop := legal ≤ agreed

instance (l a : Nat) : Decidable (clauseHolds l a) := inferInstanceAs (Decidable (_ ≤ _))

/-! ## Absences with pay (art. 37.3) -/

/-- Who the person cared for or lost is to the worker. A relative beyond the second degree who lives in the same home is `sharesHome`. -/
inductive Relation where
  | spouse | registeredPartner       -- cónyuge, pareja de hecho
  | blood (degree : Nat)             -- consanguinidad
  | affinity (degree : Nat)          -- afinidad: relatives of the spouse
  | bloodOfPartner (degree : Nat)    -- familiar consanguíneo de la pareja de hecho
  | sharesHome (needsCare : Bool)    -- any other person who lives in the same home
  | other
  deriving DecidableEq, Repr

/-- Unit in which a leave is counted. `unsaid`: the letter gives a bare number of days. -/
inductive DayUnit where
  | calendar | working | unsaid
  deriving DecidableEq, Repr

structure Leave where
  days : Nat
  unit : DayUnit
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 37] «Quince días naturales en caso de matrimonio o registro de pareja de hecho.» «Un día por traslado del domicilio
    habitual.» All absences of para. 3 need «previo aviso y justificación». -/
def weddingLeave : Leave := ⟨15, .calendar⟩
def movingLeave : Leave := ⟨1, .unsaid⟩

/-- Serious accident or illness, stay in hospital, or surgery without a stay that needs rest at home.
    [RDLEG:2015:2 art. 37] «Cinco días por accidente o enfermedad graves, hospitalización o intervención quirúrgica sin hospitalización que
    precise reposo domiciliario del cónyuge, pareja de hecho o parientes hasta el segundo grado por consanguinidad o afinidad, incluido el
    familiar consanguíneo de la pareja de hecho, así como de cualquier otra persona distinta de las anteriores, que conviva con la persona
    trabajadora en el mismo domicilio y que requiera el cuidado efectivo de aquella.» -/
def illnessLeave : Relation → Option Leave
  | .spouse | .registeredPartner => some ⟨5, .unsaid⟩
  | .blood n | .affinity n | .bloodOfPartner n => if 1 ≤ n ∧ n ≤ 2 then some ⟨5, .unsaid⟩ else none
  | .sharesHome true => some ⟨5, .unsaid⟩
  | .sharesHome false | .other => none

/-- Death. `journey`: the worker must travel for it.
    [RDLEG:2015:2 art. 37] «Diez días laborables por duelo en caso de fallecimiento del cónyuge, pareja de hecho o parientes de primer grado de
    consanguinidad y tres días laborables en caso de parientes de primer grado de afinidad o de segundo grado de consanguinidad o afinidad.
    Estos tres días laborables se ampliarán en dos más cuando la persona trabajadora necesite hacer un desplazamiento por tal motivo.» -/
def bereavementLeave (journey : Bool) : Relation → Option Leave
  | .spouse | .registeredPartner | .blood 1 => some ⟨10, .working⟩
  | .affinity 1 | .affinity 2 | .blood 2 => some ⟨if journey then 5 else 3, .working⟩
  | _ => none

/-- Whether the leave for a death may begin on `day`; the worker chooses.
    [RDLEG:2015:2 art. 37] «El ejercicio de este derecho podrá iniciarse, a voluntad de la persona trabajadora, en cualquier momento dentro de las
    cuatro semanas posteriores a la fecha del fallecimiento.» Days apart need the collective agreement: «La negociación colectiva podrá prever que el
    permiso se utilice, a voluntad de la persona trabajadora, en días discontinuos» -/
def bereavementMayBegin (death day : Date) : Prop := death ≤ day ∧ day ≤ death.addDays 28

instance (a b : Date) : Decidable (bereavementMayBegin a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: for the parent of the partner in a *pareja de hecho* the worker has five days when the parent falls ill and none when the
    parent dies: letter b) names the blood relatives of the partner, letter b bis) does not, and the parent of a spouse gives a leave
    in both. Whether they count as relatives by affinity the text does not say. -/
theorem partners_parent_ill_but_not_dead (journey : Bool) :
    illnessLeave (.bloodOfPartner 1) = some ⟨5, .unsaid⟩ ∧ bereavementLeave journey (.bloodOfPartner 1) = none ∧
    (bereavementLeave journey (.affinity 1)).isSome ∧ illnessLeave (.affinity 1) = illnessLeave (.bloodOfPartner 1) := by
  cases journey <;> decide

/-- Every relation for which a death gives a leave also gives one for a serious illness. -/
theorem bereaved_could_have_cared (j : Bool) (r : Relation) (h : (bereavementLeave j r).isSome) : (illnessLeave r).isSome := by
  cases r with
  | blood n =>
    match n with
    | 0 => simp [bereavementLeave] at h
    | 1 | 2 => decide
    | n + 3 => simp [bereavementLeave] at h
  | affinity n =>
    match n with
    | 0 => simp [bereavementLeave] at h
    | 1 | 2 => decide
    | n + 3 => simp [bereavementLeave] at h
  | _ => simp_all [bereavementLeave, illnessLeave]

/-- Three units stand side by side in one paragraph: calendar days for a wedding, working days for a death, and plain days for an illness. For the
    last the general rule is [CC art. 5] «En el cómputo civil de los plazos no se excluyen los días inhábiles.»; whether it governs a leave from work
    the article does not say. -/
theorem units_of_days_differ :
    weddingLeave.unit = .calendar ∧ (bereavementLeave false .spouse).map (·.unit) = some .working ∧
    (illnessLeave .spouse).map (·.unit) = some .unsaid := by decide

/-- A journey lengthens only the short leave: it never reaches the ten days. -/
theorem journey_adds_two_only_to_three (r : Relation) :
    bereavementLeave true r = bereavementLeave false r ∨
    (bereavementLeave false r = some ⟨3, .working⟩ ∧ bereavementLeave true r = some ⟨5, .working⟩) := by
  cases r with
  | blood n => match n with
    | 0 | 1 | 2 => decide
    | n + 3 => left; rfl
  | affinity n => match n with
    | 0 | 1 | 2 => decide
    | n + 3 => left; rfl
  | _ => left; rfl

/-- Days with pay when the workplace cannot be reached: four, and longer while the circumstances last.
    [RDLEG:2015:2 art. 37] «Hasta cuatro días por imposibilidad de acceder al centro de trabajo o transitar por las vías de circulación necesarias
    para acudir al mismo, como consecuencia de las recomendaciones, limitaciones o prohibiciones al desplazamiento establecidas por las autoridades
    competentes, así como cuando concurra una situación de riesgo grave e inminente» «Transcurridos los cuatro días, el permiso se prolongará hasta que
    desaparezcan las circunstancias que lo justificaron, sin perjuicio de la posibilidad de la empresa de aplicar una suspensión del contrato de
    trabajo o una reducción de jornada derivada de fuerza mayor en los términos previstos en el artículo 47.6.» Work at a distance may be ordered where
    the job allows it. `suspendedFrom`: the first day of such a suspension, if any (0 is the first day of the obstacle). -/
def unreachablePaidDays (obstacleDays : Nat) (suspendedFrom : Option Nat) : Nat :=
  match suspendedFrom with
  | none => obstacleDays
  | some d => min obstacleDays (max 4 d)

/-- The suspension never eats into the first four days. -/
theorem four_days_are_safe (n : Nat) (s : Option Nat) : min n 4 ≤ unreachablePaidDays n s := by
  cases s <;> simp only [unreachablePaidDays] <;> omega

/-- Minutes of urgent absence for family reasons that are paid in a year, for a working day of `dayMinutes`.
    [RDLEG:2015:2 art. 37] «tendrá derecho a ausentarse del trabajo por causa de fuerza mayor cuando sea necesario por motivos familiares urgentes
    relacionados con familiares o personas convivientes, en caso de enfermedad o accidente que hagan indispensable su presencia inmediata» «tendrán
    derecho a que sean retribuidas las horas de ausencia por las causas previstas en el presente apartado equivalentes a cuatro días al año, conforme a
    lo establecido en convenio colectivo o, en su defecto, en acuerdo entre la empresa y la representación legal de las personas trabajadoras» -/
def urgentFamilyPaidMinutes (dayMinutes absent : Nat) : Nat := min absent (4 * dayMinutes)

/-! ## Care of an infant (art. 37.4 and 37.5) -/

/-- Minutes a day for the care of an infant, for `children` born, adopted or taken in together.
    [RDLEG:2015:2 art. 37] «tendrán derecho a una hora de ausencia del trabajo, que podrán dividir en dos fracciones, para el cuidado del lactante
    hasta que este cumpla nueve meses. La duración del permiso se incrementará proporcionalmente en los casos de nacimiento, adopción, guarda con
    fines de adopción o acogimiento múltiples.» -/
def nursingMinutes (children : Nat) : Nat := 60 * children

/-- How the worker uses it: the choice is the worker's.
    [RDLEG:2015:2 art. 37] «Quien ejerza este derecho, por su voluntad, podrá sustituirlo por una reducción de su jornada en media hora con la misma
    finalidad o acumularlo en jornadas completas.» -/
inductive NursingForm where
  | hourOff | halfHourShorter | wholeDays
  deriving DecidableEq, Repr

/-- First day after the nursing leave, and whether pay is reduced on `day`. `bothAlike`: both parents use the right with the same length and form.
    [RDLEG:2015:2 art. 37] «Cuando ambas personas progenitoras, adoptantes, guardadoras o acogedoras ejerzan este derecho con la misma duración y
    régimen, el periodo de disfrute podrá extenderse hasta que el lactante cumpla doce meses, con reducción proporcional del salario a partir del
    cumplimiento de los nueve meses.» It is no family pot: «constituye un derecho individual de las personas trabajadoras sin que pueda transferirse su
    ejercicio». Two workers of one firm: «No obstante, si dos personas trabajadoras de la misma empresa ejercen este derecho por el mismo sujeto
    causante, podrá limitarse su ejercicio simultáneo por razones fundadas y objetivas de funcionamiento de la empresa, debidamente motivadas por
    escrito, debiendo en tal caso la empresa ofrecer un plan alternativo» -/
def nursingEnds (birth : Date) (bothAlike : Bool) : Date := birth.addMonths (if bothAlike then 12 else 9)

def nursingPaid (birth day : Date) : Prop := birth ≤ day ∧ day < birth.addMonths 9

instance (a b : Date) : Decidable (nursingPaid a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The three months gained by sharing are always without the pay of the hour. -/
theorem extension_is_unpaid (birth day : Date) (h : birth.addMonths 9 ≤ day) : ¬ nursingPaid birth day := by
  intro k
  exact Int.not_le.2 k.2 h

theorem sharing_never_shortens (birth : Date) (hb : Real birth) (b : Bool) : nursingEnds birth false ≤ nursingEnds birth b := by
  cases b
  · exact Date.le_refl _
  · exact addMonths_mono birth hb (by decide)

/-- Premature birth, or a newborn who must stay in hospital: paid minutes of absence and the most minutes by which the day may be shortened besides.
    [RDLEG:2015:2 art. 37] «tendrán derecho a ausentarse del trabajo durante una hora en el caso de nacimiento prematuro de hijo o hija, o que, por
    cualquier causa, deban permanecer hospitalizados a continuación del parto. Asimismo, tendrán derecho a reducir su jornada de trabajo hasta un
    máximo de dos horas, con la disminución proporcional del salario.» -/
def newbornInHospital : Nat × Nat := (60, 120)

/-! ## Reduced hours for care (art. 37.6 and 37.7) -/

/-- Whose care gives the right to shorter days. -/
inductive CaredFor where
  | child (birth : Date)                                 -- in legal custody and direct care of the worker
  | disabledPerson (paidWork : Bool)                     -- the same
  | relative (r : Relation) (cannotCope paidWork palliative : Bool)
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 37] «Quien por razones de guarda legal tenga a su cuidado directo algún menor de doce años o una persona con discapacidad que no
    desempeñe una actividad retribuida tendrá derecho a una reducción de la jornada de trabajo diaria» «Tendrá el mismo derecho quien precise
    encargarse del cuidado directo del cónyuge o pareja de hecho, o de un familiar hasta el segundo grado de consanguinidad o afinidad, incluido el
    familiar consanguíneo de la pareja de hecho, que por razones de edad, accidente o enfermedad no pueda valerse por sí mismo y no desempeñe
    actividad retribuida, o que requiera cuidados paliativos.» -/
def careReductionRight (day : Date) : CaredFor → Bool
  | .child birth => decide (birth ≤ day ∧ day < birth.addYears 12)
  | .disabledPerson paidWork => !paidWork
  | .relative r cannotCope paidWork palliative =>
      (match r with
        | .spouse | .registeredPartner => true
        | .blood n | .affinity n | .bloodOfPartner n => decide (1 ≤ n ∧ n ≤ 2)
        | .sharesHome _ | .other => false) && ((cannotCope && !paidWork) || palliative)

/-- Whether a working day of `full` minutes may be shortened by `cut`.
    [RDLEG:2015:2 art. 37] «con la disminución proporcional del salario entre, al menos, un octavo y un máximo de la mitad de la duración de aquella» -/
def careReductionWithin (full cut : Nat) : Prop := full ≤ 8 * cut ∧ 2 * cut ≤ full

/-- For a child with cancer or another serious illness: [RDLEG:2015:2 art. 37] «con la disminución proporcional del salario de, al menos, la mitad de la
    duración de aquella, para el cuidado, durante la hospitalización o tratamiento continuado, del menor a su cargo afectado por cáncer u otra
    enfermedad grave» No upper bound is named; reading adopted: some work must remain, or it would be no reduction. -/
def illnessReductionWithin (full cut : Nat) : Prop := full ≤ 2 * cut ∧ cut < full

instance (f c : Nat) : Decidable (careReductionWithin f c) := inferInstanceAs (Decidable (_ ∧ _))
instance (f c : Nat) : Decidable (illnessReductionWithin f c) := inferInstanceAs (Decidable (_ ∧ _))

/-- Wage of the shortened day. -/
def reducedPay (wage : NatCents) (full cut : Nat) : NatCents := wage * (full - cut) / full

/-- The two scales meet only at one half. -/
theorem scales_meet_at_half (full cut : Nat) (h : careReductionWithin full cut) (k : illnessReductionWithin full cut) :
    2 * cut = full := by
  unfold careReductionWithin at h; unfold illnessReductionWithin at k; omega

/-- With the ordinary reduction the worker keeps at least half of the wage, rounded down to the cent. -/
theorem half_the_wage_remains (wage full cut : Nat) (hf : 0 < full) (h : careReductionWithin full cut) :
    wage / 2 ≤ reducedPay wage full cut := by
  unfold careReductionWithin at h
  unfold reducedPay
  rw [Nat.le_div_iff_mul_le hf]
  have h1 : full ≤ 2 * (full - cut) := by omega
  calc wage / 2 * full ≤ wage / 2 * (2 * (full - cut)) := Nat.mul_le_mul_left _ h1
    _ = (wage / 2 * 2) * (full - cut) := by rw [Nat.mul_assoc]
    _ ≤ wage * (full - cut) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- A child, or former child, seriously ill. The report of the public health service on the need of care is the input `needsCare`. -/
structure IllChild where
  birth : Date
  /-- cancer or other serious illness with a stay in hospital or continued treatment, and direct, continuous and permanent care, certified -/
  needsCare : Bool
  /-- the illness was diagnosed before the age of eighteen -/
  diagnosedAsMinor : Bool
  /-- a degree of disability of 65 per cent or more, shown before the age of 23 -/
  disabledBefore23 : Bool
  /-- a degree of disability of 65 per cent or more, or grade III of dependency, now -/
  disabledOrDependent : Bool
  livesWithWorker : Bool
  /-- the reduction was held until the age of 26: the letter lets it go on, it does not open it anew -/
  heldUntil26 : Bool
  deriving DecidableEq, Repr

/-- Whether the right to the reduction for a seriously ill child exists on `day`.
    [RDLEG:2015:2 art. 37] «como máximo, hasta que el hijo o persona que hubiere sido objeto de acogimiento permanente o de guarda con fines de adopción
    cumpla los dieciocho años, si bien podrá extenderse hasta los veintitrés años cuando persistiera el padecimiento del cáncer o enfermedad grave,
    diagnosticada anteriormente» «No obstante, cumplidos los 18 años, se podrá reconocer el derecho a la reducción de jornada hasta que el causante
    cumpla 23 años en los supuestos de padecimiento de cáncer o enfermedad grave diagnosticada antes de alcanzar la mayoría de edad, siempre que en el
    momento de la solicitud se acrediten los requisitos establecidos en el párrafo anterior, salvo la edad.» «se mantendrá el derecho a la reducción de
    jornada hasta que el causante cumpla 26 años si antes de alcanzar los 23 años acreditara, además, un grado de discapacidad igual o superior al 65
    por ciento. Excepcionalmente se mantendrá el derecho a la reducción de jornada más allá de los 26 años en aquellos casos en los que la persona
    causante acredite una discapacidad igual o superior al 65 por ciento, o bien tenga reconocido el grado III de dependencia, siempre que persista la
    convivencia con la persona beneficiaria»
    Not modelled: separated parents (the one the child lives with has the right), the spouse of the ill person, who then has it. -/
def IllChild.reductionRight (c : IllChild) (day : Date) : Bool :=
  c.needsCare && decide (c.birth ≤ day) &&
    (decide (day < c.birth.addYears 18) ||
      (c.diagnosedAsMinor &&
        (decide (day < c.birth.addYears 23) ||
          (c.disabledBefore23 && decide (day < c.birth.addYears 26)) ||
          (decide (c.birth.addYears 26 ≤ day) && c.disabledOrDependent && c.livesWithWorker && c.heldUntil26))))

/-- Dependency of grade III without a disability of 65 per cent shown before 23 does not carry the right from 23 to 26, so there is nothing to go on
    with at 26. The benefit has the same words; see `SicknessAndBirthBenefits`. -/
theorem grade_three_alone_ends_at_23 :
    let c : IllChild := ⟨⟨2003, 3, 1⟩, true, true, false, true, true, false⟩
    c.reductionRight ⟨2026, 2, 28⟩ = true ∧ c.reductionRight ⟨2026, 3, 1⟩ = false ∧ c.reductionRight ⟨2029, 3, 1⟩ = false := by decide

example : let c : IllChild := ⟨⟨2003, 3, 1⟩, true, true, true, true, true, true⟩
    c.reductionRight ⟨2029, 2, 28⟩ = true ∧ c.reductionRight ⟨2029, 3, 1⟩ = true := by decide

/-- Who fixes the hours of the nursing leave and of the reductions.
    [RDLEG:2015:2 art. 37] «La concreción horaria y la determinación de los permisos y reducciones de jornada, previstos en los apartados 4, 5 y 6,
    corresponderán a la persona trabajadora dentro de su jornada ordinaria. No obstante, los convenios colectivos podrán establecer criterios para la
    concreción horaria de la reducción de jornada a que se refiere el apartado 6» -/
inductive HoursFixedBy where
  | worker | workerWithinAgreedCriteria
  deriving DecidableEq, Repr

def hoursFixedBy (reductionForCare criteriaInCollectiveAgreement : Bool) : HoursFixedBy :=
  if reductionForCare && criteriaInCollectiveAgreement then .workerWithinAgreedCriteria else .worker

/-- Latest day on which the worker must announce the nursing leave or the reduction.
    [RDLEG:2015:2 art. 37] «La persona trabajadora, salvo fuerza mayor, deberá preavisar al empresario con una antelación de quince días o la que se
    determine en el convenio colectivo aplicable, precisando la fecha en que iniciará y finalizará» -/
def reductionNoticeBy (start : Date) (collectiveAgreement : Option Nat) (forceMajeure : Bool) : Date :=
  if forceMajeure then start else start.addDays (-(collectiveAgreement.getD 15 : Int))

/-! ## Request to adapt the hours (art. 34.8) -/

/-- For whose care the worker may ask for other hours or another way of working, also at a distance. -/
inductive AdaptationFor where
  | child (birth : Date)
  /-- `cannotCope`: by age, accident or illness; `palliative`: needs palliative care -/
  | person (r : Relation) (cannotCope palliative : Bool)
  deriving DecidableEq, Repr

/-- Whether the request may be made; that it is reasonable and proportionate is assessed.
    [RDLEG:2015:2 art. 34] «las personas trabajadoras tienen derecho a efectuar dicha solicitud hasta que los hijos o hijas cumplan doce años.» «tendrán
    ese derecho aquellas que tengan necesidades de cuidado respecto de los hijos e hijas mayores de doce años, el cónyuge o pareja de hecho, familiares
    por consanguinidad hasta el segundo grado de la persona trabajadora, así como de otras personas dependientes cuando, en este último caso, convivan en
    el mismo domicilio, y que por razones de edad, accidente o enfermedad no puedan valerse por sí mismos o que requieran cuidados paliativos» A child
    over twelve is `person (.blood 1)`. Parents-in-law count only if they live in the same home (`sharesHome`); art. 37.6 has them. -/
def mayAskAdaptation (day : Date) : AdaptationFor → Bool
  | .child birth => decide (birth ≤ day ∧ day < birth.addYears 12)
  | .person r cannotCope palliative =>
      (match r with
        | .spouse | .registeredPartner => true
        | .blood n => decide (1 ≤ n ∧ n ≤ 2)
        | .sharesHome _ => true
        | .affinity _ | .bloodOfPartner _ | .other => false) && (cannotCope || palliative)

example : mayAskAdaptation ⟨2026, 12, 1⟩ (.child ⟨2014, 12, 1⟩) = false ∧ mayAskAdaptation ⟨2026, 11, 30⟩ (.child ⟨2014, 12, 1⟩) = true ∧
    mayAskAdaptation ⟨2026, 12, 1⟩ (.person (.affinity 1) true false) = false := by decide

/-- What the firm answers in writing at the end of the talks.
    [RDLEG:2015:2 art. 34] «la empresa, por escrito, comunicará la aceptación de la petición. En caso contrario, planteará una propuesta alternativa» «o
    bien manifestará la negativa a su ejercicio. Cuando se plantee una propuesta alternativa o se deniegue la petición, se motivarán las razones objetivas» -/
inductive AdaptationAnswer where
  | accepted | alternative | refused
  deriving DecidableEq, Repr

def AdaptationAnswer.inOrder (a : AdaptationAnswer) (inWriting objectiveReasons : Bool) : Bool := inWriting && (a = .accepted || objectiveReasons)

/-- Whether the request counts as granted because no reasoned refusal came within the fifteen days.
    [RDLEG:2015:2 art. 34] «abrirá un proceso de negociación con esta que tendrá que desarrollarse con la máxima celeridad y, en todo caso, durante un
    periodo máximo de quince días, presumiéndose su concesión si no concurre oposición motivada expresa en este plazo» «Lo dispuesto en los párrafos
    anteriores se entiende, en todo caso, sin perjuicio de los permisos a los que tenga derecho la persona trabajadora de acuerdo con lo establecido en
    los artículos 37 y 48 bis.» The procedure of a collective agreement comes first where there is one. -/
def adaptationPresumedGranted (requested on : Date) (reasonedRefusal : Option Date) : Prop :=
  requested.addDays 15 < on ∧ ∀ r ∈ reasonedRefusal, requested.addDays 15 < r

instance (a b : Date) (r : Option Date) : Decidable (adaptationPresumedGranted a b r) := by
  unfold adaptationPresumedGranted; cases r <;> simp <;> infer_instance

/-! ## Leave of absence for care (art. 46.3) -/

inductive CareLeaveFor where
  | child | relative
  deriving DecidableEq, Repr

/-- Last day of the leave. For a child the three years run from the birth, or from the decision on adoption or fostering, whenever the leave begins.
    [RDLEG:2015:2 art. 46] «un periodo de excedencia de duración no superior a tres años para atender al cuidado de cada hijo, tanto cuando lo sea por
    naturaleza, como por adopción, o en los supuestos de guarda con fines de adopción o acogimiento permanente, a contar desde la fecha de nacimiento o,
    en su caso, de la resolución judicial o administrativa» «de duración no superior a dos años, salvo que se establezca una duración mayor por
    negociación colectiva, los trabajadores para atender al cuidado del cónyuge o pareja de hecho, o de un familiar hasta el segundo grado» who cannot
    look after himself and does no paid work. No length of service is asked for. -/
def careLeaveLatestEnd (w : CareLeaveFor) (birthOrDecision start : Date) (agreedMonths : Option Nat) : Date :=
  match w with
  | .child => birthOrDecision.addYears 3
  | .relative => start.addMonths (max 24 (agreedMonths.getD 0))

inductive LargeFamily where
  | none | general | special
  deriving DecidableEq, Repr

/-- Months for which the very post is kept. Afterwards a post of the same group is.
    [RDLEG:2015:2 art. 46] «Durante el primer año tendrá derecho a la reserva de su puesto de trabajo. Transcurrido dicho plazo, la reserva quedará
    referida a un puesto de trabajo del mismo grupo profesional o categoría equivalente.» «se extenderá hasta un máximo de quince meses cuando se trate de
    una familia numerosa de categoría general, y hasta un máximo de dieciocho meses si se trata de categoría especial. Cuando la persona ejerza este
    derecho con la misma duración y régimen que el otro progenitor, la reserva de puesto de trabajo se extenderá hasta un máximo de dieciocho meses.» -/
def samePostMonths (f : LargeFamily) (alikeWithOtherParent : Bool) : Nat :=
  if alikeWithOtherParent then 18 else
    match f with
    | .none => 12
    | .general => 15
    | .special => 18

theorem samePostMonths_bounds (f : LargeFamily) (b : Bool) : 12 ≤ samePostMonths f b ∧ samePostMonths f b ≤ 18 := by
  cases f <;> cases b <;> decide

/-- For a child whose leave begins at birth the post itself is never kept to the end of a full leave. -/
theorem post_not_kept_for_three_years (f : LargeFamily) (b : Bool) (birth : Date) (h : Real birth) :
    birth.addMonths (samePostMonths f b) < careLeaveLatestEnd .child birth birth none :=
  addMonths_strict birth h (by have := (samePostMonths_bounds f b).2; omega)

/-! ## Suspension for birth, adoption and fostering (art. 48.4 to 48.6) -/

/-- Weeks of one parent by the three parts of the leave. -/
structure BirthWeeks where
  compulsory : Nat
  firstYear : Nat
  untilEight : Nat
  deriving DecidableEq, Repr

def BirthWeeks.total (w : BirthWeeks) : Nat := w.compulsory + w.firstYear + w.untilEight

/-- First day of the wording of today, and of the one before it. -/
def wordingFrom : Date := ⟨2026, 11, 26⟩
def wordingOf2025From : Date := ⟨2025, 7, 31⟩

/-- Weeks of each parent, by the wording in force on the day of the birth, or of the decision on adoption or fostering; `sole`: there is a single
    parent. Reading adopted: that day decides. The decree-laws that changed the article may have given the new weeks also to earlier births; their
    transitional rules are not in the consolidated text.
    [RDLEG:2015:2 art. 48] «suspenderá el contrato de trabajo de la madre biológica y el del progenitor distinto de la madre biológica durante veinte
    semanas. En el supuesto de monoparentalidad, por existir una única persona progenitora, el periodo de suspensión será de treinta y cuatro semanas.»
    «Seis semanas ininterrumpidas inmediatamente posteriores al parto serán obligatorias y habrán de disfrutarse a jornada completa.» «Once semanas,
    veintidós en el caso de monoparentalidad, que podrán distribuirse a voluntad de la persona trabajadora, en períodos semanales a disfrutar de forma
    acumulada o interrumpida» «Tres semanas, seis en el caso de monoparentalidad, para el cuidado del menor»
    The same weeks hold for adoption and fostering: «la suspensión tendrá una duración de veinte semanas para cada adoptante, guardador o acogedor»
    From 31 July 2025: [RDLEG:2015:2@2026-11-25 art. 48] «durante diecinueve semanas» «el periodo de suspensión será de treinta y dos semanas» «Dos
    semanas, cuatro en el caso de monoparentalidad, para el cuidado del menor»
    From 2021: [RDLEG:2015:2@2025-07-30 art. 48] «suspenderá el contrato de trabajo del progenitor distinto de la madre biológica durante 16 semanas, de
    las cuales serán obligatorias las seis semanas ininterrumpidas inmediatamente posteriores al parto» [RDLEG:2015:2 art. dt-13] «A partir de 1 de enero
    de 2021, cada progenitor disfrutará de igual periodo de suspensión»
    `none` before 2021, and for a single parent before 31 July 2025: that wording gave him nothing beyond the 16 weeks, and the Constitutional Court
    (judgment 140/2024) found paragraph 4 unconstitutional for it without annulling it; what follows is not in the text. -/
def birthWeeks (event : Date) (sole : Bool) : Option BirthWeeks :=
  if event < ⟨2021, 1, 1⟩ then none
  else if event < wordingOf2025From then (if sole then none else some ⟨6, 10, 0⟩)
  else if event < wordingFrom then some (if sole then ⟨6, 22, 4⟩ else ⟨6, 11, 2⟩)
  else some (if sole then ⟨6, 22, 6⟩ else ⟨6, 11, 3⟩)

theorem birthWeeks_cases (event : Date) (sole : Bool) (w : BirthWeeks) (h : birthWeeks event sole = some w) :
    (sole = true ∧ (w = ⟨6, 22, 4⟩ ∨ w = ⟨6, 22, 6⟩)) ∨ (sole = false ∧ (w = ⟨6, 10, 0⟩ ∨ w = ⟨6, 11, 2⟩ ∨ w = ⟨6, 11, 3⟩)) := by
  unfold birthWeeks at h
  cases sole <;> (repeat' split at h) <;> simp_all <;> subst h <;> simp

/-- The day before and the day of each change. -/
example : (birthWeeks ⟨2026, 11, 26⟩ false).map (·.total) = some 20 ∧ (birthWeeks ⟨2026, 11, 25⟩ false).map (·.total) = some 19 ∧
    (birthWeeks ⟨2026, 11, 25⟩ true).map (·.total) = some 32 ∧ (birthWeeks ⟨2025, 7, 30⟩ false).map (·.total) = some 16 ∧
    birthWeeks ⟨2025, 7, 30⟩ true = none := by decide

/-- The parts add up to the totals in the text. -/
theorem parts_add_up : (birthWeeks wordingFrom false).map (·.total) = some 20 ∧ (birthWeeks wordingFrom true).map (·.total) = some 34 := by decide

/-- Weeks in which the child has a parent at home, if two parents take turns as far as they can: the compulsory parts run at the same time. -/
def weeksCovered (w : BirthWeeks) (parents : Nat) : Nat := w.compulsory + parents * (w.firstYear + w.untilEight)

/-- A child with a single parent has as many weeks with a parent at home as one with two: 34, or 32 before 26 November 2026. The six weeks by which 34
    falls short of 2 × 20 are those that two parents must spend together. -/
theorem sole_parent_covers_as_long (event : Date) (one two : BirthWeeks) (h1 : birthWeeks event true = some one)
    (h2 : birthWeeks event false = some two) : weeksCovered one 1 = weeksCovered two 2 := by
  unfold birthWeeks at h1 h2
  repeat' split at h1
  all_goals simp_all
  all_goals subst h1; subst h2; decide

/-- Which part of the leave a week belongs to. -/
inductive Part where
  | compulsory | firstYear | untilEight
  deriving DecidableEq, Repr

/-- Whether an adoption or taking in gives the leave; a birth always does.
    [RDLEG:2015:2 art. 45] «de menores de seis años o de menores de edad mayores de seis años con discapacidad o que por sus circunstancias y
    experiencias personales o por provenir del extranjero, tengan especiales dificultades de inserción social y familiar debidamente acreditadas por los
    servicios sociales competentes» -/
def adoptionGivesLeave (birth decision : Date) (disabledOrCertifiedDifficulties : Bool) : Bool :=
  decide (decision < birth.addYears 6) || (decide (decision < birth.addYears 18) && disabledOrCertifiedDifficulties)

/-- Whether a week of the leave that begins on `day` lies in the time allowed for its part. `event`: the birth, or the decision on adoption or
    fostering; `birth`: that of the child, which matters to the last part. `aheadOf`: for the biological mother the expected day of birth, for an
    adoption abroad that needs a journey the day of the decision; otherwise `none`.
    [RDLEG:2015:2 art. 48] «ejercitarse desde la finalización de la suspensión obligatoria posterior al parto hasta que el hijo o la hija cumpla doce
    meses. No obstante, la madre biológica podrá anticipar su ejercicio hasta cuatro semanas antes de la fecha previsible del parto.» «hasta que el
    hijo o la hija cumpla los ocho años»
    For an adoption: «dentro de los doce meses siguientes a la resolución judicial por la que se constituya la adopción» «hasta que el menor cumpla los
    ocho años» «podrá iniciarse hasta cuatro semanas antes de la resolución por la que se constituye la adopción»
    Reading adopted: the week must end by that birthday, and the last part too begins only after the compulsory six weeks. -/
def weekInTime (event birth day : Date) (aheadOf : Option Date) : Part → Prop
  | .compulsory => event ≤ day ∧ day.addDays 7 ≤ event.addDays 42
  | .firstYear => (event.addDays 42 ≤ day ∧ day.addDays 7 ≤ event.addYears 1) ∨
      (match aheadOf with
        | none => False
        | some expected => expected.addDays (-28) ≤ day ∧ day < event)
  | .untilEight => event.addDays 42 ≤ day ∧ day.addDays 7 ≤ birth.addYears 8

instance (a c b : Date) (m : Option Date) (p : Part) : Decidable (weekInTime a c b m p) :=
  match p, m with
  | .compulsory, _ | .untilEight, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .firstYear, none => inferInstanceAs (Decidable (_ ∨ False))
  | .firstYear, some _ => inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- A child adopted at seven and a half: the first year outlasts the birthday that ends the last part. -/
example : weekInTime ⟨2027, 1, 11⟩ ⟨2019, 7, 1⟩ ⟨2027, 9, 6⟩ none .firstYear ∧ ¬ weekInTime ⟨2027, 1, 11⟩ ⟨2019, 7, 1⟩ ⟨2027, 9, 6⟩ none .untilEight := by decide

/-- Whether working part time, or notice of fewer days, needs the consent of the firm or breaks the rule.
    [RDLEG:2015:2 art. 48] «Las suspensiones previstas en las letras b) y c) podrán disfrutarse en régimen de jornada completa o de jornada parcial,
    previo acuerdo entre la empresa y la persona trabajadora» «deberá comunicar a la empresa, con una antelación mínima de quince días, el ejercicio de
    este derecho en los términos establecidos, en su caso, en los convenios colectivos» -/
def Part.partTimePossible (firmAgrees : Bool) : Part → Bool
  | .compulsory => false
  | .firstYear | .untilEight => firmAgrees

/-- The judgment of the Constitutional Court on paragraph 4 is told of at `birthWeeks`; it does not touch what follows. -/
def birthNoticeBy (start : Date) : Date := start.addDays (-15)

/-- What the firm may do when both parents work for it: limit the simultaneous use, for reasons in writing, and no more.
    [RDLEG:2015:2 art. 48] «la dirección empresarial podrá limitar su ejercicio simultáneo por razones fundadas y objetivas, debidamente motivadas por
    escrito» The right itself is «individual de la persona trabajadora sin que pueda transferirse su ejercicio al otro progenitor». -/
def mayLimitSimultaneousUse (sameFirm reasonsInWriting : Bool) : Bool := sameFirm && reasonsInWriting

/-- Days added while a newborn is in hospital. `condition`: premature with low weight, or in need of hospital care for a clinical condition.
    [RDLEG:2015:2 art. 48] «En los casos de parto prematuro con falta de peso y en aquellos otros en que el neonato precise, por alguna condición
    clínica, hospitalización a continuación del parto, por un periodo superior a siete días, el periodo de suspensión se ampliará en tantos días como el
    nacido se encuentre hospitalizado, con un máximo de trece semanas adicionales»
    In every stay after birth the leave may be counted from the discharge: «podrá computarse, a instancia de la madre biológica o del otro progenitor, a
    partir de la fecha del alta hospitalaria. Se excluyen de dicho cómputo las seis semanas posteriores al parto, de suspensión obligatoria del
    contrato de la madre biológica.» -/
def hospitalExtraDays (condition : Bool) (stay : Nat) : Nat := if condition && decide (7 < stay) then min stay 91 else 0

theorem hospitalExtraDays_mono (c : Bool) {a b : Nat} (h : a ≤ b) : hospitalExtraDays c a ≤ hospitalExtraDays c b := by
  cases c
  · simp [hospitalExtraDays]
  · simp only [hospitalExtraDays, Bool.true_and, decide_eq_true_eq]
    split <;> split <;> omega

/-- The step at the seventh day. A stay of seven days adds nothing, one of eight adds all eight, not the one day beyond the limit. -/
theorem hospital_cliff : hospitalExtraDays true 7 = 0 ∧ hospitalExtraDays true 8 = 8 := by decide

/-- Weeks added for a child with a disability and for each child beyond the first, per parent.
    [RDLEG:2015:2 art. 48] «tendrá una duración adicional de dos semanas, una para cada una de las personas progenitoras. Igual ampliación procederá en el
    supuesto de nacimiento, adopción, guarda con fines de adopción o acogimiento múltiple por cada hijo o hija distinta del primero. En caso de haber una
    única persona progenitora, esta podrá disfrutar de las ampliaciones completas»
    `disabledChildren` counts the children born with a disability; the text speaks of one: «En el supuesto de discapacidad del hijo o hija». -/
def extraWeeks (children : Nat) (disabledChild sole : Bool) : Nat :=
  ((children - 1) + (if disabledChild then 1 else 0)) * (if sole then 2 else 1)

/-- The extra weeks, unlike the base, are the same for a child whether it has one parent or two. -/
theorem extra_weeks_follow_the_child (n : Nat) (d : Bool) : extraWeeks n d true = 2 * extraWeeks n d false := by
  simp only [extraWeeks, ↓reduceIte, Bool.false_eq_true]; omega

/-- Weeks that a parent keeps if the child dies. [RDLEG:2015:2 art. 48] «En el supuesto de fallecimiento del hijo o hija, el periodo de suspensión no se
    verá reducido, salvo que, una vez finalizadas las seis semanas de descanso obligatorio, se solicite la reincorporación al puesto de trabajo.» «En caso
    de fallecimiento de uno de los progenitores, el otro progenitor podrá hacer uso de la totalidad o, en su caso, de la parte que reste de permiso.» -/
def weeksIfChildDies (w : BirthWeeks) (asksToReturnAfter : Option Nat) : Nat :=
  match asksToReturnAfter with
  | none => w.total
  | some weeks => min w.total (max w.compulsory weeks)

theorem six_weeks_even_then (w : BirthWeeks) (r : Option Nat) : w.compulsory ≤ weeksIfChildDies w r := by
  cases r <;> simp only [weeksIfChildDies, BirthWeeks.total] <;> omega

/-- A clause by which a parent gives up any week, or promises it to the other parent, does not hold. -/
theorem no_week_can_be_given_up (event : Date) (sole : Bool) (w : BirthWeeks) (h : birthWeeks event sole = some w) (agreed : Nat)
    (k : agreed < 16) : ¬ clauseHolds w.total agreed := by
  unfold clauseHolds
  rcases birthWeeks_cases event sole w h with ⟨_, r⟩ | ⟨_, r⟩
  · rcases r with r | r <;> subst r <;> simp [BirthWeeks.total] <;> omega
  · rcases r with r | r | r <;> subst r <;> simp [BirthWeeks.total] <;> omega

/-! ## Risk in pregnancy (art. 48.7) and parental leave (art. 48 bis) -/

/-- Paragraph 7 of art. 48, which the judgment of the Constitutional Court does not concern.
    Last day of the suspension for risk while nursing if the risk goes on: the child reaches nine months. The one for risk in pregnancy ends when the
    leave for birth begins. [RDLEG:2015:2 art. 48] «la suspensión del contrato finalizará el día en que se inicie la suspensión del contrato por parto o el
    lactante cumpla nueve meses, respectivamente, o, en ambos casos, cuando desaparezca la imposibilidad de la trabajadora de reincorporarse a su puesto
    anterior o a otro compatible con su estado» -/
def nursingRiskEnds (birth : Date) (possibleAgain : Option Date) : Date :=
  match possibleAgain with
  | none => birth.addMonths 9
  | some d => Date.min d (birth.addMonths 9)

/-- The parental leave: at most eight weeks. Reading adopted: for each child, until the child is eight. `takenDays` counts the days already used.
    [RDLEG:2015:2 art. 48-bis] «Las personas trabajadoras tendrán derecho a un permiso parental, para el cuidado de hijo, hija o menor acogido por tiempo
    superior a un año, hasta el momento en que el menor cumpla ocho años. Este permiso, que tendrá una duración no superior a ocho semanas, continuas o
    discontinuas, podrá disfrutarse a tiempo completo, o en régimen de jornada a tiempo parcial» «sin que pueda transferirse su ejercicio» -/
def parentalLeaveAllowed (birth start : Date) (takenDays days : Nat) : Prop :=
  birth ≤ start ∧ start.addDays days ≤ birth.addYears 8 ∧ takenDays + days ≤ 56

instance (a b : Date) (t d : Nat) : Decidable (parentalLeaveAllowed a b t d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Latest day of notice. [RDLEG:2015:2 art. 48-bis] «debiendo comunicarlo a la empresa con una antelación de diez días o la concretada por los convenios
    colectivos, salvo fuerza mayor» -/
def parentalNoticeBy (start : Date) (collectiveAgreement : Option Nat) (forceMajeure : Bool) : Date :=
  if forceMajeure then start else start.addDays (-(collectiveAgreement.getD 10 : Int))

/-- Whether the firm may put the leave off (never refuse it).
    [RDLEG:2015:2 art. 48-bis] «En caso de que dos o más personas trabajadoras generasen este derecho por el mismo sujeto causante o en otros supuestos
    definidos por los convenios colectivos en los que el disfrute del permiso parental en el período solicitado altere seriamente el correcto
    funcionamiento de la empresa, ésta podrá aplazar la concesión del permiso por un período razonable, justificándolo por escrito y después de haber
    ofrecido una alternativa de disfrute igual de flexible.» Reading adopted: the serious disturbance is required in both cases. -/
def mayPostponeParental (sameChildOrAgreedCase seriousDisturbance inWriting alternativeOffered : Bool) : Bool :=
  sameChildOrAgreedCase && seriousDisturbance && inWriting && alternativeOffered

/-- The leave is a suspension, so the employer owes no wage for it, and art. 48 bis names no benefit.
    [RDLEG:2015:2 art. 45] «Disfrute del permiso parental.» «La suspensión exonera de las obligaciones recíprocas de trabajar y remunerar el trabajo.» -/
def wageForSuspendedDays (dailyWage : NatCents) (workedDays _suspendedDays : Nat) : NatCents := dailyWage * workedDays

/-! ## Protection against dismissal (artt. 53.4 and 55.5) -/

/-- Rights of parents and carers that matter for the protection. -/
inductive Right where
  | illnessOfRelative      -- 37.3.b
  | bereavement            -- 37.3.b bis
  | nursing | newbornInHospital | reducedHours   -- 37.4, 37.5, 37.6
  | adaptedHours           -- 34.8
  | careLeave              -- 46.3
  | urgentFamilyAbsence    -- 37.9
  | parentalLeave          -- 48 bis
  | birthOrAdoptionLeave   -- 45.1.d
  | riskSuspension         -- 45.1.e
  deriving DecidableEq, Repr

/-- The worker has only asked for the right, or is using it on the day of the dismissal (or the notice would end while it is used). -/
inductive Stage where
  | asked | using
  deriving DecidableEq, Repr

/-- Whether the dismissal of a worker who has asked for a right, or uses it, is void unless the employer justifies it.
    [RDLEG:2015:2 art. 55] «El de las personas trabajadoras durante los periodos de suspensión del contrato de trabajo por nacimiento, adopción, guarda con
    fines de adopción, acogimiento, riesgo durante el embarazo, riesgo durante la lactancia natural a que se refiere el artículo 45.1.d) y e), disfrute del
    permiso parental a que se refiere el artículo 48 bis, o por enfermedades causadas por embarazo, parto o lactancia natural, o cuando se notifique la
    decisión en una fecha tal que el plazo de preaviso concedido finalice dentro de dichos periodos.» «el de las personas trabajadoras que hayan
    solicitado uno de los permisos a los que se refieren los apartados 3.b), 4, 5 y 6 del artículo 37, o estén disfrutando de ellos, o hayan solicitado o
    estén disfrutando de las adaptaciones de jornada previstas en el artículo 34.8 o la excedencia prevista en el artículo 46.3» -/
def protectedRight : Right → Stage → Bool
  | .illnessOfRelative, _ | .nursing, _ | .newbornInHospital, _ | .reducedHours, _ | .adaptedHours, _ | .careLeave, _ => true
  | .parentalLeave, .using | .birthOrAdoptionLeave, .using | .riskSuspension, .using => true
  | .parentalLeave, .asked | .birthOrAdoptionLeave, .asked | .riskSuspension, .asked => false
  | .bereavement, _ | .urgentFamilyAbsence, _ => false

/-- FINDING: whoever has asked for shorter hours is protected from the request on; whoever has announced a parental leave, for which ten days of
    notice are due, only from its first day. By the letter of the lists the days between notice and leave are open, unless the notice of dismissal
    ends in the leave. The bereaved and those called away by an emergency at home are not on the lists either.
    A dismissal for having used a right can still be void as a breach of fundamental rights, which a court must assess. -/
theorem announced_parental_leave_unprotected :
    protectedRight .reducedHours .asked = true ∧ protectedRight .parentalLeave .asked = false ∧
    protectedRight .parentalLeave .using = true ∧ protectedRight .bereavement .using = false := by decide

/-- Whether a worker is protected after the return from the leave for birth or adoption.
    [RDLEG:2015:2 art. 55] «El de las personas trabajadoras después de haberse reintegrado al trabajo al finalizar los periodos de suspensión del contrato
    por nacimiento, adopción, guarda con fines de adopción o acogimiento, a que se refiere el artículo 45.1.d), siempre que no hubieran transcurrido más
    de doce meses desde la fecha del nacimiento, la adopción, la guarda con fines de adopción o el acogimiento.» -/
def protectedAfterReturn (event day : Date) : Prop := day ≤ event.addMonths 12

instance (a b : Date) : Decidable (protectedAfterReturn a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- Whether an expectant mother is protected: from the beginning of the pregnancy, whether the employer knew of it or not.
    [RDLEG:2015:2 art. 55] «El de las trabajadoras embarazadas, desde la fecha de inicio del embarazo hasta el comienzo del periodo de suspensión a que se
    refiere la letra a)» -/
def protectedInPregnancy (began day : Date) : Prop := began ≤ day

instance (a b : Date) : Decidable (protectedInPregnancy a b) := inferInstanceAs (Decidable (_ ≤ _))

inductive Outcome where
  | isVoid | fair | notVoidByTheseRules
  deriving DecidableEq, Repr

/-- Fate of a dismissal in the protected cases: void unless it is found lawful for reasons that have nothing to do with them.
    [RDLEG:2015:2 art. 55] «Lo establecido en las letras anteriores será de aplicación, salvo que, en esos casos, se declare la procedencia del despido por
    motivos no relacionados con el embarazo o con el ejercicio del derecho a los permisos y excedencia señalados.»
    [RDLEG:2015:2 art. 53] «Lo establecido en las letras anteriores será de aplicación, salvo que, en esos casos, se declare la procedencia de la decisión
    extintiva por motivos no relacionados con el embarazo o con el ejercicio del derecho a los permisos y excedencia señalados. Para considerarse
    procedente deberá acreditarse suficientemente que la causa objetiva que sustenta el despido requiere concretamente la extinción del contrato de la
    persona referida.» -/
def dismissalOutcome (isProtected : Bool) (justifiedForUnrelatedReasons : Finding) : Option Outcome :=
  if isProtected then justifiedForUnrelatedReasons.decide .fair .isVoid else some .notVoidByTheseRules

/-- In the protected time there is no middle: the dismissal is lawful or void, never merely unfair (*improcedente*) with compensation. -/
theorem no_unfair_dismissal_of_parents (f : Finding) : dismissalOutcome true f ≠ some .notVoidByTheseRules := by
  cases f <;> decide

/-- FINDING: the last three weeks of leave can be taken until the child is eight, the protection after the return ends twelve months after the birth. A
    parent back at work who has announced such a week for the third year is protected neither as returned nor, until the week begins, as on leave. -/
theorem weeks_until_eight_outlive_protection :
    weekInTime ⟨2026, 12, 1⟩ ⟨2026, 12, 1⟩ ⟨2029, 6, 4⟩ none .untilEight ∧ ¬ protectedAfterReturn ⟨2026, 12, 1⟩ ⟨2029, 5, 25⟩ ∧
    protectedRight .birthOrAdoptionLeave .asked = false := by decide

/-! ## Worked cases -/

/-- Child born on 1 December 2026: nursing hour until 31 August 2027, or until 30 November if both parents use it alike; care leave until the third
    birthday; the child's twelfth birthday ends the right to shorter hours. -/
theorem child_of_december_2026 :
    let birth : Date := ⟨2026, 12, 1⟩
    nursingEnds birth false = ⟨2027, 9, 1⟩ ∧ nursingEnds birth true = ⟨2027, 12, 1⟩ ∧
    careLeaveLatestEnd .child birth ⟨2028, 1, 1⟩ none = ⟨2029, 12, 1⟩ ∧
    careReductionRight ⟨2038, 11, 30⟩ (.child birth) = true ∧ careReductionRight ⟨2038, 12, 1⟩ (.child birth) = false := by decide

/-- Eight hours may be cut by one to four; an hour a week would be too little, five hours too much. -/
theorem eight_hour_day :
    careReductionWithin 480 60 ∧ careReductionWithin 480 240 ∧ ¬ careReductionWithin 480 59 ∧ ¬ careReductionWithin 480 300 ∧
    reducedPay (euros 80) 480 120 = euros 60 := by decide

/-- A clause that grants two days for the death of a parent, or parental leave of four weeks, does not hold. -/
theorem short_clauses_do_not_hold : ¬ clauseHolds 10 2 ∧ ¬ clauseHolds 56 28 ∧ clauseHolds 15 20 := by decide

end SpanishLaw.Labour.ParentsAndLeave
