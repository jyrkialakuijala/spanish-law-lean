import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Part-time work, complementary hours, relief contract

COVERS RDLEG:2015:2 12, dt-6
LEFT OUT RDLEG:2015:2 12: how work and pension are combined over the year (art. 12.6, 12.7)
LEFT OUT RDLEG:2015:2 12: equal rights and training of part-time employees (art. 12.4 d), f))

Arts. 12.4 e) and 12.5 d) have their present wording from 19 November 2026 (Real Decreto-ley 39/2026). No text says whether the notice and the pay for
hours called off hold for pacts made before that day (`Contracts.newWordingBinds`). Hours are entered in minutes over one and the same period (a
day, a week, a month or a year) for the employee and the full-time colleague.
-/

namespace SpanishLaw.Labour.PartTime

open SpanishLaw.Core

/-! ## Part time and its form -/

/-- The full time with which the contract is compared. [RDLEG:2015:2 art. 12] «se entenderá por “trabajador a tiempo completo comparable” a un
    trabajador a tiempo completo de la misma empresa y centro de trabajo, con el mismo tipo de contrato de trabajo y que realice un trabajo idéntico
    o similar. Si en la empresa no hubiera ningún trabajador comparable a tiempo completo, se considerará la jornada a tiempo completo prevista en el
    convenio colectivo de aplicación o, en su defecto, la jornada máxima legal.» -/
def fullTime (comparable agreement : Option Nat) (legalMax : Nat) : Nat := comparable.getD (agreement.getD legalMax)

/-- [RDLEG:2015:2 art. 12] «El contrato de trabajo se entenderá celebrado a tiempo parcial cuando se haya acordado la prestación de servicios durante
    un número de horas al día, a la semana, al mes o al año, inferior a la jornada de trabajo de un trabajador a tiempo completo comparable.» An hour
    less is enough. -/
def isPartTime (ordinary full : Nat) : Bool := decide (ordinary < full)

/-- What the employer has to do for the hours to be believed. -/
structure Papers where
  written : Bool
  /-- The number of ordinary hours is in the contract. -/
  hoursStated : Bool
  /-- And so is their distribution, as the collective agreement provides. -/
  distributionStated : Bool
  /-- Hours registered day by day and added up each month. -/
  registered : Bool
  /-- A copy of the monthly summary given with the pay slip. -/
  copyGiven : Bool
  /-- The summaries kept for four years. -/
  summariesKept : Bool
  deriving DecidableEq, Repr

/-- Whether the contract is presumed to be for full time. [RDLEG:2015:2 art. 12] «De no observarse estas exigencias, el contrato se presumirá
    celebrado a jornada completa, salvo prueba en contrario que acredite el carácter parcial de los servicios.» «En caso de incumplimiento de las
    referidas obligaciones de registro, el contrato se presumirá celebrado a jornada completa, salvo prueba en contrario que acredite el carácter
    parcial de los servicios.» -/
def presumedFullTime (p : Papers) (provenPartial : Bool) : Bool :=
  !(p.written && p.hoursStated && p.distributionStated && p.registered && p.copyGiven && p.summariesKept) && !provenPartial

/-- A perfect contract does not help an employer who gives no monthly copy. -/
theorem missing_copy (p : Papers) (h : p.copyGiven = false) : presumedFullTime p false = true := by simp [presumedFullTime, h]

/-- Last day of the four years for which a monthly summary is kept. [RDLEG:2015:2 art. 12] «El empresario deberá conservar los resúmenes mensuales
    de los registros de jornada durante un periodo mínimo de cuatro años.» -/
def keepSummaryUntil (monthEnd : Date) : Date := civilExpiry monthEnd (.years 4)

/-- Breaks in a day shorter than a full one. [RDLEG:2015:2 art. 12] «solo será posible efectuar una única interrupción en dicha jornada diaria, salvo
    que se disponga otra cosa mediante convenio colectivo» -/
def interruptionsOk (interruptions : Nat) (agreementMax : Option Nat) (shorterThanFullDay : Bool) : Bool :=
  !shorterThanFullDay || decide (interruptions ≤ agreementMax.getD 1)

/-- Whether the employer may change full time into part time or the reverse. [RDLEG:2015:2 art. 12] «tendrá siempre carácter voluntario para el
    trabajador y no se podrá imponer de forma unilateral o como consecuencia de una modificación sustancial de condiciones de trabajo al amparo de lo
    dispuesto en el artículo 41.1.a)» «sin perjuicio de las medidas que, de conformidad con lo dispuesto en los artículos 51 y 52.c), puedan
    adoptarse por causas económicas, técnicas, organizativas o de producción» A dismissal for the refusal itself is not allowed; one for such causes
    is. The reduction of hours of art. 47 is another thing (module Suspension). -/
def conversionBinds (employeeAgrees : Bool) : Bool := employeeAgrees

/-! ## Complementary hours -/

/-- A part-time contract; hours in minutes over the period chosen, and a week on the average of the year. -/
structure Contract where
  ordinary : Nat
  full : Nat
  weeklyAverage : Nat
  indefinite : Bool
  deriving DecidableEq, Repr

/-- Share of the ordinary hours, in per cent, that a pact can reach; an agreement may set from 30 to 60. [RDLEG:2015:2 art. 12] «El número de horas
    complementarias pactadas no podrá exceder del treinta por ciento de las horas ordinarias de trabajo objeto del contrato. Los convenios colectivos
    podrán establecer otro porcentaje máximo, que, en ningún caso, podrá ser inferior al citado treinta por ciento ni exceder del sesenta por ciento
    de las horas ordinarias contratadas.» -/
def pactPercent (agreement : Option Nat) : Nat := max 30 (min 60 (agreement.getD 30))

/-- Share that can be offered besides, to be accepted freely. [RDLEG:2015:2 art. 12] «cuyo número no podrá superar el quince por ciento, ampliables
    al treinta por ciento por convenio colectivo, de las horas ordinarias objeto del contrato» -/
def voluntaryPercent (agreement : Option Nat) : Nat := max 15 (min 30 (agreement.getD 15))

/-- Room below full time. [RDLEG:2015:2 art. 12] «la suma de las horas ordinarias y complementarias, incluidas las previamente pactadas y las
    voluntarias, no podrá exceder del límite legal del trabajo a tiempo parcial definido en el apartado 1» Reading adopted: that limit is less than
    full time, so a minute stays free. -/
def Contract.room (c : Contract) : Nat := c.full - 1 - c.ordinary

/-- Most hours that a pact lets the employer require. [RDLEG:2015:2 art. 12] «El empresario solo podrá exigir la realización de horas complementarias
    cuando así lo hubiera pactado expresamente con el trabajador.» «constituirá, en todo caso, un pacto específico respecto al contrato. El pacto se
    formalizará necesariamente por escrito.» «Solo se podrá formalizar un pacto de horas complementarias en el caso de contratos a tiempo parcial con
    una jornada de trabajo no inferior a diez horas semanales en cómputo anual.» `pact`: the hours in the written pact, if there is one. -/
def Contract.pactMax (c : Contract) (pact : Option Nat) (agreement : Option Nat) : Nat :=
  match pact with
  | none => 0
  | some h => if c.weeklyAverage < 600 then 0 else min h (min (c.ordinary * pactPercent agreement / 100) c.room)

/-- Most hours that can be offered besides the pact. [RDLEG:2015:2 art. 12] «Sin perjuicio del pacto de horas complementarias, en los contratos a
    tiempo parcial de duración indefinida con una jornada de trabajo no inferior a diez horas semanales en cómputo anual, el empresario podrá, en
    cualquier momento, ofrecer al trabajador la realización de horas complementarias de aceptación voluntaria» «Estas horas complementarias no se
    computarán a efectos de los porcentajes de horas complementarias pactadas» -/
def Contract.voluntaryMax (c : Contract) (donePacted : Nat) (agreement : Option Nat) : Nat :=
  if !c.indefinite || c.weeklyAverage < 600 then 0 else min (c.ordinary * voluntaryPercent agreement / 100) (c.room - donePacted)

/-- All together never reach full time. -/
theorem always_below_full_time (c : Contract) (p a b : Option Nat) (h : c.ordinary < c.full) :
    c.ordinary + c.pactMax p a + c.voluntaryMax (c.pactMax p a) b < c.full := by
  have x : c.pactMax p a ≤ c.room := by
    unfold Contract.pactMax
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have y : c.voluntaryMax (c.pactMax p a) b ≤ c.room - c.pactMax p a := by
    unfold Contract.voluntaryMax
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_right _ _
  unfold Contract.room at x y
  omega

/-- No pact, no duty. -/
theorem no_pact_no_duty (c : Contract) (a : Option Nat) : c.pactMax none a = 0 := rfl

/-- Twenty hours a week beside a full week of forty: six by a pact and three more by free will; with the widest agreement twelve and six. With
    thirty-five hours the percentage gives ten and a half, and full time leaves less than five. -/
theorem complementary_example :
    let c : Contract := ⟨1200, 2400, 1200, true⟩
    c.pactMax (some 720) none = 360 ∧ c.voluntaryMax 360 none = 180 ∧ c.pactMax (some 720) (some 60) = 720 ∧
    c.voluntaryMax 360 (some 30) = 360 ∧ (Contract.mk 2100 2400 2100 true).pactMax (some 630) none = 299 ∧
    (Contract.mk 540 2400 540 true).pactMax (some 100) none = 0 := by decide

/-- Whether complementary hours leave the rests and the limits of the day untouched; inside the percentages they can still be unlawful. `restBefore`:
    minutes between two days of work; `workOfDay`: work of the day with these hours; `agreedDayMax`: longest ordinary day of an agreement, if it
    sets one. [RDLEG:2015:2 art. 12] «La realización de horas complementarias habrá de respetar, en todo caso, los límites en materia de jornada y
    descansos establecidos en los artículos 34.3 y 4; 36.1 y 37.1.» The break in the day, night work and the weekly rest are checked in
    `WorkingTime` and `RestAndHolidays`. -/
def dayAndRestOk (restBefore workOfDay : Nat) (agreedDayMax : Option Nat) : Bool :=
  decide (720 ≤ restBefore) && decide (workOfDay ≤ agreedDayMax.getD 540)

/-- Notice before complementary hours of the pact, in days. [RDLEG:2015:2 art. 12] «un preaviso mínimo de tres días, salvo que el convenio establezca
    un plazo de preaviso inferior» -/
def noticeDays (agreement : Option Nat) : Nat := min 3 (agreement.getD 3)

/-- Whether the employee may refuse without harm. [RDLEG:2015:2 art. 12] «Si no se cumplen estos requisitos la persona trabajadora tendrá derecho a
    rechazar la tarea asignada sin que ello tenga consecuencias desfavorables.» «En caso de incumplimiento de tales reglas, la negativa del
    trabajador a la realización de las horas complementarias, pese a haber sido pactadas, no constituirá conducta laboral sancionable.» For voluntary
    hours always. -/
def mayRefuse (ofPact : Bool) (requested within : Nat) (told work : Date) (agreement : Option Nat) : Bool :=
  !ofPact || decide (within < requested) || decide (work < told.addDays (noticeDays agreement))

/-- Pay when the employer calls the hours off. [RDLEG:2015:2 art. 12] «En el caso de cancelación total o parcial por parte de la empresa de la
    realización de dichas horas, la persona trabajadora conservará el derecho a la retribución correspondiente a las horas no realizadas.» The words
    set no moment from which this holds. -/
def cancelledPay (hourly : NatCents) (minutesCancelled : Nat) : NatCents := hourly * minutesCancelled / 60

/-- Complementary hours are paid as ordinary ones. [RDLEG:2015:2 art. 12] «Las horas complementarias efectivamente realizadas se retribuirán como
    ordinarias» -/
def complementaryPay (hourly : NatCents) (minutes : Nat) : NatCents := hourly * minutes / 60

/-- Called off or worked, the hours cost the same. -/
theorem calling_off_saves_nothing (h : NatCents) (m : Nat) : cancelledPay h m = complementaryPay h m := rfl

/-- Reasons for which the employee can give up the pact. [RDLEG:2015:2 art. 12] «La atención de las responsabilidades familiares enunciadas en el
    artículo 37.6.» «Necesidades formativas, siempre que se acredite la incompatibilidad horaria.» «Incompatibilidad con otro contrato a tiempo
    parcial.» -/
inductive Reason where
  | familyDuties | trainingAtTheSameTime | anotherPartTimeJob | other
  deriving DecidableEq, Repr

/-- First day without the pact; `none`: it cannot be given up yet, or not for this reason. [RDLEG:2015:2 art. 12] «El pacto de horas complementarias
    podrá quedar sin efecto por renuncia del trabajador, mediante un preaviso de quince días, una vez cumplido un año desde su celebración» Reading
    adopted: the notice itself may be given only after the year. -/
def freeFromPact (pact notice : Date) (r : Reason) : Option Date :=
  if r = .other ∨ notice < pact.addYears 1 then none else some ((notice.addDays 15).addDays 1)

/-- Whether part-time staff may do overtime: only that of emergencies. [RDLEG:2015:2 art. 12] «Los trabajadores a tiempo parcial no podrán realizar
    horas extraordinarias, salvo en los supuestos a los que se refiere el artículo 35.3.» -/
def overtimeAllowed (emergency : Bool) : Bool := emergency

/-- Older pacts keep their rules. [RDLEG:2015:2 art. dt-6] «El régimen de horas complementarias pactado con anterioridad al 22 de diciembre de 2013
    continuará siendo de aplicación en los contratos vigentes a dicha fecha, salvo que las partes acuerden modificarlo» -/
def oldRules (pact : Date) (changedByAgreement : Bool) : Bool := decide (pact < ⟨2013, 12, 22⟩) && !changedByAgreement

/-! ## Relief contract -/

/-- Whether the person retiring in part has reached the ordinary age of retirement; the limits differ. -/
structure Relief where
  ordinaryAgeReached : Bool
  /-- Out of work, or on a fixed-term contract with the firm. -/
  personEligible : Bool
  indefinite : Bool
  /-- Hours of the relief worker and hours left free. -/
  hours : Nat
  hoursLeftFree : Nat
  full : Nat
  deriving DecidableEq, Repr

/-- Whether the contract is one that the article asks for. Before the ordinary age: [RDLEG:2015:2 art. 12] «la empresa deberá concertar
    simultáneamente un contrato de relevo indefinido y a tiempo completo» After it a relief contract is only possible: «se podrá celebrar un contrato
    de relevo, cuya jornada como mínimo será la dejada vacante por el jubilado parcial. Dicho contrato de relevo podrá ser por tiempo indefinido o de
    duración determinada.» «se celebrará con un trabajador en situación de desempleo o que tuviese concertado con la empresa un contrato de duración
    determinada» Not modelled: the seasonal permanent relief contract, for a regulation to settle, and the contribution bases that must correspond. -/
def Relief.fits (r : Relief) : Bool :=
  r.personEligible && if r.ordinaryAgeReached then decide (r.hoursLeftFree ≤ r.hours) else r.indefinite && decide (r.full ≤ r.hours)

/-- Least last day of a relief contract for a fixed term, after the ordinary age. [RDLEG:2015:2 art. 12] «En este último supuesto su duración será
    coincidente con el tiempo en que se mantenga la jubilación parcial y, en todo caso, con un mínimo de un año.» -/
def reliefTermUntil (first partialRetirementEnds : Date) : Date := partialRetirementEnds.max ((first.addYears 1).addDays (-1))

/-- Day until which the relief contract must stay in force, before the ordinary age. [RDLEG:2015:2 art. 12] «hasta, al menos, los dos años
    posteriores a la extinción de la jubilación parcial» If it ends earlier a new one must be made; else the employer «será responsable del reintegro
    de la pensión que haya percibido el pensionista a tiempo parcial». -/
def reliefUntil (partialRetirementEnds : Date) : Date := civilExpiry partialRetirementEnds (.years 2)

/-- Whoever relieves an early retiree always has a full job; after the ordinary age half a job can be enough. -/
theorem relief_before_and_after (r : Relief) (h : r.fits = true) (k : r.ordinaryAgeReached = false) : r.full ≤ r.hours ∧ r.indefinite = true := by
  simp [Relief.fits, k] at h; exact ⟨h.2.2, h.2.1⟩

/-- Told on Monday 11 January 2027 of work on Wednesday 13 January, the employee may refuse; for the 14th not. A pact of 1 March 2026 can be given up
    from March 2027 on. -/
theorem notice_example :
    mayRefuse true 120 360 ⟨2027, 1, 11⟩ ⟨2027, 1, 13⟩ none = true ∧ mayRefuse true 120 360 ⟨2027, 1, 11⟩ ⟨2027, 1, 14⟩ none = false ∧
    freeFromPact ⟨2026, 3, 1⟩ ⟨2027, 2, 28⟩ .familyDuties = none ∧
    freeFromPact ⟨2026, 3, 1⟩ ⟨2027, 3, 1⟩ .familyDuties = some ⟨2027, 3, 17⟩ := by decide

end SpanishLaw.Labour.PartTime
