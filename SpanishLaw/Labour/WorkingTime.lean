import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Working time: ordinary hours, breaks, overtime, night work

The general rules of the Workers' Statute. Times of day and lengths are in minutes.

COVERS RDLEG:2015:2 34-36
LEFT OUT RDLEG:2015:2 34: the yearly calendar (art. 34.6); talks and presumption after a request to adapt the hours (art. 34.8), in ParentsAndLeave
LEFT OUT RDLEG:2015:2 36: work in weekly teams on Sundays (art. 36.3), health checks and transfer to day work (art. 36.4), pace of work (art. 36.5)

The week is still one of forty hours on average. The rules for transport, farm work, shifts, mines and cold rooms are in `SpecialHours`, those for
part-time work in `PartTime`, weekly rest and holidays in `RestAndHolidays`. Special relations (household, athletes, senior managers…) have their own.

Art. 34.8 has its present wording from 26 November 2026 (Real Decreto-ley 42/2026). No text says what holds for requests already made on that day.
-/

namespace SpanishLaw.Labour.WorkingTime

open SpanishLaw.Core

/-- Hours in minutes. -/
def hours (n : Nat) : Nat := 60 * n

/-! ## Ordinary hours -/

/-- Whether ordinary work keeps within the week of the law. `weeks`: the weeks of the year over which the average is taken, without the holidays.
    [RDLEG:2015:2 art. 34] «La duración de la jornada de trabajo será la pactada en los convenios colectivos o contratos de trabajo. La duración
    máxima de la jornada ordinaria de trabajo será de cuarenta horas semanales de trabajo efectivo de promedio en cómputo anual.» The article does
    not give the number of hours of a year; it is not invented here. -/
def withinYear (ordinaryMinutes weeks : Nat) : Bool := decide (ordinaryMinutes ≤ hours 40 * weeks)

/-- A week of fifty hours is no breach by itself. -/
theorem long_weeks_allowed (n : Nat) (h : 4 ≤ n) : withinYear (hours 50 * 3 + hours 40 * (n - 4) + hours 10) n = true := by
  unfold withinYear hours; exact decide_eq_true (by omega)

/-- Hours that the employer can distribute unevenly over the year: as agreed with the representatives, else a tenth.
    [RDLEG:2015:2 art. 34] «Mediante convenio colectivo o, en su defecto, por acuerdo entre la empresa y los representantes de los trabajadores, se
    podrá establecer la distribución irregular de la jornada a lo largo del año. En defecto de pacto, la empresa podrá distribuir de manera irregular
    a lo largo del año el diez por ciento de la jornada de trabajo.» -/
def irregularMinutes (yearly : Nat) (collectivePact : Option Nat) : Nat := collectivePact.getD (applyBpsFloor yearly 1000)

/-- Last day to tell the day and hour of irregular work. [RDLEG:2015:2 art. 34] «el trabajador deberá conocer con un preaviso mínimo de cinco días el
    día y la hora de la prestación de trabajo resultante de aquella» -/
def irregularNoticeBy (workDay : Date) : Date := workDay.addDays (-5)

/-- Last day to even out the differences, if nothing is agreed collectively. [RDLEG:2015:2 art. 34] «En defecto de pacto, las diferencias derivadas
    de la distribución irregular de la jornada deberán quedar compensadas en el plazo de doce meses desde que se produzcan.» -/
def compensateBy (arose : Date) : Date := civilExpiry arose (.months 12)

/-- A stretch of work without a break, in minutes since midnight of a first day; the end may lie beyond the next midnight. -/
structure Stretch where
  start : Nat
  finish : Nat
  deriving DecidableEq, Repr

/-- Rest between two days of work. [RDLEG:2015:2 art. 34] «Entre el final de una jornada y el comienzo de la siguiente mediarán, como mínimo, doce
    horas.» No agreement can shorten it; special activities can (`SpecialHours`). -/
def dailyRestOk (finish nextStart : Nat) : Bool := decide (finish + hours 12 ≤ nextStart)

/-- Greatest ordinary work in a day. `other`: a daily distribution set by a collective agreement or, failing it, with the representatives.
    [RDLEG:2015:2 art. 34] «El número de horas ordinarias de trabajo efectivo no podrá ser superior a nueve diarias, salvo que por convenio colectivo
    o, en su defecto, acuerdo entre la empresa y los representantes de los trabajadores, se establezca otra distribución del tiempo de trabajo diario,
    respetando en todo caso el descanso entre jornadas. Los trabajadores menores de dieciocho años no podrán realizar más de ocho horas diarias de
    trabajo efectivo, incluyendo, en su caso, el tiempo dedicado a la formación y, si trabajasen para varios empleadores, las horas realizadas con
    cada uno de ellos.» For a minor the hours of training and of all employers count, and an agreement does not raise the limit. -/
def dailyMax (minor : Bool) (other : Option Nat) : Nat :=
  if minor then min (hours 8) (other.getD (hours 8)) else other.getD (hours 9)

/-- A minor never works more than eight hours, whatever is agreed. -/
theorem minor_eight_hours (o : Option Nat) : dailyMax true o ≤ hours 8 := by simp [dailyMax]; omega

/-- Break due inside a stretch of work of `length`; 0: none. [RDLEG:2015:2 art. 34] «Siempre que la duración de la jornada diaria continuada exceda
    de seis horas, deberá establecerse un periodo de descanso durante la misma de duración no inferior a quince minutos. Este periodo de descanso se
    considerará tiempo de trabajo efectivo cuando así esté establecido o se establezca por convenio colectivo o contrato de trabajo. En el caso de
    los trabajadores menores de dieciocho años, el periodo de descanso tendrá una duración mínima de treinta minutos, y deberá establecerse siempre
    que la duración de la jornada diaria continuada exceda de cuatro horas y media.» -/
def breakDue (minor : Bool) (length : Nat) : Nat :=
  if minor then (if 270 < length then 30 else 0) else if hours 6 < length then 15 else 0

/-- Effective work in a stretch, with the break taken off unless agreement or contract count it. -/
def effective (length pause : Nat) (pauseCounts : Bool) : Nat := if pauseCounts then length else length - pause

/-- Exactly six hours give no break; a minor has at least the break of an adult. -/
theorem breaks (n : Nat) : breakDue false (hours 6) = 0 ∧ breakDue false (hours 6 + 1) = 15 ∧ breakDue false n ≤ breakDue true n := by
  refine ⟨by decide, by decide, ?_⟩
  unfold breakDue hours; repeat' split
  all_goals first | omega | contradiction

/-! ## Adapting the hours to care -/

/-- Whom the employee cares for. [RDLEG:2015:2 art. 34] -/
inductive CaredFor where
  /-- [RDLEG:2015:2 art. 34] «hasta que los hijos o hijas cumplan doce años» -/
  | childUnder12
  /-- [RDLEG:2015:2 art. 34] «los hijos e hijas mayores de doce años, el cónyuge o pareja de hecho, familiares por consanguinidad hasta el segundo
      grado» -/
  | olderChildPartnerOrBloodRelative (degree : Nat)
  /-- [RDLEG:2015:2 art. 34] «otras personas dependientes cuando, en este último caso, convivan en el mismo domicilio» -/
  | otherDependant (sameHome : Bool)
  deriving DecidableEq, Repr

/-- Whether an adaptation can be asked for. [RDLEG:2015:2 art. 34] «Las personas trabajadoras tienen derecho a solicitar las adaptaciones de la
    duración y distribución de la jornada de trabajo, en la ordenación del tiempo de trabajo y en la forma de prestación, incluida la prestación de
    su trabajo a distancia, para hacer efectivo su derecho a la conciliación de la vida familiar y laboral.» «que por razones de edad, accidente o
    enfermedad no puedan valerse por sí mismos o que requieran cuidados paliativos, debiendo justificar las circunstancias en las que fundamenta su
    petición» A spouse or partner is entered with degree 0, an older child with 1. -/
def mayAskAdaptation (c : CaredFor) (needsCare : Bool) : Bool :=
  match c with
  | .childUnder12 => true
  | .olderChildPartnerOrBloodRelative d => decide (d ≤ 2) && needsCare
  | .otherDependant sameHome => sameHome && needsCare

/-! ## Register of hours -/

/-- What the register holds for each employee and day, and until when it is kept. [RDLEG:2015:2 art. 34] «La empresa garantizará el registro diario de
    jornada, que deberá incluir el horario concreto de inicio y finalización de la jornada de trabajo de cada persona trabajadora, sin perjuicio de la
    flexibilidad horaria que se establece en este artículo.» «La empresa conservará los registros a que se refiere este precepto durante cuatro años y
    permanecerán a disposición de las personas trabajadoras, de sus representantes legales y de la Inspección de Trabajo y Seguridad Social.» -/
def keepRegisterUntil (day : Date) : Date := civilExpiry day (.years 4)

/-! ## Overtime -/

/-- Minutes above the ordinary maximum of a day, week or year. [RDLEG:2015:2 art. 35] «Tendrán la consideración de horas extraordinarias aquellas
    horas de trabajo que se realicen sobre la duración máxima de la jornada ordinaria de trabajo, fijada de acuerdo con el artículo anterior.» -/
def overtime (worked ordinaryMax : Nat) : Nat := worked - ordinaryMax

inductive Compensation where
  | money | rest
  deriving DecidableEq, Repr

/-- How overtime is made good. [RDLEG:2015:2 art. 35] «Mediante convenio colectivo o, en su defecto, contrato individual, se optará entre abonar las
    horas extraordinarias en la cuantía que se fije, que en ningún caso podrá ser inferior al valor de la hora ordinaria, o compensarlas por tiempos
    equivalentes de descanso retribuido. En ausencia de pacto al respecto, se entenderá que las horas extraordinarias realizadas deberán ser
    compensadas mediante descanso dentro de los cuatro meses siguientes a su realización.» -/
def compensation (agreement contract : Option Compensation) : Compensation := agreement.getD (contract.getD .rest)

/-- Pay for one hour of overtime: what is agreed, never below the ordinary hour. The Statute gives no surcharge. -/
def overtimeHour (ordinaryHour : NatCents) (agreed : Option NatCents) : NatCents := max ordinaryHour (agreed.getD ordinaryHour)

theorem overtime_never_cheaper (o : NatCents) (a : Option NatCents) : o ≤ overtimeHour o a := Nat.le_max_left _ _

/-- With no agreement at all an hour of overtime is worth just an ordinary hour. -/
theorem no_statutory_surcharge (o : NatCents) : overtimeHour o none = o := Nat.max_self _

def restBy (worked : Date) : Date := civilExpiry worked (.months 4)

/-- Overtime of a year, in minutes. -/
structure Overtime where
  /-- To prevent or repair accidents and other extraordinary and urgent damage. -/
  emergency : Nat
  /-- Made good by rest within four months. -/
  rested : Nat
  other : Nat
  deriving DecidableEq, Repr

/-- Most overtime in a year. `own` and `general`: the yearly hours of the employee and of the full contract in the firm.
    [RDLEG:2015:2 art. 35] «El número de horas extraordinarias no podrá ser superior a ochenta al año, salvo lo previsto en el apartado 3. Para los
    trabajadores que por la modalidad o duración de su contrato realizasen una jornada en cómputo anual inferior a la jornada general en la empresa,
    el número máximo anual de horas extraordinarias se reducirá en la misma proporción que exista entre tales jornadas.» -/
def overtimeMax (own general : Nat) : Nat := if own < general then hours 80 * own / general else hours 80

/-- What counts towards the maximum. [RDLEG:2015:2 art. 35] «no se computarán las horas extraordinarias que hayan sido compensadas mediante descanso
    dentro de los cuatro meses siguientes a su realización» «No se tendrá en cuenta, a efectos de la duración máxima de la jornada ordinaria laboral,
    ni para el cómputo del número máximo de las horas extraordinarias autorizadas, el exceso de las trabajadas para prevenir o reparar siniestros y
    otros daños extraordinarios y urgentes, sin perjuicio de su compensación como horas extraordinarias.» -/
def Overtime.counted (o : Overtime) : Nat := o.other

def Overtime.within (o : Overtime) (own general : Nat) : Bool := decide (o.counted ≤ overtimeMax own general)

theorem overtimeMax_le (a b : Nat) : overtimeMax a b ≤ hours 80 := by
  unfold overtimeMax; split
  · rename_i h
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_left _ (by omega))
  · exact Nat.le_refl _

/-- FINDING: the maximum of eighty hours does not limit overtime as such. Hours made good by rest within four months are not counted, and that is the
    way that holds when nothing is agreed. So any number of overtime hours keeps the article, if only the rest follows in time; the daily and weekly
    rest alone stand in the way. -/
theorem rested_overtime_has_no_maximum (n a b : Nat) : (Overtime.mk 0 n 0).within a b = true := by simp [Overtime.within, Overtime.counted]

/-- Whether overtime can be required. [RDLEG:2015:2 art. 35] «La prestación de trabajo en horas extraordinarias será voluntaria, salvo que su
    realización se haya pactado en convenio colectivo o contrato individual de trabajo, dentro de los límites del apartado 2.» [RDLEG:2015:2 art. 36]
    «Dichos trabajadores no podrán realizar horas extraordinarias.» holds for night workers; for minors art. 6 (`Contracts`), for part time art. 12
    (`PartTime`). `emergency`: hours of art. 35.3, which the article takes out of the limits; it does not say that they must be done, so `none`
    without a pact. The exceptions for night workers in emergencies are in `SpecialHours`. -/
def overtimeDue (pacted withinLimit nightWorker emergency : Bool) : Option Bool :=
  if emergency then (if pacted then some true else none)
  else some (pacted && withinLimit && !nightWorker)

/-- Half a year in a firm of 1 760 hours: forty hours of overtime. -/
theorem overtime_example : overtimeMax (hours 880) (hours 1760) = hours 40 ∧ overtimeMax (hours 1760) (hours 1760) = hours 80 ∧
    overtimeMax 0 0 = hours 80 := by decide

/-! ## Night work and shifts -/

/-- Minutes of a stretch that lie in the night, from ten in the evening to six in the morning, for work that begins on the first day.
    [RDLEG:2015:2 art. 36] «se considera trabajo nocturno el realizado entre las diez de la noche y las seis de la mañana» -/
def nightMinutes (s : Stretch) : Nat :=
  let inside (a b : Nat) := min s.finish b - max s.start a
  inside 0 (hours 6) + inside (hours 22) (hours 30) + inside (hours 46) (hours 54)

/-- Whether somebody is a night worker. [RDLEG:2015:2 art. 36] «se considerará trabajador nocturno a aquel que realice normalmente en periodo
    nocturno una parte no inferior a tres horas de su jornada diaria de trabajo, así como a aquel que se prevea que puede realizar en tal periodo una
    parte no inferior a un tercio de su jornada de trabajo anual» -/
def nightWorker (normalNightMinutesADay nightMinutesAYear yearlyMinutes : Nat) : Bool :=
  decide (hours 3 ≤ normalNightMinutesADay) || decide (yearlyMinutes ≤ 3 * nightMinutesAYear)

/-- Whether the hours of a night worker, extra ones included, keep the average over fifteen days; `workDays`: days of work in them.
    [RDLEG:2015:2 art. 36] «La jornada de trabajo de los trabajadores nocturnos no podrá exceder de ocho horas diarias de promedio, en un periodo de
    referencia de quince días.» Reading adopted: the average is taken over the days worked, not over all fifteen. -/
def nightAverageOk (minutesIn15Days workDays : Nat) : Bool := decide (minutesIn15Days ≤ hours 8 * workDays)

/-- Whether extra pay is owed for the night hours. [RDLEG:2015:2 art. 36] «El trabajo nocturno tendrá una retribución específica que se determinará
    en la negociación colectiva, salvo que el salario se haya establecido atendiendo a que el trabajo sea nocturno por su propia naturaleza o se haya
    acordado la compensación de este trabajo por descansos.» The amount is left to the agreement: without a figure in it none can be computed, hence
    `none`. -/
def nightPay (payReckonsWithNight compensatedByRest : Bool) (agreementRate : Option NatCents) (nightHours : Nat) : Option NatCents :=
  if payReckonsWithNight || compensatedByRest then some 0 else agreementRate.map (· * nightHours)

/-- Weeks in a row on the night shift, in firms that work round the clock. [RDLEG:2015:2 art. 36] «ningún trabajador esté en el de noche más de dos
    semanas consecutivas, salvo adscripción voluntaria» -/
def nightShiftOk (weeksInARow : Nat) (volunteer : Bool) : Bool := decide (weeksInARow ≤ 2) || volunteer

/-- Work from 22 to 6 is all night work; from 14 to 23 one hour is. Three hours of night a day make a night worker, and one hour and a half do not, if
    they are less than a third of the year. -/
theorem night_example :
    nightMinutes ⟨hours 22, hours 30⟩ = hours 8 ∧ nightMinutes ⟨hours 14, hours 23⟩ = hours 1 ∧ nightMinutes ⟨hours 5, hours 13⟩ = hours 1 ∧
    nightWorker (hours 3) 0 (hours 1700) = true ∧ nightWorker 90 (hours 300) (hours 1700) = false := by decide

/-- A shift that ends at 22 lets the next begin at 10, not earlier. -/
theorem rest_example : dailyRestOk (hours 22) (hours 34) = true ∧ dailyRestOk (hours 22) (hours 34 - 1) = false := by decide

end SpanishLaw.Labour.WorkingTime
