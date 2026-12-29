import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Weekly rest, public holidays, annual holidays

COVERS RDLEG:2015:2 37, 38
LEFT OUT RDLEG:2015:2 37: moving holidays to Mondays and regional holidays (art. 37.2)
LEFT OUT RDLEG:2015:2 37: paid absences and shorter hours for care (art. 37.3 to 37.9), in `ParentsAndLeave`, but for the pay during a public duty

Art. 37 was changed on 26 November 2026 (Real Decreto-ley 42/2026), but only in paragraphs 3 and 6, on absences and on shorter hours for care. The
weekly rest and the public holidays here are the same for older and newer contracts.
-/

namespace SpanishLaw.Labour.RestAndHolidays

open SpanishLaw.Core

/-! ## Weekly rest and public holidays -/

/-- Least weekly rest without a break, in half days. [RDLEG:2015:2 art. 37] «Los trabajadores tendrán derecho a un descanso mínimo semanal,
    acumulable por periodos de hasta catorce días, de día y medio ininterrumpido que, como regla general, comprenderá la tarde del sábado o, en su
    caso, la mañana del lunes y el día completo del domingo. La duración del descanso semanal de los menores de dieciocho años será, como mínimo, de
    dos días ininterrumpidos.» -/
def weeklyRestHalfDays (minor : Bool) : Nat := if minor then 4 else 3

/-- Whether the rest taken in fourteen days is enough, taken week by week or added up. Reading adopted: only the day and a half can be added up. -/
def fortnightRestOk (minor : Bool) (firstWeek secondWeek : Nat) : Bool :=
  if minor then decide (4 ≤ firstWeek) && decide (4 ≤ secondWeek) else decide (6 ≤ firstWeek + secondWeek)

/-- An adult may work eleven days in a row and rest three; a minor may not go without rest in the first week. -/
theorem eleven_days_in_a_row : fortnightRestOk false 0 6 = true ∧ fortnightRestOk true 0 8 = false := by decide

/-- Most public holidays a year. [RDLEG:2015:2 art. 37] «Las fiestas laborales, que tendrán carácter retribuido y no recuperable, no podrán exceder
    de catorce al año, de las cuales dos serán locales.» «añadir una fiesta más, con carácter de recuperable, al máximo de catorce» by a region whose
    feast could take the place of no other. -/
def publicHolidaysMax (regionAddsOne : Bool) : Nat := if regionAddsOne then 15 else 14

/-- Pay during a public duty, with what is paid for it taken off. [RDLEG:2015:2 art. 37] «En el supuesto de que el trabajador, por cumplimiento del
    deber o desempeño del cargo, perciba una indemnización, se descontará el importe de la misma del salario a que tuviera derecho en la empresa.» -/
def publicDutyPay (pay indemnity : NatCents) : NatCents := pay - indemnity

/-! ## Annual holidays -/

/-- Paid holidays for a year of work, in calendar days. [RDLEG:2015:2 art. 38] «El periodo de vacaciones anuales retribuidas, no sustituible por
    compensación económica, será el pactado en convenio colectivo o contrato individual. En ningún caso la duración será inferior a treinta días
    naturales.» For a part of a year the article says nothing. -/
def annualDays (agreed : Option Nat) : Nat := max 30 (agreed.getD 30)

/-- Whether money can take the place of holidays. While the contract runs no clause can do it: [RDLEG:2015:2 art. 38] «no sustituible por compensación
    económica». What becomes of holidays not taken when the contract ends the article does not say: `none`. -/
def moneyForHolidays (contractEnded : Bool) : Option Bool := if contractEnded then none else some false

/-- How the dates come to be fixed: neither party can do it alone. -/
inductive DatesFixed where
  | byAgreement
  /-- By the labour court, without appeal. -/
  | byCourt
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 38] «El periodo o periodos de su disfrute se fijará de común acuerdo entre el empresario y el trabajador, de conformidad con lo
    establecido en su caso en los convenios colectivos sobre planificación anual de las vacaciones. En caso de desacuerdo entre las partes, la
    jurisdicción social fijará la fecha que para el disfrute corresponda y su decisión será irrecurrible.» -/
def datesFixed (employerAgrees employeeAgrees : Bool) : DatesFixed := if employerAgrees && employeeAgrees then .byAgreement else .byCourt

/-- Dates that the employer alone has chosen do not bind. -/
theorem employer_alone_fixes_nothing : datesFixed true false = .byCourt := rfl

/-- Last day to know the dates. [RDLEG:2015:2 art. 38] «El trabajador conocerá las fechas que le correspondan dos meses antes, al menos, del comienzo
    del disfrute.» Reading adopted: counted back from date to date. -/
def datesKnownBy (start : Date) : Date :=
  let back := 12 * start.year + (start.month : Int) - 1 - 2
  let month := (back % 12).toNat + 1
  ⟨back / 12, month, min start.day (daysInMonth (back / 12) month)⟩

/-- Why the holidays could not be taken when planned. -/
inductive Obstacle where
  /-- Incapacity from pregnancy, birth or nursing, or the suspension of art. 48.4, 48.5 or 48.7. -/
  | pregnancyBirthOrNursing
  | otherIncapacity
  deriving DecidableEq, Repr

/-- Last day to take them later; `none`: the article sets no last day. `year`: the calendar year in which they were earned. [RDLEG:2015:2 art. 38]
    «se tendrá derecho a disfrutar las vacaciones en fecha distinta a la de la incapacidad temporal o a la del disfrute del permiso que por
    aplicación de dicho precepto le correspondiera, al finalizar el periodo de suspensión, aunque haya terminado el año natural a que correspondan»
    «el trabajador podrá hacerlo una vez finalice su incapacidad y siempre que no hayan transcurrido más de dieciocho meses a partir del final del
    año en que se hayan originado» -/
def Obstacle.takeBy (o : Obstacle) (year : Int) : Option Date :=
  match o with
  | .pregnancyBirthOrNursing => none
  | .otherIncapacity => some ⟨year + 2, 6, 30⟩

/-- That day is eighteen months after the end of the year. -/
theorem eighteen_months (y : Int) : (Obstacle.otherIncapacity.takeBy y) = some ((Date.mk y 12 31).addMonths 18) := by
  simp only [Obstacle.takeBy, Date.addMonths, daysInMonth]; congr 1

/-- Holidays from 31 August 2027 must be known by 30 June. -/
theorem holidays_example :
    datesKnownBy ⟨2027, 8, 31⟩ = ⟨2027, 6, 30⟩ ∧ datesKnownBy ⟨2027, 1, 10⟩ = ⟨2026, 11, 10⟩ ∧ annualDays (some 22) = 30 := by decide

end SpanishLaw.Labour.RestAndHolidays
