import SpanishLaw.Core.Time

/-!
# Computation of time limits

Three regimes that differ in the days they count and in what happens when the last day is a holiday: the civil one
(art. 5 of the Civil Code), that of administrative procedure (Ley 39/2015, art. 30) and that of court procedure
(Ley 1/2000, artt. 130-133; Ley Orgánica 6/1985, artt. 182-185).
-/

namespace SpanishLaw.Core

/-- First day from `d` on that satisfies `ok`, looking at most `fuel` days ahead. -/
def rollForward (ok : Date → Bool) : Nat → Date → Date
  | 0, d => d
  | fuel + 1, d => if ok d then d else rollForward ok fuel (d.addDays 1)

/-- The day on which `n` days that satisfy `ok` have been counted, the first of them after `d`. -/
def countDays (ok : Date → Bool) : Nat → Nat → Date → Date
  | 0, _, d => d
  | _ + 1, 0, d => d
  | fuel + 1, n + 1, d =>
      let next := d.addDays 1
      countDays ok fuel (if ok next then n else n + 1) next

/-- Length of a time limit. `days` counts every day of the calendar (*días naturales*). -/
inductive Span where
  | days (n : Nat)
  | months (n : Nat)
  | years (n : Nat)
  deriving DecidableEq, Repr

/-- Last day of a time limit counted on the calendar.
    [CC art. 5] «en los plazos señalados por días, a contar de uno determinado, quedará éste excluido del cómputo, el cual deberá
    empezar en el día siguiente; y si los plazos estuviesen fijados por meses o años, se computarán de fecha a fecha. Cuando en
    el mes del vencimiento no hubiera día equivalente al inicial del cómputo, se entenderá que el plazo expira el último del
    mes.» -/
def Span.lastDay (s : Span) (start : Date) : Date :=
  match s with
  | .days n => start.addDays n
  | .months n => start.addMonths n
  | .years n => start.addYears n

/-- Expiry of a civil term, limitation included: a holiday neither lengthens it nor moves its end.
    [CC art. 5] «En el cómputo civil de los plazos no se excluyen los días inhábiles.» The rule holds
    «Siempre que no se establezca otra cosa». -/
def civilExpiry (start : Date) (s : Span) : Date := s.lastDay start

/-- The calendar of a place: the days that are holidays there besides the national ones (region and municipality). What they are
    is published each year; it is an input here and never guessed. -/
structure Place where
  localHoliday : Date → Bool

/-- A place in which no regional or local holiday matters for the term at hand. -/
def Place.plain : Place := ⟨fun _ => false⟩

/-- Working days of administrative procedure.
    [L:2015:39 art. 30] «cuando los plazos se señalen por días, se entiende que éstos son hábiles, excluyéndose del cómputo los
    sábados, los domingos y los declarados festivos» -/
def Place.adminDay (p : Place) (d : Date) : Bool :=
  !d.isWeekend && !d.isNationalHoliday && !p.localHoliday d

/-- Days of the year end and of August, on which the courts do not sit.
    [L:2000:1 art. 130] «los días que median entre el 24 de diciembre y el 6 de enero del año siguiente, ambos inclusive»
    «También serán inhábiles los días del mes de agosto.»
    [LO:1985:6 art. 183] «Serán inhábiles los días del mes de agosto, así como todos los días desde el 24 de diciembre hasta el 6 de
    enero del año siguiente, ambos inclusive, para todas las actuaciones judiciales, excepto las que se declaren urgentes por
    las leyes procesales.» -/
def Date.inAugust (d : Date) : Bool := d.month == 8
def Date.inYearEnd (d : Date) : Bool := (d.month == 12 && decide (24 ≤ d.day)) || (d.month == 1 && decide (d.day ≤ 6))

/-- Working days of court procedure, for days from 23 December 2022 on. For urgent acts August counts.
    [L:2000:1 art. 133] «Para los plazos que se hubiesen señalado en las actuaciones urgentes a que se refiere el apartado 2 del
    artículo 131 no se considerarán inhábiles los días del mes de agosto y sólo se excluirán del cómputo los sábados, domingos y
    festivos.» Reading adopted: by «sólo» the days of the year end count too for urgent acts.
    Not modelled: criminal investigation, for which every day is a working day. [LO:1985:6 art. 184] «todos los días del año y todas
    las horas serán hábiles para la instrucción de las causas criminales» -/
def Place.courtDay (p : Place) (urgent : Bool) (d : Date) : Bool :=
  p.adminDay d && (urgent || (!d.inAugust && !d.inYearEnd))

/-- Days in which a search for the next working day must end: August and the weekends around it, with room for local days. -/
def searchDays : Nat := 60

/-- Expiry in administrative procedure of a term in working days: `n` days are counted after the day of notification.
    [L:2015:39 art. 30] «Los plazos expresados en días se contarán a partir del día siguiente a aquel en que tenga lugar la
    notificación o publicación del acto de que se trate» -/
def adminDaysExpiry (p : Place) (notified : Date) (n : Nat) : Date := countDays p.adminDay (3 * n + searchDays) n notified

/-- Expiry in administrative procedure of a term in months, years or calendar days (*días naturales*, which a law must say).
    [L:2015:39 art. 30] «El plazo concluirá el mismo día en que se produjo la notificación, publicación o silencio administrativo en el
    mes o el año de vencimiento.» «Cuando el último día del plazo sea inhábil, se entenderá prorrogado al primer día hábil
    siguiente.» -/
def adminExpiry (p : Place) (notified : Date) (s : Span) : Date := rollForward p.adminDay searchDays (s.lastDay notified)

/-- Expiry in court procedure of a term in days. [L:2000:1 art. 133] «En el cómputo de los plazos señalados por días se excluirán los
    inhábiles.» The brief can still be filed the next morning: `graceDay`. -/
def courtDaysExpiry (p : Place) (urgent : Bool) (notified : Date) (n : Nat) : Date :=
  countDays (p.courtDay urgent) (3 * n + searchDays) n notified

/-- Expiry in court procedure of a term in months or years. [L:2000:1 art. 133] «Los plazos señalados por meses o por años se
    computarán de fecha a fecha.» «Los plazos que concluyan en sábado, domingo u otro día inhábil se entenderán prorrogados hasta el
    siguiente hábil.» -/
def courtExpiry (p : Place) (urgent : Bool) (notified : Date) (s : Span) : Date :=
  rollForward (p.courtDay urgent) searchDays (s.lastDay notified)

/-- Day until whose fifteenth hour a brief subject to a time limit can be filed.
    [L:2000:1 art. 135] «si estuviere sujeta a plazo, procesal o sustantivo, podrá efectuarse hasta las quince horas del día hábil
    siguiente al del vencimiento del plazo» -/
def graceDay (p : Place) (urgent : Bool) (expiry : Date) : Date :=
  rollForward (p.courtDay urgent) searchDays (expiry.addDays 1)

/-- A day that already qualifies is not moved. -/
theorem rollForward_of_ok (ok : Date → Bool) (fuel : Nat) (d : Date) (h : ok d = true) :
    rollForward ok fuel d = d := by
  cases fuel with
  | zero => rfl
  | succ n => simp [rollForward, h]

/-- The administrative and the civil term end on different days only if the last day is no working day. -/
theorem adminExpiry_eq_civil (p : Place) (start : Date) (s : Span) (h : p.adminDay (s.lastDay start) = true) :
    adminExpiry p start s = civilExpiry start s := rollForward_of_ok _ _ _ h

/-- No court day is a holiday of the administration. -/
theorem courtDay_adminDay (p : Place) (u : Bool) (d : Date) (h : p.courtDay u d = true) : p.adminDay d = true := by
  simp only [Place.courtDay, Bool.and_eq_true] at h
  exact h.1

/-- A month from 31 January 2026 ends on Saturday 28 February: for a civil term that day, in an administrative procedure or
    before a court the Monday after. -/
theorem january_31_example :
    civilExpiry ⟨2026, 1, 31⟩ (.months 1) = ⟨2026, 2, 28⟩ ∧
    adminExpiry .plain ⟨2026, 1, 31⟩ (.months 1) = ⟨2026, 3, 2⟩ ∧
    courtExpiry .plain false ⟨2026, 1, 31⟩ (.months 1) = ⟨2026, 3, 2⟩ := by
  decide

/-- Twenty days notified on 24 July 2026: the administration counts August, except the fifteenth, a Saturday; the courts do not. -/
theorem august_example :
    adminDaysExpiry .plain ⟨2026, 7, 24⟩ 20 = ⟨2026, 8, 21⟩ ∧
    courtDaysExpiry .plain false ⟨2026, 7, 24⟩ 20 = ⟨2026, 9, 21⟩ ∧
    courtDaysExpiry .plain true ⟨2026, 7, 24⟩ 20 = ⟨2026, 8, 21⟩ := by
  decide

end SpanishLaw.Core
