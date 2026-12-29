import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Days of pay for each year of service

The formula that the Workers' Statute repeats for every kind of ending of a contract: so many days of pay for each year of service, a part
of a year in proportion to its months, up to so many monthly payments.

COVERS RDLEG:2015:2 da-19
LEFT OUT RDLEG:2015:2 da-19: the longest time that each reduction may last, which decides whether it is still disregarded, is an input
LEFT OUT RDLEG:2015:2 53, 56: everything but the pro rata of these sums; the rest is in `Dismissal`

The acts do not say what the pay of one day is. Readings adopted: a day is the 365th part and a monthly payment the 12th part of the pay of a
year, with the extraordinary payments. Parts of a cent are left out.

Nor do they settle what a month begun counts. The words fix the unit, the month and not the day: [RDLEG:2015:2 art. 53] «prorrateándose por
meses los periodos de tiempo inferiores a un año», [RDLEG:2015:2 art. 56] «prorrateándose por meses los periodos de tiempo inferiores a un año».
They do not say whether the last month, if it is not full, counts whole or not at all. So the months are an input of the formula, and
`monthsOfService` gives them on either reading; the two never differ by more than one (`readings_one_month_apart`).
-/

namespace SpanishLaw.Labour.Severance

open SpanishLaw.Core

/-- `daysPerYear` days of pay for each year of service, for `months` months, not limited. The articles that use it are quoted where it is
    used (art. 53 in `Dismissal`, art. 40 and 41 in `Changes`, art. 49 in `FixedTerm`). -/
def uncapped (annualPay : NatCents) (daysPerYear months : Nat) : NatCents := annualPay * (daysPerYear * months) / 4380

/-- `n` monthly payments. -/
def monthlyPayments (annualPay : NatCents) (n : Nat) : NatCents := annualPay * n / 12

/-- The sum owed, with its ceiling in monthly payments. -/
def capped (annualPay : NatCents) (daysPerYear months ceiling : Nat) : NatCents :=
  min (uncapped annualPay daysPerYear months) (monthlyPayments annualPay ceiling)

/-- Months of service from the first day to the last, both of them worked; `begunCounts`: a month begun counts whole. -/
def monthsOfService (begunCounts : Bool) (first last : Date) : Nat :=
  let next := last.addDays 1
  let whole := (12 * (next.year - first.year) + next.month - first.month - (if next.day < first.day then 1 else 0)).toNat
  if begunCounts && decide (first.addMonths whole < next) then whole + 1 else whole

/-- A month begun is worth one month or none: the two readings of the pro rata are never further apart. -/
theorem readings_one_month_apart (f l : Date) :
    monthsOfService false f l ≤ monthsOfService true f l ∧ monthsOfService true f l ≤ monthsOfService false f l + 1 := by
  have step : ∀ (b : Bool) (w : Nat), w ≤ (if b then w + 1 else w) ∧ (if b then w + 1 else w) ≤ w + 1 := by
    intro b w; cases b <;> simp
  exact step _ _

/-- Pay on which the sums are computed. [RDLEG:2015:2 art. da-19] «el salario a tener en cuenta a efectos del cálculo de las indemnizaciones
    previstas en esta ley será el que hubiera correspondido a la persona trabajadora sin considerar la reducción de jornada efectuada, siempre y
    cuando no hubiera transcurrido el plazo máximo legalmente establecido para dicha reducción» `careReduction`: the hours are reduced under art.
    37.4 last paragraph, 37.5, 37.6 or 37.8, or a leave of art. 48.4, 48.5 or 48 bis is taken in part time. -/
def referencePay (careReduction withinLongestTime : Bool) (unreduced actual : NatCents) : NatCents :=
  if careReduction && withinLongestTime then unreduced else actual

theorem uncapped_mono {p q d e m n : Nat} (h : p ≤ q) (i : d ≤ e) (j : m ≤ n) : uncapped p d m ≤ uncapped q e n :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.mul_le_mul i j))

theorem monthlyPayments_mono {p q m n : Nat} (h : p ≤ q) (i : m ≤ n) : monthlyPayments p m ≤ monthlyPayments q n :=
  Nat.div_le_div_right (Nat.mul_le_mul h i)

/-- More pay, more days for a year, longer service or a higher ceiling never lower the sum. -/
theorem capped_mono {p q d e m n c k : Nat} (h : p ≤ q) (i : d ≤ e) (j : m ≤ n) (l : c ≤ k) :
    capped p d m c ≤ capped q e n k := by
  have a := uncapped_mono h i j
  have b := monthlyPayments_mono h l
  exact Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) a, Nat.le_trans (Nat.min_le_right _ _) b⟩

/-- Once the days earned are worth the ceiling, longer service adds nothing. -/
theorem capped_eq_ceiling (p d m c : Nat) (h : 365 * c ≤ d * m) : capped p d m c = monthlyPayments p c := by
  have : monthlyPayments p c ≤ uncapped p d m := by
    unfold monthlyPayments uncapped
    have e : p * c / 12 = p * (365 * c) / 4380 := by
      rw [show p * (365 * c) = (p * c) * 365 by rw [Nat.mul_comm 365, Nat.mul_assoc], show (4380 : Nat) = 12 * 365 by decide,
        Nat.mul_div_mul_right _ _ (by decide)]
    rw [e]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  exact Nat.min_eq_right this

/-- A care reduction never lowers the sum: the pay of full time is taken. -/
theorem care_reduction_is_neutral (u a d m c : Nat) (h : a ≤ u) :
    capped a d m c ≤ capped (referencePay true true u a) d m c := capped_mono h (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- From 1 March 2023 to 30 September 2026: 43 months on either reading; ten days more, 43 or 44. -/
theorem months_example :
    monthsOfService false ⟨2023, 3, 1⟩ ⟨2026, 9, 30⟩ = 43 ∧ monthsOfService true ⟨2023, 3, 1⟩ ⟨2026, 9, 30⟩ = 43 ∧
    monthsOfService false ⟨2023, 3, 1⟩ ⟨2026, 10, 10⟩ = 43 ∧ monthsOfService true ⟨2023, 3, 1⟩ ⟨2026, 10, 10⟩ = 44 ∧
    monthsOfService true ⟨2025, 1, 31⟩ ⟨2025, 1, 31⟩ = 1 := by decide

/-- Pay of 24 000 € a year and four years of service: twenty days for each year are 5 260,27 €. -/
theorem severance_example : capped (euros 24000) 20 48 12 = 526027 ∧ capped (euros 24000) 20 240 12 = euros 24000 := by decide

end SpanishLaw.Labour.Severance
