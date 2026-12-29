import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days

/-!
# Month arithmetic: a longer time limit never ends earlier

`Core.Date.addMonths` keeps the day of the month or takes the last day of a shorter month. The lemmas
show for every calendar date after year 0 that this is monotone in the number of months and that a
month counts for at least 28 days. The modules on insolvency and consumers use them to compare time
limits in general and not only for examples.
-/

namespace SpanishLaw.Core

open SpanishLaw.Core

/-- A date that exists, after year 0. -/
structure Real (d : Date) : Prop where
  year : 1 ≤ d.year
  month_pos : 1 ≤ d.month
  month_le : d.month ≤ 12
  day_pos : 1 ≤ d.day
  day_le : d.day ≤ daysInMonth d.year d.month

theorem Real.of_isValid (d : Date) (h : d.isValid = true) (hy : 1 ≤ d.year) : Real d := by
  simp only [Date.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hy, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem daysInMonth_ge (y : Int) (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) : 28 ≤ daysInMonth y m := by
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
    m = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [daysInMonth] <;> (try split) <;> omega

/-- Epoch day of the first of a month; months are counted from January of year 0. -/
def firstOf (i : Int) : Int := (⟨i / 12, (i % 12).toNat + 1, 1⟩ : Date).toEpochDays

def lengthOf (i : Int) : Nat := daysInMonth (i / 12) ((i % 12).toNat + 1)

theorem lengthOf_ge (i : Int) : 28 ≤ lengthOf i := daysInMonth_ge _ _ (by omega) (by omega)

private theorem leap_iff (y : Int) :
    isLeapYear y = true ↔ (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 := by
  simp [isLeapYear]

/-- The first of the next month comes as many days later as the month has. -/
theorem firstOf_succ (i : Int) (h : 12 ≤ i) : firstOf (i + 1) = firstOf i + lengthOf i := by
  obtain ⟨y, hy⟩ : ∃ y, y = i / 12 := ⟨_, rfl⟩
  have hm : i % 12 = 0 ∨ i % 12 = 1 ∨ i % 12 = 2 ∨ i % 12 = 3 ∨ i % 12 = 4 ∨ i % 12 = 5 ∨ i % 12 = 6 ∨
    i % 12 = 7 ∨ i % 12 = 8 ∨ i % 12 = 9 ∨ i % 12 = 10 ∨ i % 12 = 11 := by omega
  have hy1 : 1 ≤ y := by omega
  have g0 : y ≥ 0 := by omega
  have g1 : y - 1 ≥ 0 := by omega
  unfold firstOf lengthOf
  rw [← hy]
  rcases hm with e | e | e | e | e | e | e | e | e | e | e | e
  case inr.inl =>
    have a : (i + 1) / 12 = y := by omega
    have b : (i + 1) % 12 = 2 := by omega
    simp only [a, b, e, Date.toEpochDays, daysInMonth]
    by_cases hl : isLeapYear y = true
    · have := (leap_iff y).1 hl
      simp [hl]; omega
    · have := mt (leap_iff y).2 hl
      simp [hl]; omega
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    have a : (i + 1) / 12 = y + 1 := by omega
    have b : (i + 1) % 12 = 0 := by omega
    have c : y + 1 - 1 = y := by omega
    simp [a, b, c, e, Date.toEpochDays, daysInMonth]; omega
  case inl =>
    have a : (i + 1) / 12 = y := by omega
    have b : (i + 1) % 12 = 1 := by omega
    simp [a, b, e, Date.toEpochDays, daysInMonth]; omega
  all_goals
    have a : (i + 1) / 12 = y := by omega
    have b : (i + 1) % 12 = i % 12 + 1 := by omega
    rw [e] at b
    simp [a, b, e, Date.toEpochDays, daysInMonth]; omega

/-- Each whole month in between counts for at least 28 days. -/
theorem firstOf_add (i : Int) (h : 12 ≤ i) (n : Nat) : firstOf i + 28 * n ≤ firstOf (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := firstOf_succ (i + n) (by omega)
    have l := lengthOf_ge (i + n)
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega, e]
    omega

/-- Months from January of year 0. -/
def monthIndex (d : Date) : Int := 12 * d.year + (d.month - 1 : Nat)

theorem toEpochDays_eq (d : Date) (h : Real d) :
    d.toEpochDays = firstOf (monthIndex d) + d.day - 1 := by
  obtain ⟨_, h2, h3, _, _⟩ := h
  have a : monthIndex d / 12 = d.year := by unfold monthIndex; omega
  have b : (monthIndex d % 12).toNat + 1 = d.month := by unfold monthIndex; omega
  unfold firstOf
  rw [a, b]
  simp only [Date.toEpochDays, Int.ofNat_eq_natCast]
  omega

theorem addMonths_epoch (d : Date) (h : Real d) (n : Nat) :
    (d.addMonths n).toEpochDays =
      firstOf (monthIndex d + n) + (min d.day (lengthOf (monthIndex d + n)) : Nat) - 1 := by
  obtain ⟨_, h2, h3, _, _⟩ := h
  have a : (monthIndex d + n) / 12 = d.year + Int.ofNat ((d.month - 1 + n) / 12) := by
    unfold monthIndex; simp only [Int.ofNat_eq_natCast]; omega
  have b : ((monthIndex d + n) % 12).toNat = (d.month - 1 + n) % 12 := by unfold monthIndex; omega
  unfold firstOf lengthOf
  rw [a, b]
  simp only [Date.addMonths, Date.toEpochDays, Int.ofNat_eq_natCast]
  omega

private theorem monthIndex_ge (d : Date) (h : Real d) : 12 ≤ monthIndex d := by
  have := h.year; unfold monthIndex; omega

/-- A limit of more months never ends earlier. -/
theorem addMonths_mono (d : Date) (h : Real d) {a b : Nat} (hab : a ≤ b) :
    d.addMonths a ≤ d.addMonths b := by
  show (d.addMonths a).toEpochDays ≤ (d.addMonths b).toEpochDays
  rcases Nat.lt_or_eq_of_le hab with lt | rfl
  · rw [addMonths_epoch d h a, addMonths_epoch d h b]
    have hi := monthIndex_ge d h
    have hp := h.day_pos
    have e := firstOf_succ (monthIndex d + a) (by omega)
    have f := firstOf_add (monthIndex d + a + 1) (by omega) (b - a - 1)
    rw [show monthIndex d + a + 1 + ((b - a - 1 : Nat) : Int) = monthIndex d + b by omega] at f
    have l := lengthOf_ge (monthIndex d + b)
    omega
  · exact Int.le_refl _

/-- `n` months are at least `28 n` days. -/
theorem addMonths_ge (d : Date) (h : Real d) (n : Nat) :
    d.toEpochDays + 28 * n ≤ (d.addMonths n).toEpochDays := by
  have hi := monthIndex_ge d h
  have hd : d.day ≤ lengthOf (monthIndex d) := by
    have := h.day_le
    have a : monthIndex d / 12 = d.year := by have := h.month_le; unfold monthIndex; omega
    have b : (monthIndex d % 12).toNat + 1 = d.month := by
      have := h.month_le; have := h.month_pos; unfold monthIndex; omega
    unfold lengthOf; rw [a, b]; exact this
  rw [toEpochDays_eq d h, addMonths_epoch d h n]
  cases n with
  | zero => simp only [Int.natCast_zero, Int.add_zero]; omega
  | succ n =>
    have e := firstOf_succ (monthIndex d) hi
    have l0 := lengthOf_ge (monthIndex d)
    have f := firstOf_add (monthIndex d + 1) (by omega) n
    rw [show monthIndex d + 1 + (n : Int) = monthIndex d + ((n + 1 : Nat) : Int) by omega] at f
    have l := lengthOf_ge (monthIndex d + ((n + 1 : Nat) : Int))
    rcases Nat.le_total d.day (lengthOf (monthIndex d + ((n + 1 : Nat) : Int))) with k | k
    · rw [Nat.min_eq_left k]; omega
    · rw [Nat.min_eq_right k]; omega

/-- The result is a date that exists. -/
theorem real_addMonths (d : Date) (h : Real d) (n : Nat) : Real (d.addMonths n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have g := daysInMonth_ge (d.year + Int.ofNat ((d.month - 1 + n) / 12)) ((d.month - 1 + n) % 12 + 1)
    (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, Nat.min_le_right _ _⟩
  · show 1 ≤ d.year + Int.ofNat ((d.month - 1 + n) / 12)
    simp only [Int.ofNat_eq_natCast]; omega
  · show 1 ≤ (d.month - 1 + n) % 12 + 1; omega
  · show (d.month - 1 + n) % 12 + 1 ≤ 12; omega
  · show 1 ≤ min d.day _
    exact Nat.le_min.2 ⟨h4, by omega⟩

private theorem day_le_length (d : Date) (h : Real d) : d.day ≤ lengthOf (monthIndex d) := by
  obtain ⟨_, h2, h3, _, h5⟩ := h
  have a : monthIndex d / 12 = d.year := by unfold monthIndex; omega
  have b : (monthIndex d % 12).toNat + 1 = d.month := by unfold monthIndex; omega
  unfold lengthOf; rw [a, b]; exact h5

/-- Dates are ordered by month, then by day. -/
theorem index_le_of_le (d e : Date) (hd : Real d) (he : Real e) (h : d ≤ e) :
    monthIndex d < monthIndex e ∨ (monthIndex d = monthIndex e ∧ d.day ≤ e.day) := by
  have h' : d.toEpochDays ≤ e.toEpochDays := h
  rw [toEpochDays_eq d hd, toEpochDays_eq e he] at h'
  have p := hd.day_pos; have q := day_le_length e he
  rcases Int.lt_trichotomy (monthIndex d) (monthIndex e) with lt | eq | gt
  · exact Or.inl lt
  · rw [eq] at h'; exact Or.inr ⟨eq, by omega⟩
  · exfalso
    have hi := monthIndex_ge e he
    have s := firstOf_succ (monthIndex e) hi
    obtain ⟨n, hn⟩ : ∃ n : Nat, monthIndex d = monthIndex e + 1 + n :=
      ⟨(monthIndex d - monthIndex e - 1).toNat, by omega⟩
    have f := firstOf_add (monthIndex e + 1) (by omega) n
    rw [← hn] at f
    omega

/-- A limit that starts later never ends earlier. -/
theorem addMonths_mono_start (d e : Date) (hd : Real d) (he : Real e) (h : d ≤ e) (n : Nat) :
    d.addMonths n ≤ e.addMonths n := by
  show (d.addMonths n).toEpochDays ≤ (e.addMonths n).toEpochDays
  rw [addMonths_epoch d hd n, addMonths_epoch e he n]
  have p := he.day_pos
  rcases index_le_of_le d e hd he h with lt | ⟨eq, day⟩
  · have hi := monthIndex_ge d hd
    have s := firstOf_succ (monthIndex d + n) (by omega)
    obtain ⟨k, hk⟩ : ∃ k : Nat, monthIndex e = monthIndex d + 1 + k :=
      ⟨(monthIndex e - monthIndex d - 1).toNat, by omega⟩
    have f := firstOf_add (monthIndex d + n + 1) (by omega) k
    rw [show monthIndex d + n + 1 + (k : Int) = monthIndex e + n by omega] at f
    have l := lengthOf_ge (monthIndex e + n)
    omega
  · rw [eq]
    omega

/-- Two limits one after the other end no later than one limit of the summed length. -/
theorem addMonths_add_le (d : Date) (h : Real d) (a b : Nat) :
    (d.addMonths a).addMonths b ≤ d.addMonths (a + b) := by
  show ((d.addMonths a).addMonths b).toEpochDays ≤ (d.addMonths (a + b)).toEpochDays
  have i : monthIndex (d.addMonths a) = monthIndex d + a := by
    have := h.month_pos; have := h.month_le
    simp only [monthIndex, Date.addMonths, Int.ofNat_eq_natCast]; omega
  have e : (d.addMonths a).day ≤ d.day := Nat.min_le_left _ _
  rw [addMonths_epoch _ (real_addMonths d h a) b, addMonths_epoch d h (a + b), i,
    show monthIndex d + (a : Int) + (b : Int) = monthIndex d + ((a + b : Nat) : Int) by omega]
  omega

/-- A limit of more months ends on a strictly later day. -/
theorem addMonths_strict (d : Date) (h : Real d) {a b : Nat} (hab : a < b) :
    d.addMonths a < d.addMonths b := by
  show (d.addMonths a).toEpochDays < (d.addMonths b).toEpochDays
  rw [addMonths_epoch d h a, addMonths_epoch d h b]
  have hi := monthIndex_ge d h
  have hp := h.day_pos
  have e := firstOf_succ (monthIndex d + a) (by omega)
  have f := firstOf_add (monthIndex d + a + 1) (by omega) (b - a - 1)
  rw [show monthIndex d + a + 1 + ((b - a - 1 : Nat) : Int) = monthIndex d + b by omega] at f
  have l := lengthOf_ge (monthIndex d + b)
  omega

private theorem era_parts (doe e f g yoe k c : Int) (h0 : 0 ≤ doe) (h1 : doe ≤ 146096)
    (he : e = doe / 1460) (hf : f = doe / 36524) (hg : g = doe / 146096)
    (hy : yoe = (doe - e + f - g) / 365) (hk : k = yoe / 4) (hc : c = yoe / 100) :
    0 ≤ yoe ∧ yoe ≤ 399 ∧ 0 ≤ doe - (365 * yoe + k - c) ∧ doe - (365 * yoe + k - c) ≤ 365 ∧
    (doe - (365 * yoe + k - c) = 365 →
      ((yoe + 1) % 4 = 0 ∧ (yoe + 1) % 100 ≠ 0) ∨ (yoe + 1) % 400 = 0) := by
  have a : 0 ≤ yoe := by omega
  have b : yoe ≤ 399 := by omega
  have hf' : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rcases hf' with x | x | x | x | x <;> rcases hc' with y | y | y | y <;> omega
  · rcases hf' with x | x | x | x | x <;> rcases hc' with y | y | y | y <;> omega
  · intro last
    by_cases q : (yoe + 1) % 4 = 0
    · rcases hf' with x | x | x | x | x <;> rcases hc' with y | y | y | y <;> omega
    · exfalso
      have r : yoe = 4 * k ∨ yoe = 4 * k + 1 ∨ yoe = 4 * k + 2 := by omega
      have m : e ≤ k := by rcases r with r | r | r <;> omega
      have n : c ≤ f := by omega
      have o : g ≤ 1 := by omega
      have s : 365 * yoe + 365 ≤ doe - e + f - g ∨ g = 1 := by omega
      rcases s with s | s <;> omega

/-- `ofEpochDays` gives a date that exists. -/
theorem real_ofEpochDays (z : Int) (hz : -719162 ≤ z) : Real (Date.ofEpochDays z) := by
  obtain ⟨w, hw⟩ : ∃ w, w = z + 719468 := ⟨_, rfl⟩
  have hw0 : 306 ≤ w := by omega
  have hw1 : 0 ≤ w := by omega
  obtain ⟨era, hera⟩ : ∃ era, era = w / 146097 := ⟨_, rfl⟩
  obtain ⟨doe, hdoe⟩ : ∃ doe, doe = w - era * 146097 := ⟨_, rfl⟩
  have h0 : 0 ≤ doe := by omega
  have h1 : doe ≤ 146096 := by omega
  obtain ⟨yoe, hyoe⟩ : ∃ y, y = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := era_parts doe _ _ _ yoe _ _ h0 h1 rfl rfl rfl hyoe rfl rfl
  obtain ⟨doy, hdoy⟩ : ∃ x, x = doe - (365 * yoe + yoe / 4 - yoe / 100) := ⟨_, rfl⟩
  rw [← hdoy] at b3 b4 b5
  obtain ⟨mp, hmp⟩ : ∃ x, x = (5 * doy + 2) / 153 := ⟨_, rfl⟩
  have hY : era = 0 → yoe = 0 → 306 ≤ doy := by omega
  have hera0 : 0 ≤ era := by omega
  have hm : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨ mp = 6 ∨ mp = 7 ∨ mp = 8 ∨ mp = 9 ∨
    mp = 10 ∨ mp = 11 := by omega
  have e : Date.ofEpochDays z = ⟨yoe + era * 400 + (if mp + (if mp < 10 then 3 else -9) ≤ 2 then 1 else 0),
      (mp + (if mp < 10 then 3 else -9)).toNat, (doy - (153 * mp + 2) / 5 + 1).toNat⟩ := by
    unfold Date.ofEpochDays
    simp only [← hw, ← hera, ← hdoe, ← hyoe, ← hdoy, ← hmp]
  rw [e]
  rcases hm with m | m | m | m | m | m | m | m | m | m | m | m
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    subst m
    refine ⟨by simp; omega, by simp, by simp, by simp; omega, ?_⟩
    by_cases hl : isLeapYear (yoe + era * 400 + 1) = true
    · simp [daysInMonth, hl]; omega
    · have := mt (leap_iff _).2 hl
      simp [daysInMonth, hl]; omega
  all_goals
    subst m
    exact ⟨by simp; omega, by simp, by simp, by simp; omega, by simp [daysInMonth]; omega⟩

/-- Adding days to a date of the modern era gives a date that exists. -/
theorem real_addDays (d : Date) (n : Int) (hd : Modern d) (hn : 0 ≤ n) : Real (d.addDays n) := by
  unfold Modern at hd
  exact real_ofEpochDays _ (by omega)

end SpanishLaw.Core
