import SpanishLaw.Core.Terms

/-!
# Day arithmetic: adding days and reading the calendar agree

`Core.Date.addDays` goes through the epoch day and back. The lemmas here show that nothing is lost on
the way for dates after year 0, so that the order of two time limits can be proved for every starting
day and not only computed for examples.
-/

namespace SpanishLaw.Core

private theorem yearOfEra_bounds (doe e f g yoe k h : Int) (h0 : 0 ≤ doe) (h1 : doe ≤ 146096)
    (he : e = doe / 1460) (hf : f = doe / 36524) (hg : g = doe / 146096)
    (hy : yoe = (doe - e + f - g) / 365) (hk : k = yoe / 4) (hh : h = yoe / 100) :
    0 ≤ yoe ∧ yoe ≤ 399 ∧ 0 ≤ doe - (365 * yoe + k - h) ∧ doe - (365 * yoe + k - h) ≤ 366 := by
  have a : 0 ≤ yoe := by omega
  have b : yoe ≤ 399 := by omega
  have c : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
  have d : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  refine ⟨a, b, ?_, ?_⟩ <;>
  rcases c with c | c | c | c | c <;> rcases d with d | d | d | d <;> omega

/-- The calendar date of an epoch day has that epoch day. The bound is 1 March of year 0. -/
theorem toEpochDays_ofEpochDays (z : Int) (hz : -719468 ≤ z) :
    (Date.ofEpochDays z).toEpochDays = z := by
  obtain ⟨w, hw⟩ : ∃ w, w = z + 719468 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by omega
  obtain ⟨era, hera⟩ : ∃ era, era = w / 146097 := ⟨_, rfl⟩
  obtain ⟨doe, hdoe⟩ : ∃ doe, doe = w - era * 146097 := ⟨_, rfl⟩
  have h0 : 0 ≤ doe := by omega
  have h1 : doe ≤ 146096 := by omega
  obtain ⟨yoe, hyoe⟩ : ∃ y, y = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4⟩ := yearOfEra_bounds doe _ _ _ yoe _ _ h0 h1 rfl rfl rfl hyoe rfl rfl
  obtain ⟨doy, hdoy⟩ : ∃ x, x = doe - (365 * yoe + yoe / 4 - yoe / 100) := ⟨_, rfl⟩
  rw [← hdoy] at b3 b4
  obtain ⟨mp, hmp⟩ : ∃ x, x = (5 * doy + 2) / 153 := ⟨_, rfl⟩
  have m0 : 0 ≤ mp := by omega
  have m1 : mp ≤ 11 := by omega
  have hd : 0 ≤ doy - (153 * mp + 2) / 5 + 1 := by omega
  have hera0 : 0 ≤ era := by omega
  have hY : 0 ≤ yoe + era * 400 := by omega
  have hE : (yoe + era * 400) / 400 = era := by omega
  have hR : yoe + era * 400 - era * 400 = yoe := by omega
  unfold Date.ofEpochDays Date.toEpochDays
  simp only [← hw, ← hera, ← hdoe, ← hyoe, ← hdoy, ← hmp,
    Int.ofNat_eq_natCast, Int.toNat_of_nonneg hd]
  by_cases hm : mp < 10
  · have c1 : ¬ (mp + 3).toNat ≤ 2 := by omega
    have c2 : (mp + 3).toNat > 2 := by omega
    have c3 : ¬ mp + 3 ≤ 2 := by omega
    have c4 : 0 ≤ mp + 3 := by omega
    have c5 : mp + 3 + -3 = mp := by omega
    simp only [hm, ite_true, c1, c2, c3, ite_false, Int.toNat_of_nonneg c4, c5, Int.add_zero, hE,
      hR]
    omega
  · have c1 : (mp + -9).toNat ≤ 2 := by omega
    have c2 : ¬ (mp + -9).toNat > 2 := by omega
    have c3 : mp + -9 ≤ 2 := by omega
    have c4 : 0 ≤ mp + -9 := by omega
    have c5 : mp + -9 + 9 = mp := by omega
    have c6 : yoe + era * 400 + 1 - 1 = yoe + era * 400 := by omega
    simp only [hm, ite_true, c1, c2, c3, ite_false, Int.toNat_of_nonneg c4, c5, c6, hE, hR]
    omega

/-- Adding `n` days moves the epoch day by `n`. -/
theorem toEpochDays_addDays (d : Date) (n : Int) (h : -719468 ≤ d.toEpochDays + n) :
    (d.addDays n).toEpochDays = d.toEpochDays + n :=
  toEpochDays_ofEpochDays _ h

/-- Dates from the year 1600 on are far enough from the bound of the lemmas above for every time limit
    of the statutes. -/
def Modern (d : Date) : Prop := -135140 ≤ d.toEpochDays

instance (d : Date) : Decidable (Modern d) := inferInstanceAs (Decidable (_ ≤ _))

theorem modern_since_1600 : Modern ⟨1600, 1, 1⟩ := by decide

/-- For modern dates and limits shorter than 1500 years the order of dates is the order of the numbers
    of days. -/
theorem addDays_le_addDays (d : Date) (m n : Int) (hd : Modern d) (hm : -500000 ≤ m) (h : m ≤ n) :
    d.addDays m ≤ d.addDays n := by
  unfold Modern at hd
  show (d.addDays m).toEpochDays ≤ (d.addDays n).toEpochDays
  rw [toEpochDays_addDays d m (by omega), toEpochDays_addDays d n (by omega)]
  omega

theorem addDays_lt_addDays (d : Date) (m n : Int) (hd : Modern d) (hm : -500000 ≤ m) (h : m < n) :
    d.addDays m < d.addDays n := by
  unfold Modern at hd
  show (d.addDays m).toEpochDays < (d.addDays n).toEpochDays
  rw [toEpochDays_addDays d m (by omega), toEpochDays_addDays d n (by omega)]
  omega

/-- A time limit that rolls forward to a day that qualifies ends no earlier than its last day and at
    most `fuel` days later. -/
theorem rollForward_bounds (ok : Date → Bool) (fuel : Nat) (d : Date) (hd : Modern d) :
    d.toEpochDays ≤ (rollForward ok fuel d).toEpochDays ∧
    (rollForward ok fuel d).toEpochDays ≤ d.toEpochDays + fuel := by
  induction fuel generalizing d with
  | zero => simp [rollForward]
  | succ k ih =>
    unfold rollForward
    split
    · omega
    · unfold Modern at *
      have e := toEpochDays_addDays d 1 (by omega)
      have := ih (d.addDays 1) (by omega)
      omega

/-- Backward limits: the last day on or before `d` that satisfies `ok`. -/
def rollBackward (ok : Date → Bool) : Nat → Date → Date
  | 0, d => d
  | fuel + 1, d => if ok d then d else rollBackward ok fuel (d.addDays (-1))

theorem rollBackward_bounds (ok : Date → Bool) (fuel : Nat) (d : Date) (hf : (fuel : Int) ≤ 1000)
    (hd : -300000 ≤ d.toEpochDays - fuel) :
    (rollBackward ok fuel d).toEpochDays ≤ d.toEpochDays ∧
    d.toEpochDays - fuel ≤ (rollBackward ok fuel d).toEpochDays := by
  induction fuel generalizing d with
  | zero => simp [rollBackward]
  | succ k ih =>
    unfold rollBackward
    split
    · omega
    · have e := toEpochDays_addDays d (-1) (by omega)
      have := ih (d.addDays (-1)) (by omega) (by omega)
      omega

/-- The day reached by counting is never before the start and at most `fuel` days after it. -/
theorem countDays_bounds (ok : Date → Bool) (fuel n : Nat) (d : Date) (hd : Modern d) :
    d.toEpochDays ≤ (countDays ok fuel n d).toEpochDays ∧
    (countDays ok fuel n d).toEpochDays ≤ d.toEpochDays + fuel := by
  induction fuel generalizing d n with
  | zero => cases n <;> simp [countDays]
  | succ k ih =>
    cases n with
    | zero => simp [countDays]; omega
    | succ n =>
      unfold Modern at hd
      have e := toEpochDays_addDays d 1 (by omega)
      have := ih (if ok (d.addDays 1) then n else n + 1) (d.addDays 1) (by unfold Modern; omega)
      rw [countDays]
      simp only at *
      omega

/-- Counting working days never gives an earlier end than the calendar, if the search space is large enough to finish. -/
theorem administrative_term_not_before_notice (p : Place) (d : Date) (n : Nat) (h : Modern d) :
    d ≤ adminDaysExpiry p d n := (countDays_bounds _ _ _ _ h).1

/-- A term moved to the next working day ends no earlier than the civil one. -/
theorem civil_le_admin (p : Place) (d : Date) (s : Span) (h : Modern (s.lastDay d)) :
    civilExpiry d s ≤ adminExpiry p d s := (rollForward_bounds _ _ _ h).1

theorem civil_le_court (p : Place) (u : Bool) (d : Date) (s : Span) (h : Modern (s.lastDay d)) :
    civilExpiry d s ≤ courtExpiry p u d s := (rollForward_bounds _ _ _ h).1

end SpanishLaw.Core
