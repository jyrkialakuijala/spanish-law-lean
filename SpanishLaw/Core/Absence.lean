import SpanishLaw.Core.Catalogue

/-!
# Showing that acts are not in the catalogue

A citation names an act by number, kind, month and day: the leading digits `NNNNN KK MMDD` of a catalogue
entry. `apart` walks once through the ordered keys and the ordered acts of a year, and `absent_of_apart`
says that no act has one of the keys if it succeeds.
-/

namespace SpanishLaw.Core.Catalogue

/-- One pass over both ordered lists. An act below the least key is passed over; a key is passed over once
    the least act is above it. `fuel` is at least the sum of the lengths. `u` is the unit of the key: 10¹¹, since
    eleven digits of an entry, the region, the status and the day of publication, follow the key. -/
def apart (u : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | _, _ :: _, [] => true
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, k :: ks, e :: es =>
      cond (Nat.blt e (k * u)) (apart u fuel (k :: ks) es)
        (Nat.ble ((k + 1) * u) e && apart u fuel ks (e :: es))

theorem le_of_ordered {a : Nat} {l : List Nat} (h : ordered (a :: l) = true) : ∀ x ∈ l, a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons b rest ih =>
      simp only [ordered, Bool.and_eq_true, Nat.ble_eq] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact Nat.le_trans h.1 (ih h.2 x hx)

theorem ordered_tail {a : Nat} {l : List Nat} (h : ordered (a :: l) = true) : ordered l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [ordered, Bool.and_eq_true] at h; exact h.2

theorem absent_of_apart (u : Nat) (hu : 0 < u) (fuel : Nat) (keys acts : List Nat) (hk : ordered keys = true)
    (ha : ordered acts = true) (h : apart u fuel keys acts = true) :
    ∀ k ∈ keys, ∀ e ∈ acts, e / u ≠ k := by
  induction fuel generalizing keys acts with
  | zero =>
      cases keys with
      | nil => simp
      | cons k ks => cases acts with
        | nil => simp
        | cons e es => simp [apart] at h
  | succ fuel ih =>
      cases keys with
      | nil => simp
      | cons k ks => cases acts with
        | nil => simp
        | cons e es =>
            cases hb : Nat.blt e (k * u) with
            | true =>
                have hlt : e < k * u := by simpa [Nat.blt_eq] using hb
                simp only [apart, hb, Bool.cond_true] at h
                intro k' hk' e' he'
                rcases List.mem_cons.1 he' with rfl | he'
                · have : k ≤ k' := by
                    rcases List.mem_cons.1 hk' with rfl | hk'
                    · exact Nat.le_refl _
                    · exact le_of_ordered hk k' hk'
                  exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hu).2
                    (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right u this)))
                · exact ih _ _ hk (ordered_tail ha) h k' hk' e' he'
            | false =>
                simp only [apart, hb, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at h
                intro k' hk' e' he'
                rcases List.mem_cons.1 hk' with rfl | hk'
                · have : e ≤ e' := by
                    rcases List.mem_cons.1 he' with rfl | he'
                    · exact Nat.le_refl _
                    · exact le_of_ordered ha e' he'
                  exact Nat.ne_of_gt ((Nat.le_div_iff_mul_le hu).2 (Nat.le_trans h.1 this))
                · exact ih _ _ (ordered_tail hk) ha h.2 k' hk' e' he'

end SpanishLaw.Core.Catalogue
