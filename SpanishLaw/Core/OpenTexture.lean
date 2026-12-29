/-!
# Open-textured standards and degrees of fault

What a court must assess (good faith, *justa causa*, public policy, gravity of a breach) is an input
of the model, never something it computes. `Finding` keeps an unassessed standard apart from a denied
one, so that a missing fact is not silently read as `false`.
-/

namespace SpanishLaw.Core

/-- Outcome of assessing an open-textured standard. -/
inductive Finding where
  | established
  | denied
  | unassessed
  deriving DecidableEq, Repr

def Finding.isEstablished : Finding → Bool
  | .established => true
  | _ => false

/-- A decision that is `none` while the finding it rests on is still unassessed. -/
def Finding.decide {α : Type} (f : Finding) (ifEstablished ifDenied : α) : Option α :=
  match f with
  | .established => some ifEstablished
  | .denied => some ifDenied
  | .unassessed => none

theorem Finding.decide_isNone_iff {α : Type} (f : Finding) (a b : α) :
    (f.decide a b).isNone = true ↔ f = .unassessed := by
  cases f <;> simp [Finding.decide]

/-- Degrees of fault used across the codes: *culpa* or *negligencia*, *culpa grave*, *dolo*. -/
inductive Fault where
  | none
  | slight        -- culpa leve
  | gross         -- culpa grave
  | intent        -- dolo
  deriving DecidableEq, Repr

def Fault.rank : Fault → Nat
  | .none => 0
  | .slight => 1
  | .gross => 2
  | .intent => 3

instance : LE Fault := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Fault) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

theorem Fault.le_trans {a b c : Fault} (h : a ≤ b) (k : b ≤ c) : a ≤ c := Nat.le_trans h k
theorem Fault.le_total (a b : Fault) : a ≤ b ∨ b ≤ a := Nat.le_total a.rank b.rank

/-- *Dolo o culpa grave*: the threshold that recurs in exclusions and limits of liability. -/
def Fault.atLeastGross (f : Fault) : Bool := Decidable.decide (Fault.gross ≤ f)

end SpanishLaw.Core
