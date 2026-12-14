import Mathlib

/-! Source: https://mathoverflow.net/questions/186038 -/

namespace OMA.S_mo_186038

open Set

def FiniteBlockCompatible (f : Set ℕ → Prop) : Prop :=
  ∀ (block : Finset ℕ) (x y : Set ℕ), x ⊆ y →
    (∀ n ∉ block, n ∈ x ↔ n ∈ y) → f x = f y

def JointlyCompatible (f : Set ℕ → Prop) : Prop :=
  ∀ x y : Set ℕ, x ⊆ y → f x = f y

/-- For a constant set-valued diagram on the countable product of two-point chains, compatibility in every finite coordinate block need not imply compatibility in the product. -/
theorem main : ∃ f : Set ℕ → Prop, FiniteBlockCompatible f ∧ ¬ JointlyCompatible f := by sorry

end OMA.S_mo_186038
