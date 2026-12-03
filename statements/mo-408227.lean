import Mathlib

/-! Source: https://mathoverflow.net/questions/408227 -/

namespace OMA.S_mo_408227

/-- The set of two-sided multiples of one element, before taking any sums. -/
def multiples {R : Type*} [Ring R] (b : R) : Set R :=
  {x | ∃ r s : R, x = r * b * s}

/-- Multiplicatively absorbing sets are unions of sets of two-sided multiples.
Their additive closure is a two-sided ring ideal, and in an algebra it equals
their linear span. Full linear span need not make the absorbing set equal
to the algebra. -/
theorem main :
    (∀ (R : Type) [Ring R] (B : Set R),
      ((∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) ↔
        ∃ C : Set R, B = ⋃ b ∈ C, multiples b) ∧
      ((∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
        ∀ r x : R, x ∈ AddSubgroup.closure B →
          r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B)) ∧
    (∀ (K R : Type) [Field K] [Ring R] [Algebra K R] (B : Set R),
      (∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
      (Submodule.span K B : Set R) = ↑(AddSubgroup.closure B)) ∧
    (∃ B : Set (ℚ × ℚ),
      (∀ r b : ℚ × ℚ, b ∈ B → r * b ∈ B ∧ b * r ∈ B) ∧
      Submodule.span ℚ B = ⊤ ∧ B ≠ Set.univ) := by sorry

end OMA.S_mo_408227
