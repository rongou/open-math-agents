import Mathlib

/-! Source: https://mathoverflow.net/questions/123067 -/

namespace OMA.S_mo_123067

open Set

/-- A set is measurable in the sigma algebra of a bornology exactly when
it or its complement is a countable union of bounded sets. -/
theorem main : ∀ (X : Type*) [Bornology X] (s : Set X),
    @MeasurableSet X (MeasurableSpace.generateFrom {t | Bornology.IsBounded t}) s ↔
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i) := by sorry

end OMA.S_mo_123067
