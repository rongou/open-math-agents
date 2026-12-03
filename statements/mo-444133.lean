import Mathlib
/-! # Reducedness assumption on X/S in Sernesi's Deformations of Algebraic Schemes
https://mathoverflow.net/questions/444133

A submodule of a finite free module killed elementwise by regular elements vanishes without reducedness. For generic vanishing, the annihilator of each section contains an element outside each minimal prime (the stalk localization criterion); reducedness then suffices.
-/
namespace OMA.S_mo_444133

theorem main : ∀ (A : Type*) [CommRing A] (n : ℕ) (M : Submodule A (Fin n → A)),
    ((∀ x ∈ M, ∃ a ∈ nonZeroDivisors A, a • x = 0) → M = ⊥) ∧
    (IsReduced A → (∀ p ∈ minimalPrimes A, ∀ x ∈ M, ∃ a ∉ p, a • x = 0) → M = ⊥) := by sorry
end OMA.S_mo_444133
