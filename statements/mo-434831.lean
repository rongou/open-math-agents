import Mathlib

namespace OMA.S_mo_434831

/-- The cube splits into six square pyramids with common apex at the origin:
choose a coordinate of largest absolute value and its sign. Distinct
coordinate directions cannot both satisfy the strict interior inequalities.
This gives the elementary cube-decomposition construction relevant to
MathOverflow 434831; the periodic extension and classification of other
space-filling pyramids are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ v : Fin 3 → ℝ, (∀ i, |v i| ≤ 1) →
    (∃ (i : Fin 3) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε*v i ∧ ε*v i ≤ 1 ∧
      ∀ j, |v j| ≤ ε*v i) ∧
    (∀ i j : Fin 3, (∀ k, k ≠ i → |v k| < |v i|) →
      (∀ k, k ≠ j → |v k| < |v j|) → i = j) := by
  sorry

end OMA.S_mo_434831