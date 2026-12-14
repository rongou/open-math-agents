import Mathlib

/-! # Speed up Linear programming
Source: https://mathoverflow.net/questions/180689

The proposed vertex search, as a universal correctness claim: whenever
an objective attains its minimum, some precomputed vertex attains it.
-/
namespace OMA.S_mo_180689

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | b ≤ A.mulVec x}

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ), (∃ x ∈ feasible A b, ∀ y ∈ feasible A b, dotProduct c x ≤ dotProduct c y) →
    ∃ v ∈ (feasible A b).extremePoints ℝ, ∀ y ∈ feasible A b, dotProduct c v ≤ dotProduct c y := by sorry

end OMA.S_mo_180689
