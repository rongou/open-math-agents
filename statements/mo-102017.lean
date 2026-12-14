import Mathlib

/-! Fast inversion of a special kind of matrices - approximations are ok
https://mathoverflow.net/questions/102017 -/
namespace OMA.S_mo_102017

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable def D {n : ℕ} (M : Mat n) : Mat n := Matrix.diagonal (fun i => M i i)
noncomputable def R {n : ℕ} (M : Mat n) : Mat n := M - D M

/-- Existence of the target product, with an actual two-sided inverse. -/
theorem main : ∀ n : ℕ, 0 < n → ∀ M : Mat n, (∀ i j, 0 ≤ M i j) →
    (∀ j, ∑ i, M i j = 1) → ∃ X B : Mat n,
    (1 - R M) * B = 1 ∧ B * (1 - R M) = 1 ∧ X = D M * B := by sorry
end OMA.S_mo_102017
