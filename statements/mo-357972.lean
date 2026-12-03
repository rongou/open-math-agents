import Mathlib

/-!
# Continuous multipliers for an equality-constrained infinite linear program

Source: https://mathoverflow.net/questions/357972
Credit: @pq321

The question gives a linear objective and leaves the equality constraints
unspecified. Model them by a bounded operator A into the space of right-hand
sides. A continuous multiplier on that space must factor the objective through
A. The diagonal example uses the usual sequence model for real ℓ¹ and ℓ∞.
-/

namespace OMA.S_mo_357972

theorem main :
    (∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (A : X →L[ℝ] Y) (c : X →L[ℝ] ℝ),
      (∃ y : Y →L[ℝ] ℝ, ∀ x, y (A x) = c x) ↔
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖c x‖ ≤ M * ‖A x‖) ∧
    (Summable (fun n : ℕ ↦ |(1 / 2 : ℝ)^n|) ∧
      (∀ x : ℕ → ℝ, Summable (fun n ↦ |x n|) →
        (∀ n, (1 / 4 : ℝ)^n * x n = 0) → (∑' n, (1 / 2 : ℝ)^n * x n) = 0) ∧
      ¬ ∃ y : ℕ → ℝ, (∃ M : ℝ, ∀ n, |y n| ≤ M) ∧
        ∀ n, (1 / 4 : ℝ)^n * y n = (1 / 2 : ℝ)^n) := by
  sorry

end OMA.S_mo_357972
