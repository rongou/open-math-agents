import Mathlib

/-! # Interpreting the covariance of Poincaré plots

Source: https://mathoverflow.net/questions/476959

For the uncentered matrix in the question, a unit eigenvector gives a linear
lag filter. Its eigenvalue measures the total squared residual of the filter,
bounds each individual squared residual, and vanishes exactly for a linear
relation satisfied on every observed window.
-/
namespace OMA.S_mo_476959

theorem main : ∀ (n k : ℕ) (x : ℕ → ℝ) (v : Fin k → ℝ) (a : ℝ),
    let X : Matrix (Fin k) (Fin n) ℝ := fun i j => x (j.val + i.val)
    let residual := fun j : Fin n => ∑ i : Fin k, x (j.val + i.val) * v i
    (∑ i, v i ^ 2) = 1 → (X * X.transpose).mulVec v = a • v →
      a = ∑ j, (residual j)^2 ∧
      (∀ j, (residual j)^2 ≤ a) ∧
      (a = 0 ↔ ∀ j, residual j = 0) := by sorry

end OMA.S_mo_476959
