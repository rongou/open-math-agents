import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniform ellipticity, invertibility, and perturbation stability for real matrices

Source: https://mathoverflow.net/questions/443253 (question body).
The question considers an elliptic PDE `-div(A ∇u) = f` where `A` is a uniformly elliptic
real matrix (`ξᵀ A ξ ≥ c |ξ|²` with `c > 0`) and its small perturbation `A + δ B`.

Conventions:
* `A : Matrix (Fin n) (Fin n) ℝ` satisfies uniform ellipticity
  `∀ ξ : Fin n → ℝ, c * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)` with `0 < c`.
* We prove:
  (1) `A.mulVec` is injective and `IsUnit A.det` (so `A` is invertible);
  (2) `c * Real.sqrt (dotProduct ξ ξ) ≤ Real.sqrt (dotProduct (A.mulVec ξ) (A.mulVec ξ))`
      for all `ξ : Fin n → ℝ`;
  (3) if `B : Matrix (Fin n) (Fin n) ℝ` satisfies `|dotProduct ξ (B.mulVec ξ)| ≤ M * dotProduct ξ ξ`
      for all `ξ` and `0 ≤ δ` with `δ * M < c`, then `A + δ • B` is uniformly elliptic with
      constant `c - δ * M > 0` and hence also invertible (`IsUnit (A + δ • B).det`).

Credit: @yhay81

Not stated here: Hölder regularity `C^α`, Poincaré inequalities, or the question's main query
on `L^∞` gradient estimates for solutions of the perturbed elliptic PDE.
-/

namespace OMA.S_mo_443253

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      0 < c →
      (∀ ξ : Fin n → ℝ, c * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) →
      Function.Injective A.mulVec ∧
      IsUnit A.det ∧
      (∀ ξ : Fin n → ℝ,
        c * Real.sqrt (dotProduct ξ ξ) ≤
          Real.sqrt (dotProduct (A.mulVec ξ) (A.mulVec ξ))) ∧
      (∀ (B : Matrix (Fin n) (Fin n) ℝ) (M δ : ℝ),
        (∀ ξ : Fin n → ℝ, |dotProduct ξ (B.mulVec ξ)| ≤ M * dotProduct ξ ξ) →
        0 ≤ δ → δ * M < c →
        (∀ ξ : Fin n → ℝ,
          (c - δ * M) * dotProduct ξ ξ ≤ dotProduct ξ ((A + δ • B).mulVec ξ)) ∧
        IsUnit (A + δ • B).det) := by
  sorry

end OMA.S_mo_443253
