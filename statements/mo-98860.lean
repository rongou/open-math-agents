import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Constrained quadratic minimization without eigenvalues

Source: https://mathoverflow.net/questions/98860
Credit: @yhay81

When fitting an algebraic curve `P(x, y) = 0` to a cloud of points by least squares,
minimizing `∑_i P(x_i, y_i)²` subject to a linear normalization constraint `b · x = 1`
(such as fixing one coefficient) instead of a quadratic sphere constraint avoids
eigenvalue computation. As stated in the accepted approach on MathOverflow, the
problem reduces to minimizing `xᵀ A x` subject to `b · x = 1`, whose unique minimizer
for symmetric positive definite `A` and `b ≠ 0` is `x* = (A⁻¹ b) / (bᵀ A⁻¹ b)`,
achieving minimum value `(bᵀ A⁻¹ b)⁻¹`.
-/

namespace OMA.S_mo_98860

open Matrix

/-- For a real symmetric positive definite matrix `A` and nonzero vector `b`,
`x* = (b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ *ᵥ b)` is the unique minimizer of `x ⬝ᵥ (A *ᵥ x)`
subject to `b ⬝ᵥ x = 1`, with minimum value `(b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹`. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      A.PosDef → b ≠ 0 →
      let c : ℝ := b ⬝ᵥ (A⁻¹ *ᵥ b)
      let xStar : Fin n → ℝ := c⁻¹ • (A⁻¹ *ᵥ b)
      0 < c ∧
      b ⬝ᵥ xStar = 1 ∧
      xStar ⬝ᵥ (A *ᵥ xStar) = c⁻¹ ∧
      (∀ x : Fin n → ℝ, b ⬝ᵥ x = 1 →
        xStar ⬝ᵥ (A *ᵥ xStar) ≤ x ⬝ᵥ (A *ᵥ x) ∧
        (x ⬝ᵥ (A *ᵥ x) = xStar ⬝ᵥ (A *ᵥ xStar) ↔ x = xStar)) := by
  sorry

end OMA.S_mo_98860
