import Mathlib

namespace OMA.S_mo_172656

/-- The cubic polynomial `f(x) = -x₀²/2 - x₁² + x₂²/2 + x₀ x₁ x₂` on `ℝ³`, whose
Hessian at `p` is `[[ -1, p₂, p₁ ], [ p₂, -2, p₀ ], [ p₁, p₀, 1 ]]`. -/
noncomputable def f (x : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (x 0) ^ 2 - (x 1) ^ 2 + (1 / 2 : ℝ) * (x 2) ^ 2 + x 0 * x 1 * x 2

/-- The Hessian matrix of `f` at `p ∈ ℝ³`. -/
def hessianF (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, p 2, p 1;
     p 2, -2, p 0;
     p 1, p 0, 1]

/-- The Lie bracket `[X, Y](0)` of two vector fields on `ℝ³` at the origin,
defined as `D_{X(0)} Y(0) - D_{Y(0)} X(0)`. -/
noncomputable def lieBracketAtZero
    (X Y : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  fderiv ℝ Y 0 (X 0) - fderiv ℝ X 0 (Y 0)

/-- The Hessian eigenspace distribution `T^{<0}` is not in general integrable (involutive)
on a Riemannian manifold: for `f(x) = -x₀²/2 - x₁² + x₂²/2 + x₀ x₁ x₂` on `ℝ³`,
0 is not an eigenvalue of `hessianF p` on the open cube `|pᵢ| < 1/4`, yet for any
differentiable positive eigenvector field `n` with `n(0) = e₂` and any differentiable
vector fields `X, Y` in `T^{<0}` (orthogonal to `n`) with `X(0) = e₀` and `Y(0) = e₁`,
their Lie bracket `[X, Y](0)` has non-zero `e₂`-component `1/6`, hence does not lie in
`T^{<0}_0`. -/
theorem main :
    (∀ p : Fin 3 → ℝ, (∀ i, |p i| < 1 / 4) → (hessianF p).det ≠ 0) ∧
    (∀ (n X Y : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → ℝ),
      DifferentiableAt ℝ n 0 →
      DifferentiableAt ℝ X 0 →
      DifferentiableAt ℝ Y 0 →
      DifferentiableAt ℝ μ 0 →
      n 0 = Pi.single 2 1 →
      μ 0 = 1 →
      X 0 = Pi.single 0 1 →
      Y 0 = Pi.single 1 1 →
      (∀ p, (∀ i, |p i| < 1 / 4) → (hessianF p).mulVec (n p) = μ p • n p) →
      (∀ p, (∀ i, |p i| < 1 / 4) → ∑ i : Fin 3, X p i * n p i = 0) →
      (∀ p, (∀ i, |p i| < 1 / 4) → ∑ i : Fin 3, Y p i * n p i = 0) →
      lieBracketAtZero X Y 2 = 1 / 6) := by
  sorry

end OMA.S_mo_172656
