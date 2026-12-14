import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Laplace problem with Robin boundary condition on a wedge

Source: https://mathoverflow.net/questions/283385
Credit: @yhay81

For a wedge `Ω = {(r, φ) : r > 0, φ ∈ (0, ω)}` and `α ∈ ℂ \ {0}`, the question notes that
unlike the Dirichlet and Neumann cases, the Robin boundary condition
`-(1/r) ∂_φ u + α u = 0` at `φ = 0` prevents separation of variables `u(r, φ) = R(r) Φ(φ)`.

We formalize this obstruction: if `u(r, φ) = R(r) Φ(φ)` satisfies the Robin boundary condition
at `φ = 0` for all `r > 0`, and `R` is nonzero at two distinct positive radii `r₁ ≠ r₂`, then
`Φ(0) = 0` and `Φ'(0) = 0`. Consequently, if `Φ` also solves any separated angular eigenvalue
ODE `Φ''(φ) + λ Φ(φ) = 0` (`λ ∈ ℂ`), then `Φ ≡ 0` identically (so no nontrivial separable
solution exists).
-/

namespace OMA.S_mo_283385

theorem main :
    ∀ (α lam : ℂ) (R Φ : ℝ → ℂ),
      α ≠ 0 →
      (∀ r : ℝ, 0 < r → -((r : ℂ)⁻¹) * (R r * deriv Φ 0) + α * (R r * Φ 0) = 0) →
      (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ r₁ ≠ r₂ ∧ R r₁ ≠ 0 ∧ R r₂ ≠ 0) →
      Φ 0 = 0 ∧ deriv Φ 0 = 0 ∧
        (Differentiable ℝ Φ →
          Differentiable ℝ (deriv Φ) →
          (∀ φ : ℝ, deriv (deriv Φ) φ + lam * Φ φ = 0) →
          ∀ φ : ℝ, Φ φ = 0) := by
  sorry

end OMA.S_mo_283385
