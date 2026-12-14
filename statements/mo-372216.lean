import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Infinitesimal volume change and divergence for arbitrary volume densities (Finsler manifolds)

Source: https://mathoverflow.net/questions/372216
Credit: @yhay81

The question asks how the pullback of a volume form `μ = σ(x) dx¹ ∧ ... ∧ dxⁿ`
(such as the Busemann-Hausdorff or Holmes-Thompson volume form of a Finsler metric)
changes infinitesimally under the flow `φ_t` of a vector field `Z`, and what
divergence `div_μ(Z)` satisfies `∂_t f_t(x)|_{t=0} = div_μ(Z)(x)` where
`φ_t^* μ = f_t μ`.

In local coordinates, the pullback volume ratio is
`f_t(x) = (σ(φ_t(x)) / σ(x)) * det(Dφ_t(x))`.
We prove that for ANY smooth positive volume density `σ` (independent of any
Riemannian structure), if `φ_0(x) = x`, `Dφ_0(x) = I`, `∂_t σ(φ_t(x))|_{t=0} = dσ`,
and `∂_t (Dφ_t(x))|_{t=0} = DZ`, then
`∂_t f_t(x)|_{t=0} = (dσ + σ(x) * tr(DZ)) / σ(x) = div_μ(Z)(x)`.
-/

namespace OMA.S_mo_372216

open Matrix

/-- For any positive volume density `σ` and local flow Jacobian `J(t) = Dφ_t(x)` with
`J(0) = I`, `J'(0) = DZ`, and `∂_t σ(φ_t(x))|_{t=0} = dσ`, the pullback volume ratio
`f(t) = (σ(φ_t(x)) / σ(x)) * det(J(t))` has derivative `(dσ + σ(x) * tr(DZ)) / σ(x)`
at `t = 0`. -/
theorem main :
    ∀ (n : ℕ) (σ : (Fin n → ℝ) → ℝ) (φ : ℝ → Fin n → ℝ) (x : Fin n → ℝ)
      (dσ : ℝ) (J : ℝ → Matrix (Fin n) (Fin n) ℝ) (DZ : Matrix (Fin n) (Fin n) ℝ),
      σ x ≠ 0 →
      φ 0 = x →
      HasDerivAt (fun t => σ (φ t)) dσ 0 →
      J 0 = 1 →
      (∀ i j : Fin n, HasDerivAt (fun t => J t i j) (DZ i j) 0) →
      HasDerivAt (fun t => (σ (φ t) / σ x) * (J t).det)
        ((dσ + σ x * Matrix.trace DZ) / σ x) 0 := by
  sorry

end OMA.S_mo_372216
