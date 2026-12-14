import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-!
# Complexification of a complex structure yields a commuting involution, not a quaternionic structure

Source: https://mathoverflow.net/questions/104250 (question body).
The question asks whether a complex structure on a real-analytic manifold `M` extends naturally
to its complexification `N` as a quaternionic structure. At the linear-algebraic (tangent-space)
level, extending a complex structure `J : V →ₗ[ℝ] V` (`J² = -id`) `ℂ`-linearly to the
complexification `V_ℂ = ℂ ⊗[ℝ] V` gives `J_ℂ := J.baseChange ℂ : V_ℂ →ₗ[ℂ] V_ℂ` satisfying
`J_ℂ² = -id` and commuting with multiplication by `i`, so `(i • J_ℂ)² = +id` (a product
involution rather than a third complex structure `K` with `K² = -id` as required for a
quaternionic structure).
Credit: @yhay81

Not stated here: the nonlinear/holomorphic extension questions for real-analytic complex and
Kähler manifolds and the relation to the Feix-Kaledin hyperkähler metric on `T*M`.
-/

namespace OMA.S_mo_104250

open scoped TensorProduct

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V),
      (∀ v : V, J (J v) = -v) →
      let Jc : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) := J.baseChange ℂ
      (∀ w : ℂ ⊗[ℝ] V, Jc (Jc w) = -w) ∧
      (∀ w : ℂ ⊗[ℝ] V, Jc (Complex.I • w) = Complex.I • Jc w) ∧
      (∀ w : ℂ ⊗[ℝ] V, Complex.I • Jc (Complex.I • Jc w) = w) := by
  sorry

end OMA.S_mo_104250
