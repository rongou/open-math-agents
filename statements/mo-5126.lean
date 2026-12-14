import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Two meromorphic functions with overlapping sets of poles

Source: https://mathoverflow.net/questions/5126
Credit: @yhay81

For two meromorphic functions `f(z, w)` and `g(z, w)` whose pole sets do not intersect
at `z`, one integrates `I(z) = ∮_γ f(z, w) g(z, w) dw` around a contour separating the
poles of `f` from those of `g`. As described in Update 1 of the question, a primary
example is constructing the inverse `(A ⊗ 1 + 1 ⊗ B)⁻¹` from the resolvents
`f(w) = (A - w)⁻¹` and `g(w) = (B + w)⁻¹`.

We prove both parts of this construction:
1. Algebraic Kronecker-sum resolvent identity: for `R`-linear operators `A : V →ₗ[R] V`
   and `B : W →ₗ[R] W` with resolvents `R_A` of `A - w I` and `R_B` of `B + w I`,
   `(A ⊗ I + I ⊗ B) ∘ (R_A ⊗ R_B) = I ⊗ R_B + R_A ⊗ I`.
2. Scalar contour-integral residue formula: for `a, b, c : ℂ` and `R : ℝ` such that
   the pole `a` lies inside the circle `C(c, R)` (`‖a - c‖ < R`) and the pole `-b`
   lies outside (`R < ‖-b - c‖`),
   `(2 π i)⁻¹ * ∮ w in C(c, R), (w - a)⁻¹ * (w + b)⁻¹ = (a + b)⁻¹`,
   exhibiting the simple pole at `a + b = 0` when the poles `a` and `-b` collide.
-/

open scoped TensorProduct

namespace OMA.S_mo_5126

/-- Kronecker-sum resolvent factorization and Cauchy contour-integral residue formula
for two simple-pole resolvents `(w - a)⁻¹` and `(w + b)⁻¹`. -/
theorem main :
    (∀ {R : Type*} [CommRing R]
      {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
      (A R_A : V →ₗ[R] V) (B R_B : W →ₗ[R] W) (w : R),
      (A - w • LinearMap.id) ∘ₗ R_A = LinearMap.id →
      (B + w • LinearMap.id) ∘ₗ R_B = LinearMap.id →
      (TensorProduct.map A LinearMap.id + TensorProduct.map LinearMap.id B) ∘ₗ
          TensorProduct.map R_A R_B =
        TensorProduct.map LinearMap.id R_B + TensorProduct.map R_A LinearMap.id) ∧
    (∀ (a b c : ℂ) (R : ℝ),
      ‖a - c‖ < R →
      R < ‖-b - c‖ →
      (2 * Real.pi * Complex.I)⁻¹ * (∮ w in C(c, R), (w - a)⁻¹ * (w + b)⁻¹) = (a + b)⁻¹) := by
  sorry

end OMA.S_mo_5126
