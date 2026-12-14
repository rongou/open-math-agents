import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open scoped InnerProductSpace Real
open MeasureTheory

namespace OMA.S_mo_346796

/--
MathOverflow 346796: Leray projector in L^∞ and negative order Besov spaces for the
Navier-Stokes equations.

For the fractional heat gradient operator `∇ e^{-t(-Δ)^α}` on `ℝ³` (`α > 0`, `t > 0`),
the `j`-th component of its Fourier multiplier kernel is
`K_{α,t,j}(x) = (2π)^{-3} ∫_{ℝ³} i ξ_j exp(-t ‖ξ‖^{2α}) exp(i ⟪ξ, x⟫) dξ`.
This theorem establishes:
1. Exact dilation scaling of the kernel:
   `K_{α,t,j}(x) = (t^{-(2α)^{-1}})^4 * K_{α,1,j}(t^{-(2α)^{-1}} • x)`.
2. Exact `L¹(ℝ³)` norm scaling:
   `∫ x, ‖K_{α,t,j}(x)‖ = t^{-(2α)^{-1}} * ∫ y, ‖K_{α,1,j}(y)‖`.
3. The `L^∞ → L^∞` decay estimate (correcting the exponent typo in the post):
   for any `M ≥ 0` and `φ : ℝ³ → ℂ` with `∀ y, ‖φ y‖ ≤ M` such that `y ↦ K_{α,t,j}(x - y) * φ y`
   and `K_{α,1,j}` are integrable,
   `‖∫ y, K_{α,t,j}(x - y) * φ y‖ ≤ t^{-(2α)^{-1}} * (∫ z, ‖K_{α,1,j}(z)‖) * M`.

Credit: @yhay81
-/
theorem main :
    ∀ (α t : ℝ), 0 < α → 0 < t →
      let K : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ := fun s j x =>
        ((2 * (π : ℂ)) ^ 3)⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin 3),
            Complex.I * (ξ j : ℂ) *
              Complex.exp (-((s * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))
      ∀ j : Fin 3,
        (∀ x : EuclideanSpace ℝ (Fin 3),
          K t j x = ((t ^ (-(2 * α)⁻¹) : ℝ) : ℂ) ^ 4 * K 1 j (t ^ (-(2 * α)⁻¹) • x)) ∧
        ((∫ x : EuclideanSpace ℝ (Fin 3), ‖K t j x‖) =
          t ^ (-(2 * α)⁻¹) * ∫ y : EuclideanSpace ℝ (Fin 3), ‖K 1 j y‖) ∧
        (∀ (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (M : ℝ),
          0 ≤ M → (∀ y, ‖φ y‖ ≤ M) →
          Integrable (fun y => ‖K 1 j y‖) →
          ∀ x : EuclideanSpace ℝ (Fin 3),
            Integrable (fun y => K t j (x - y) * φ y) →
            ‖∫ y : EuclideanSpace ℝ (Fin 3), K t j (x - y) * φ y‖ ≤
              t ^ (-(2 * α)⁻¹) * (∫ z : EuclideanSpace ℝ (Fin 3), ‖K 1 j z‖) * M) := by
  sorry

end OMA.S_mo_346796
