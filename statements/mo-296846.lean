import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Integrability and `L¹` bound for weighted Fourier transforms of bandlimited functions

Source: https://mathoverflow.net/questions/296846 (question body).
The question observes that if a bandlimited function (whose Fourier transform `g` is supported
in `[-B, B]`) has an `L¹` Fourier transform, then all its higher derivatives also have `L¹`
Fourier transforms. In frequency space, differentiation corresponds to multiplication by
`(i ξ)^k`. We formalize that if `g : ℝ → ℂ` is Lebesgue-integrable and supported in `[-B, B]`
(`B ≥ 0` and `∀ ξ, B < |ξ| → g ξ = 0`), then for every `k : ℕ`, the weighted function
`ξ ↦ (Complex.I * ξ) ^ k * g ξ` is integrable and satisfies
`∫ ξ, ‖(Complex.I * ξ) ^ k * g ξ‖ ≤ B ^ k * ∫ ξ, ‖g ξ‖`.
Credit: @yhay81

Not stated here: the open question of finding a categorical foundation unifying manifolds of
bounded geometry and bandlimited functions.
-/

namespace OMA.S_mo_296846

open MeasureTheory

theorem main :
    ∀ (g : ℝ → ℂ) (B : ℝ),
      0 ≤ B →
      Integrable g →
      (∀ ξ : ℝ, B < |ξ| → g ξ = 0) →
      ∀ k : ℕ,
        Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) ∧
        ∫ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖ ≤ B ^ k * ∫ ξ : ℝ, ‖g ξ‖ := by
  sorry

end OMA.S_mo_296846
