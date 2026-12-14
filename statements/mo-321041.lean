import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Analyticity of the Fourier-Laplace transform on a horizontal strip

Source: https://mathoverflow.net/questions/321041 (question body and comment
quoting Reed-Simon Theorem IX.13: exponential decay `e^{b|x|} f` for all
`b < a` implies analyticity of the Fourier-Laplace transform on the strip
`|Im z| < a`).

Let `a > 0` and let `f : ℝ → ℂ` be `AEStronglyMeasurable` with respect to
Lebesgue measure `volume` such that `x ↦ (Real.exp (b * |x|) : ℂ) * f x` is
integrable on `ℝ` for every `b < a`. We prove that the Fourier-Laplace
transform `z ↦ ∫ x : ℝ, Complex.exp (-Complex.I * z * (x : ℂ)) * f x` is
complex-differentiable at every `z : ℂ` in the horizontal strip `|z.im| < a`
(hence `DifferentiableOn ℂ` on `{z : ℂ | |z.im| < a}`).

Credit: @yhay81

Not stated: the `L²` converse direction of Reed-Simon Theorem IX.13, or
spaces of entire test functions and distributions.
-/

open MeasureTheory

namespace OMA.S_mo_321041

/-- If `x ↦ exp(b |x|) f(x)` is integrable on `ℝ` for every `b < a` (`a > 0`),
then the Fourier-Laplace transform is holomorphic on `{z : ℂ | |z.im| < a}`. -/
theorem main :
    ∀ (a : ℝ) (_ : 0 < a) (f : ℝ → ℂ),
      AEStronglyMeasurable f volume →
      (∀ b : ℝ, b < a → Integrable (fun x : ℝ => (Real.exp (b * |x|) : ℂ) * f x) volume) →
      DifferentiableOn ℂ
        (fun z : ℂ => ∫ x : ℝ, Complex.exp (-Complex.I * z * (x : ℂ)) * f x)
        {z : ℂ | |z.im| < a} := by
  sorry

end OMA.S_mo_321041
