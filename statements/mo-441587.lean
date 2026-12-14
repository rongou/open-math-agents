import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fourier transform of a convolution on ℝ

Source: https://mathoverflow.net/questions/441587 (question body).

In the question body, the classical Fourier transform on `ℝ` with kernel `e^{2π i x ξ}` is
stated to convert convolution into pointwise multiplication: `ℱ(f * g) = ℱ(f) · ℱ(g)`.
Here `f, g : ℝ → ℂ` are Lebesgue-integrable (`MeasureTheory.Integrable`), convolution is
`(f * g)(x) = ∫ y, f y * g (x - y)`, and the Fourier transform is
`ℱ f ξ = ∫ x, Complex.exp (2 * Real.pi * Complex.I * x * ξ) * f x`.

Credit: @yhay81

Not stated: the main open-ended question asking for further analogies between the classical
Fourier transform and the Fourier–Mukai transform on abelian varieties.
-/

open MeasureTheory

namespace OMA.S_mo_441587

/-- Classical Fourier transform on `ℝ` with kernel `exp(2π i x ξ)`. -/
noncomputable def fourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ξ) * f x

/-- Convolution of two functions on `ℝ`. -/
noncomputable def conv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, f y * g (x - y)

/-- For integrable functions `f, g : ℝ → ℂ`, the Fourier transform converts convolution into
pointwise multiplication. -/
theorem main :
    ∀ (f g : ℝ → ℂ), Integrable f → Integrable g → ∀ ξ : ℝ,
      fourier (conv f g) ξ = fourier f ξ * fourier g ξ := by
  sorry

end OMA.S_mo_441587
