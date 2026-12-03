import Mathlib

/-!
Source: https://mathoverflow.net/questions/260502
Formalization: AI-generated with Codex, submitted by @Genbox.

An absolutely summable sequence of Fourier coefficients gives a globally
bounded Fourier series. Any function represented almost everywhere by this
series is bounded almost everywhere by the sum of coefficient norms. No
converse or reconstruction from arbitrary L² data is claimed.
-/

namespace OMA.S_mo_260502

theorem main : ∀ c : ℤ → ℂ, Summable (fun n => ‖c n‖) →
    (∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑' n : ℤ, ‖c n‖) ∧
    (∀ f : ℝ → ℂ, (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), f x = ∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) →
      ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), ‖f x‖ ≤ ∑' n : ℤ, ‖c n‖) := by
  sorry

end OMA.S_mo_260502