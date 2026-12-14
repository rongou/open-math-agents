import Mathlib

/-! # Finding minimum of function using its Fourier transform
Source: https://mathoverflow.net/questions/421011

The assertion that a strictly positive Fourier density guarantees an attained
minimum, already in dimension one. The integral convention is the one in the
question (no normalization factor).
-/
namespace OMA.S_mo_421011

theorem main :
    ∀ (ψ f : ℝ → ℝ),
      (∀ k, 0 < ψ k) → MeasureTheory.Integrable ψ →
      (∀ x, (f x : ℂ) = ∫ k : ℝ,
        (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) →
      ∃ x₀, ∀ x, f x₀ ≤ f x := by sorry

end OMA.S_mo_421011
