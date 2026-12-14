import Mathlib

/-!
# Poisson summation for Schwartz functions

The question asks how the harmonic theta series of an even unimodular lattice, a modular form for
`SL₂(ℤ)`, arises from the global theta correspondence, and notes that its modularity is proved with the
Poisson summation formula. Formalized here: that formula in one variable: for a Schwartz function
`f : ℝ → ℂ` and `x : ℝ`, `∑ₙ f(x + n) = ∑ₙ f̂(n) e^{2πi n x}`.

Source: https://mathoverflow.net/questions/425381
-/

namespace OMA.S_mo_425381

theorem main : ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ),
    ∑' n : ℤ, f (x + n) = ∑' n : ℤ, (FourierTransform.fourier f) (n : ℝ) * fourier n (x : UnitAddCircle) := by
  sorry

end OMA.S_mo_425381
