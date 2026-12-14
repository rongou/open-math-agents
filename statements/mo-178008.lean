import Mathlib

/-! # Contour plots of Riemann zeta-function

In the half-plane `Re s > 1`, the real and imaginary zero loci of the
Riemann zeta function have no common point.

Source: https://mathoverflow.net/questions/178008 -/
namespace OMA.S_mo_178008

theorem main : ∀ s : ℂ, 1 < s.re → ¬ ((riemannZeta s).re = 0 ∧ (riemannZeta s).im = 0) := by
  sorry

end OMA.S_mo_178008
