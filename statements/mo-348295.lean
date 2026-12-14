import Mathlib

/-!
# The Dirichlet series of the Möbius function inverts the zeta function

The question asks for the error in truncating the Dirichlet series `∑ μ(n) / n^s` as an approximation
to `1 / ζ(s)` in the critical strip, comparing with the truncated series for `ζ(s)`. The two series
are linked by the identity `ζ(s) · ∑ μ(n) n^{-s} = 1`. Formalized here: that identity in the half-plane
of absolute convergence `Re s > 1`.

Source: https://mathoverflow.net/questions/348295
-/

namespace OMA.S_mo_348295

theorem main : ∀ s : ℂ, 1 < s.re →
    riemannZeta s * (∑' n : ℕ, ((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ) ^ s) = 1 := by
  sorry

end OMA.S_mo_348295
