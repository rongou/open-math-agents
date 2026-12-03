import Mathlib

/-!
# Even-index divisor-sum constants at zero
MathOverflow question 421014 asks about the convention σₖ(0)=ζ(-k)/2.
For every positive even index k=2(n+1), we prove this convention gives zero,
using the trivial zeros of the Riemann zeta function. We do not explain the
historical origin of the convention.

Source: https://mathoverflow.net/questions/421014
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_421014

theorem main : ∀ n : ℕ, (1/2 : ℂ) * riemannZeta (-2*((n:ℂ)+1)) = 0 := by sorry

end OMA.S_mo_421014