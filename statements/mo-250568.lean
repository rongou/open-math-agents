import Mathlib

namespace OMA.S_mo_250568

/-- Algebraic Riemann Extension Theorem on the complex affine line:
if a rational function `p / q` over `ℂ` (with `q ≠ 0`) extends to a continuous
function `g : ℂ → ℂ` away from the zeros of `q`, then it extends to a polynomial
morphism `r : Polynomial ℂ` with `p = q * r` and `g z = r.eval z` for all `z : ℂ`. -/
theorem main :
    ∀ (p q : Polynomial ℂ) (_ : q ≠ 0) (g : ℂ → ℂ),
      Continuous g →
      (∀ z : ℂ, q.eval z ≠ 0 → g z = p.eval z / q.eval z) →
      ∃ r : Polynomial ℂ, p = q * r ∧ ∀ z : ℂ, g z = r.eval z := by
  sorry

end OMA.S_mo_250568
