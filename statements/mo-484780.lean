import Mathlib

/-!
# Elementary function with only primes as zeroes

Source: https://mathoverflow.net/questions/484780
Credit: @marcusbuffett

The real-valued function is defined at every integer. Its only operations
are arithmetic, real powers of a positive constant, sine, and square
roots of squares. The real parameter encodes the prime indicators.
-/

namespace OMA.S_mo_484780

noncomputable def positivePart (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2)) / 2

noncomputable def primeZero (a x : ℝ) : ℝ :=
  positivePart (Real.sin (2 * Real.pi * (8 : ℝ) ^ x * a)) + positivePart (-x)

theorem main :
    ∃ a : ℝ, ∀ z : ℤ, primeZero a (z : ℝ) = 0 ↔ 0 ≤ z ∧ z.toNat.Prime := by
  sorry

end OMA.S_mo_484780
