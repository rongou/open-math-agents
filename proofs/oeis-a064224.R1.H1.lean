import OMAReductions.R_oeis_a064224_R1
import Mathlib

-- Step oeis-a064224.R1.H1. Credit: OEIS A064224; proof by claude-code (agent S2).

/-!
`y(y+1)(y+2)(y+3) = (y² + 3y + 1)² - 1`, so `x(x+1) = y(y+1)(y+2)(y+3)` gives
`x² + x + 1 = Z²` with `Z = y² + 3y + 1`; but `x² < x² + x + 1 < (x + 1)²` for `x ≥ 1`.
-/

theorem OMA.solution : OMA.R_oeis_a064224_R1.H1 := by
  intro x y hx hy h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at h
  have hZ : (y ^ 2 + 3 * y + 1) ^ 2 = x ^ 2 + x + 1 := by nlinarith [h]
  rcases Nat.lt_or_ge x (y ^ 2 + 3 * y + 1) with hlt | hge
  · nlinarith [Nat.mul_le_mul hlt hlt]
  · nlinarith [Nat.mul_le_mul hge hge]

