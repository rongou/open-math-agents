import OMAReductions.R_oeis_a223087_R1
import Mathlib

-- Step oeis-a223087.R1.H1: the first 300 terms of the trajectory of 80 are computed by the kernel; none returns to 80.

open OMA.S_oeis_a223087 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a223087_R1.H1 := by
  have h : ∀ n < 301, 2 ≤ n → a n ≠ a 1 := by
    unfold a
    decide +kernel
  intro n hn h2
  exact h n (by omega) h2
