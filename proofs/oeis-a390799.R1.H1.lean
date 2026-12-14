import OMAReductions.R_oeis_a390799_R1
import Mathlib

/-!
The registered finite range of OEIS A390799: every positive n at most 40
has a representation counted by the existing definition of a.

The interval split produces exactly the forty closed cases n = 1, ..., 40.
Each case is evaluated by the Lean kernel; the open range above 40 is not used.
-/

theorem OMA.solution : OMA.R_oeis_a390799_R1.H1 := by
  intro n hn hpos
  interval_cases n <;> decide +kernel
