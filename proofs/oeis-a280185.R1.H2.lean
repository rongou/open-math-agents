import OMAReductions.R_oeis_a280185_R1
import Mathlib

/-! Exact decimal digit-sum evaluation using Mathlib's fast doubling implementation. -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a280185_R1.H2 := by
  unfold OMA.R_oeis_a280185_R1.H2 OMA.S_oeis_a280185.a
  rw [Nat.fib_eq_fastFib]
  decide +kernel
