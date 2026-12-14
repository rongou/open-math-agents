import OMAReductions.R_oeis_a234347_R1

local instance (n : ℕ) : Decidable n.Prime := decidable_of_iff' _ Nat.prime_def_le_sqrt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a234347_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> [use 1; use 1; use 1; use 1; use 2; use 1; use 2; use 1; use 2; use 1; use 2; use 1; use 1; use 3; use 2; use 1; use 8; use 3; use 2; use 3; use 2; use 1; use 2; use 3; use 6; use 9; use 4; use 1; use 2; use 3; use 2; use 1; use 6; use 7; use 15; use 5; use 4; use 5; use 2; use 11; use 6; use 5; use 4; use 5; use 8; use 1; use 2; use 9; use 8; use 5] <;> decide +kernel
