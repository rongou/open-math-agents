import OMAReductions.R_oeis_a111213_R2
import Mathlib

/-!
# A111213, step R2.H2: enough primes below `m ^ 8`

The reduction R2 already proves this supply of primes as `side_length_supply`
(from `many_odd_primes`).
-/

theorem OMA.solution : OMA.R_oeis_a111213_R2.H2 :=
  OMA.R_oeis_a111213_R2.side_length_supply
