import OMAReductions.R_oeis_a185104_R1
import Mathlib

-- Step oeis-a185104.R1.H2: hypothesis H2 of reduction oeis-a185104.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a185104


theorem OMA.solution : OMA.R_oeis_a185104_R1.H2 := by
  change Nat.Prime 11111111111111111111111
  apply lucas_primality _ (11 : ZMod _)
  · reduce_mod_char
  · intro q hq hqd
    rw [show 11111111111111111111111 - 1 =
        2 * (5 * (11 * (11 * (23 * (4093 * (8779 * (21649 * 513239)))))))
        from by norm_num] at hqd
    simp only [Nat.Prime.dvd_mul hq,
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 23 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4093 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 8779 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 21649 from by norm_num),
      Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 513239 from by norm_num)] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
