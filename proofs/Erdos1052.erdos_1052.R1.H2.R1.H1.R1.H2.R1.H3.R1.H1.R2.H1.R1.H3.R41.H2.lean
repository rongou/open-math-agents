import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R41
import Mathlib

/-!
The smallest odd prime factor of a unitary perfect number is Mersenne if its exponent is one.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R41.H2 := by
  intro n p hn hp hp_ne_two hmin hexp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  -- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean
  have hp_succ : p + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa only [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hexp, pow_one,
      Nat.add_comm 1 p] using hd
  -- adapted from `two_pow_of_no_odd_prime` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
  intro r hr hr_ne_two hr_succ
  have hr_not_dvd_two : ¬ r ∣ 2 := fun hd =>
    hr_ne_two ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have hr_dvd_n : r ∣ n := (hr.dvd_mul.mp (hr_succ.trans hp_succ)).resolve_left hr_not_dvd_two
  have hle := hmin r (hr.mem_primeFactors hr_dvd_n hn.2.ne') hr_ne_two
  -- adapted from `two_mul_le` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
  have hbound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    hr hr_ne_two hp_prime hp_ne_two hr_succ
  have hr_ge_two := hr.two_le
  omega
