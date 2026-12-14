import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R41
import Mathlib

/-!
# The largest prime factor of a unitary perfect number

The unitary divisor product formula is `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul`
from the reduction by @adammcarter.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hP_prime := Nat.prime_of_mem_primeFactors hP
  have hdvd : P ∣ 2 * n := (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hdvd
  obtain ⟨r, hr, hdiv⟩ :=
    (hP_prime.prime.dvd_finsetProd_iff (fun q => 1 + q ^ n.factorization q)).mp hdvd
  by_cases hr2 : r = 2
  · subst r
    left
    simpa [n.factorization_def Nat.prime_two, Nat.add_comm] using hdiv
  right
  refine ⟨r, hr, hr2, ?_, hdiv⟩
  have hr_prime := Nat.prime_of_mem_primeFactors hr
  have hr_le := hmax r hr
  have hr_gt_two : 2 < r := lt_of_le_of_ne hr_prime.two_le (Ne.symm hr2)
  have hP_ne_two : 2 ≠ P := ne_of_lt (hr_gt_two.trans_le hr_le)
  have h_exp_pos := hr_prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  by_contra hsmall
  have h_exp : n.factorization r = 1 := by omega
  rw [h_exp, pow_one] at hdiv
  have h_even : 2 ∣ 1 + r := by
    have := hr_prime.eq_two_or_odd.resolve_left hr2
    omega
  have h_double : 2 * P ≤ 1 + r :=
    Nat.le_of_dvd (by positivity) (Nat.Prime.dvd_mul_of_dvd_ne hP_ne_two Nat.prime_two
      hP_prime h_even hdiv)
  omega
