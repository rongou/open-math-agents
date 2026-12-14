import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41
import Mathlib

/-!
The largest prime divisor of a unitary perfect number divides a factor of the product formula for the unitary divisor sum.
The argument is adapted from `OMAStepE1052LargestPrime.largest_prime` in
proofs/Erdos1052.erdos_1052.R3.H2.R14.H1.lean.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hdiv
  by_cases he : 2 ≤ n.factorization r
  · exact Or.inr ⟨r, hr, hr2, he, hdiv⟩
  exfalso
  have hrprime := Nat.prime_of_mem_primeFactors hr
  have hepos := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have he1 : n.factorization r = 1 := by omega
  rw [he1, pow_one] at hdiv
  have hle := hmax r hr
  have hPtwo := hPprime.two_le
  have heq : 1 + r = P :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
  have hrodd := Nat.odd_iff.mp (hrprime.odd_of_ne_two hr2)
  have hPeven : 2 ∣ P := by omega
  have htwo := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hPprime).mp hPeven
  have hrtwo := hrprime.two_le
  omega
