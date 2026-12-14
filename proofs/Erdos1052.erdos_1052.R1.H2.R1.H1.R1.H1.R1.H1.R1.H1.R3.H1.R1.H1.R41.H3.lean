import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R41
import Mathlib

/-!
The largest prime divisor of a unitary perfect number divides a factor of its unitary
divisor sum. A smaller odd prime with exponent one has successor below the largest
prime by parity, and the largest prime cannot divide its own successor.
-/

-- adapted from `largest_prime` in Erdos1052.erdos_1052.R3.H2.R14.H1.lean
-- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨q, hq, hdvd⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hprod
  by_cases hq2 : q = 2
  · subst q
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hdvd
  · right
    refine ⟨q, hq, hq2, ?_, hdvd⟩
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hpos := hqprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    by_contra hsmall
    have he : n.factorization q = 1 := by omega
    rw [he, pow_one] at hdvd
    have hne : q ≠ P := by
      rintro rfl
      exact hPprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl q)).mpr hdvd)
    have hlt := lt_of_le_of_ne (hmax q hq) hne
    have hqge := hqprime.two_le
    have hP2 : P ≠ 2 := by omega
    have hqodd := Nat.odd_iff.mp (hqprime.odd_of_ne_two hq2)
    have hPodd := Nat.odd_iff.mp (hPprime.odd_of_ne_two hP2)
    have hbound : P ≤ 1 + q := Nat.le_of_dvd (by omega) hdvd
    omega
