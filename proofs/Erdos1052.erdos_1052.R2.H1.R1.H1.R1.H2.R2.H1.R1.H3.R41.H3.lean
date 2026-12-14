import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41
import Mathlib

/-! The largest prime factor of a unitary perfect number divides a product factor
coming from the prime 2 or from an odd prime with exponent at least two. -/

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hPprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPprod
  rcases eq_or_ne r 2 with rfl | hr2
  · left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hdiv
  · right
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrpos := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hexp
    have hrone : n.factorization r = 1 := by omega
    rw [hrone, pow_one] at hdiv
    -- For an odd prime r, the half of 1 + r is positive and strictly below P.
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    have hP2 : ¬ P ∣ 2 := by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq hPprime Nat.prime_two).mp hd
      omega
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have heven : 1 + r = 2 * (k + 1) := by omega
    rw [heven] at hdiv
    have hhalf := (hPprime.dvd_mul.mp hdiv).resolve_left hP2
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    omega
