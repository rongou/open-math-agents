import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41
import Mathlib

/-! The largest prime factor of a unitary perfect number divides a product term
coming from `2` or from a prime occurring with exponent at least two. -/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hnpos, hsum⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
    hsum.symm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hprod
  rcases eq_or_ne r 2 with rfl | hr2
  · left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv
  · right
    have hrprime := Nat.prime_of_mem_primeFactors hr
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hexp := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hrepeat
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hdiv
    have hrP := hmax r hr
    have hne : r ≠ P := by
      intro heq
      subst r
      have h := Nat.dvd_sub hdiv (dvd_rfl : P ∣ P)
      exact hPprime.not_dvd_one (by simpa only [Nat.add_sub_cancel] using h)
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) hdiv
    have heq : 1 + r = P := by omega
    have hP2 : P ≠ 2 := by
      have := hrprime.two_le
      omega
    have hrodd := hrprime.eq_two_or_odd.resolve_left hr2
    have hPodd := hPprime.eq_two_or_odd.resolve_left hP2
    omega
