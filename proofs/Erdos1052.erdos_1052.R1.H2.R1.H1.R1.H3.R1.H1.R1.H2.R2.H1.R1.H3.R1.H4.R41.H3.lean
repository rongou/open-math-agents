import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41
import Mathlib

/-! Graham's largest prime factor lemma for unitary perfect numbers. -/

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  -- The unitary divisor sum identity comes from Erdos1052.erdos_1052.R1.
  obtain ⟨hnPos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [← sum_udiv_eq_prod hnPos.ne', hsum]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  have hrPrime := Nat.prime_of_mem_primeFactors hr
  have hexp := hrPrime.factorization_pos_of_dvd hnPos.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hrlt : r < P := by
    refine lt_of_le_of_ne (hmax r hr) ?_
    intro hrEq
    subst r
    exact hprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self P hexp.ne')).mpr hdiv)
  by_cases hrTwo : r = 2
  · subst r
    exact Or.inl (by simpa only [Nat.factorization_def _ Nat.prime_two, add_comm] using hdiv)
  · refine Or.inr ⟨r, hr, hrTwo, ?_, hdiv⟩
    by_contra h
    have hexpOne : n.factorization r = 1 := by omega
    rw [hexpOne, pow_one] at hdiv
    have hPTwo : P ≠ 2 := ne_of_gt (hrPrime.two_le.trans_lt hrlt)
    have hPOdd := Nat.odd_iff.mp (hprime.odd_of_ne_two hPTwo)
    have hrOdd := Nat.odd_iff.mp (hrPrime.odd_of_ne_two hrTwo)
    have hlt : 1 + r < P := by omega
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hdiv)
