import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41

open OMA.R_Erdos1052_erdos_1052_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hdiv : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hsum]
    exact (Nat.dvd_of_mem_primeFactors hP).trans (dvd_mul_left n 2)
  obtain ⟨r, hr, hrd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdiv
  have hpr := Nat.prime_of_mem_primeFactors hr
  have hre := hpr.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hrne : r ≠ P := by
    intro heq
    subst r
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self P hre.ne')).2 hrd)
  have hrlt := lt_of_le_of_ne (hmax r hr) hrne
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def _ Nat.prime_two, add_comm] using hrd
  · right
    refine ⟨r, hr, hr2, ?_, hrd⟩
    by_contra! he
    have h1 : n.factorization r = 1 := by omega
    rw [h1, pow_one] at hrd
    have hle := Nat.le_of_dvd (by positivity : 0 < 1 + r) hrd
    have hp2 : P ≠ 2 := by have := hpr.two_le; omega
    have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hro := Nat.odd_iff.mp (hpr.odd_of_ne_two hr2)
    omega
