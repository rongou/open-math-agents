import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1
import Mathlib

/-! A unitary perfect number is even and has an odd prime factor. -/

-- adapted from `two_dvd_and_odd_prime_of_isUnitaryPerfect` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R2.H2.lean
-- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean
-- adapted from `prod_primeFactors_pow_self` in Erdos1052.erdos_1052.R1.lean
-- adapted from `card_odd_primeFactors_le` in Erdos1052.erdos_1052.R1.lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1.H2 := by
  intro n hn
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  have hcard : 1 < n.primeFactors.card := by
    by_contra! h
    by_cases hzero : n.primeFactors.card = 0
    · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty] at hbal hself
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
      rw [hp, Finset.prod_singleton] at hbal hself
      have hone : n = 1 := by omega
      simp [hone] at hp
  have heven : 2 ∣ n := by
    by_contra hodd
    have hall : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      rintro p hp rfl
      exact hodd (Nat.dvd_of_mem_primeFactors hp)
    have hfilter : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors :=
      Finset.filter_eq_self.mpr hall
    have hbound := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [hfilter, padicValNat.eq_zero_of_not_dvd hodd] at hbound
    omega
  refine ⟨heven, ?_⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  by_cases h : p = 2
  · exact ⟨q, hq, fun hq2 => hpq (h.trans hq2.symm)⟩
  · exact ⟨p, hp, h⟩
