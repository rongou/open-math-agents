import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1

-- Replaces the current merged proof by @weed1231 with a new, shorter argument. AI-assisted (Claude Code).

-- Shorter proof (AI-assisted). Route: 2^v + 1 divides the unitary-divisor product prod (1 + p^e) = 2n (Finset.dvd_prod_of_mem at p = 2) and is coprime to 2^(v+1). The v > 0 step via small_two_exponent follows the merged proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1.H1 by @william-dk.

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  rw [← Nat.factorization_def n Nat.prime_two]
  have ha : 0 < n.factorization 2 := by
    by_contra h
    rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> norm_num [Nat.factorization_eq_zero_iff] at h
  refine ⟨ha, (Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hs, add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').2 ha, h0.ne'⟩)
