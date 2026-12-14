import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R3

-- Replaces the current merged proof by @parker-spec with a new, shorter argument. AI-assisted (Claude Code).

-- Shorter proof (AI-assisted). New argument: weight each odd prime factor p by 2^(1 + [e_p = 1 and p % 4 = 3]); this divides 1 + p^e_p, so 2^(sum) divides prod (1 + p^e) = 2n and, coprime to the odd part, 2^(v+1); this extends the weight-1 counting in card_odd_primeFactors_le of the R1 reduction. Uses the unitary-divisor product lemmas of the R2 reduction.

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R3.H3 := by
  intro n hn
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  have hd := (Finset.prod_dvd_prod_of_dvd (fun p => 2 ^ (1 + if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0)) (fun p => 1 + p ^ n.factorization p) fun p hp => by
    have := ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).eq_two_or_odd).resolve_left (Finset.ne_of_mem_erase hp)
    have : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, this]; simp
    split_ifs with h <;> simp_all <;> omega).trans (Finset.prod_dvd_prod_of_subset (n.primeFactors.erase 2) _ _ (Finset.erase_subset 2 _))
  rw [hs, Finset.prod_pow_eq_pow_sum, show 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) by rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]] at hd
  have := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ((Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two h0.ne')).dvd_of_dvd_mul_right hd)
  rw [show n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3) = (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3) by ext; simp [and_assoc, and_left_comm]]
  simp [Finset.sum_add_distrib, Finset.sum_boole] at this; omega
