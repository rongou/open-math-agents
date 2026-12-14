import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1.H1 := by
  classical
  intro P D
  apply (Set.finite_Iic (∏ p ∈ P, (p + 1) ^ D)).subset
  rintro b ⟨hb, hP, hD⟩
  change b ≤ _
  calc
    b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      Nat.prod_primeFactors_pow_factorization hb.ne'
    _ ≤ ∏ p ∈ b.primeFactors, (p + 1) ^ D := by
      apply Finset.prod_le_prod
      · intros
        exact Nat.zero_le _
      · intro p hp
        have prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
        have h := Finset.card_le_card (Nat.divisors_subset_of_dvd hb.ne' hdvd)
        rw [Nat.divisors_prime_pow prime, Finset.card_map, Finset.card_range] at h
        exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hP
      (by intros; exact Nat.zero_le _) (by intros; exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _))
