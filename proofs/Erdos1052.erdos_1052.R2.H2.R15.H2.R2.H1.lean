import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2.H1 := by
  classical
  intro P T
  refine ⟨∏ p ∈ Finset.Icc 1 P, p ^ T, ?_⟩
  intro k hk hcount hsupport
  calc
    k = ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
      Nat.prod_primeFactors_pow_factorization hk.ne'
    _ ≤ ∏ p ∈ k.primeFactors, p ^ T := by
      apply Finset.prod_le_prod (by intros; omega)
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have hdiv : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
      have h := (Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' hdiv)).trans hcount
      rw [Nat.divisors_prime_pow prime, Finset.card_map, Finset.card_range] at h
      exact Nat.pow_le_pow_right prime.pos (by omega)
    _ ≤ ∏ p ∈ Finset.Icc 1 P, p ^ T := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro p hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hsupport p hp⟩
      · intros
        omega
      · intro p hp _
        exact Nat.one_le_pow _ _ (Finset.mem_Icc.mp hp).1
