import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2.H3 := by
  intro c a hc ha
  dsimp only
  have hpow : (2 : ℕ)^a ≠ 0 := by positivity
  have hc0 := hc.pos.ne'
  have hdiv : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hout : 2 ∉ c.primeFactors := fun h => hdiv (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hpow hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hout, Nat.factorization_mul hpow hc0,
    Nat.prime_two.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hdiv, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hne : 2 ≠ q := fun h => hout (h ▸ hq)
  simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
