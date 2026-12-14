import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2.H1 := by
  intro n m P cop primes divides
  have hd : n ∣ ∏ p ∈ P, p := cop.dvd_of_dvd_mul_left divides
  have hs : Squarefree (∏ p ∈ P, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp) (primes q hq)).2 hpq)
    · exact fun p hp => (primes p hp).prime.squarefree
  have sub : n.primeFactors ⊆ P := by
    simpa [Nat.primeFactors_prod primes] using Nat.primeFactors_mono hd hs.ne_zero
  refine ⟨P \ n.primeFactors, Finset.sdiff_subset, ?_⟩
  rw [sdiff_sdiff_eq_self sub]
  exact (Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)).symm
