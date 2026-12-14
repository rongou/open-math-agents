import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1

/- Updated for the merged statement of H3: every odd prime p of n gives an even factor 1 + p^e, so 2^(#odd primes) divides the product 2n, and #odd primes ≤ v₂(2n) = v₂(n) + 1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H3 := by
  intro n hn h
  have hO : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _))
    obtain ⟨hp2, hpP⟩ := Finset.mem_erase.mp hp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
    exact (odd_one.add_odd ((hp.odd_of_ne_two hp2).pow)).two_dvd
  have h2n : 2 * n ≠ 0 := by omega
  have := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp hO
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at this
  omega
