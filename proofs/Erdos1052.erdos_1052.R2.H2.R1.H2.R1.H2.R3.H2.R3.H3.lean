import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R3
/-! Shorter proof of this step, refiled from the closed amarkowski999 batches. -/

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R3
-- Credit: @smol-hu
-- Each odd prime p of n gives an even factor 1 + p ^ e, so 2 ^ (number of odd primes) divides
-- the product, which equals 2 * n; comparing powers of two gives the bound.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R3.H3 := by
  intro n hn h
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
    obtain ⟨h2, hp⟩ := Finset.mem_erase.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two h2).pow
    exact (Odd.add_odd odd_one this).two_dvd
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 h1
  rwa [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at h2
