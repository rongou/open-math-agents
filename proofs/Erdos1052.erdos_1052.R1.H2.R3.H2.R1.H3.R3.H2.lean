import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R3
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- Each odd prime p of n makes 1 + p^e even, so 2 to the number of odd primes divides the product, which is 2 n; comparing 2-adic valuations gives the bound.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H2 := by
  intro n hn h
  have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => even_iff_two_dvd.1 (odd_one.add_odd
      ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).1 this
  rw [Nat.factorization_mul (by omega : 2 ≠ 0) (by omega : n ≠ 0)] at h2
  simp [Nat.prime_two.factorization_self] at h2
  omega
