import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3
-- Shorter proof (the first solve keeps its credit). Credit: @neebs12

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H2 := by
  intro n hn h
  have D : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow.one_add.two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  simpa [Nat.factorization_mul two_ne_zero hn.ne', Nat.prime_two.factorization_self, Nat.add_comm]
    using (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 D
