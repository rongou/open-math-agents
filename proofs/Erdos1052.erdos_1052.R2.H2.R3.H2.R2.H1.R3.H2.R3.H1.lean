import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- For p = 2 mod 3 and odd e, p + 1 divides p^e + 1 and 3 divides p + 1, so 3 to the number of such p divides the product; comparing 3-adic valuations gives the bound.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H1 := by
  intro P e
  refine (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).1 ?_
  rw [← Finset.prod_const]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ P))
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
  simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (h2.nat_add_dvd_pow_add_pow p 1)
