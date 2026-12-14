import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R3

-- Adapted from the accepted proof of Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R3.H2 := by
  intro P e
  refine (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).1 ?_
  rw [← Finset.prod_const]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ P))
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
  simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (h2.nat_add_dvd_pow_add_pow p 1)
