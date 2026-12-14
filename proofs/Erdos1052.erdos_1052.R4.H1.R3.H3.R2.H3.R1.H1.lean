import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1.H1 := by
  intro n p hn hp hexp heven
  have hd : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  have hhalf : p + 1 = 2 * ((p + 1) / 2) := by omega
  rw [hhalf, Nat.mul_assoc] at hk
  omega
