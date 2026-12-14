import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H1 := by
  intro p e
  refine ⟨fun ⟨h1,h2⟩ => ?_,fun h => ?_⟩
  · simpa [add_comm] using (by omega : 3 ∣ p+1).trans (h2.nat_add_dvd_pow_add_pow p 1)
  · have : p^e%3=1 := by
      rcases h with h|⟨h,r,rfl⟩
      · simp [Nat.pow_mod,h]
      · simp [← two_mul,pow_mul,Nat.pow_mod,h]
    omega
