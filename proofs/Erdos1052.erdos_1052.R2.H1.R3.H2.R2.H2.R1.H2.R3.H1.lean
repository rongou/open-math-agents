import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R3

-- Copied from the accepted proof of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro p e
  refine ⟨fun ⟨h1,h2⟩ => ?_,fun h => ?_⟩
  · simpa [add_comm] using (by omega : 3 ∣ p+1).trans (h2.nat_add_dvd_pow_add_pow p 1)
  · have : p^e%3=1 := by
      rcases h with h|⟨h,r,rfl⟩
      · simp [Nat.pow_mod,h]
      · simp [← two_mul,pow_mul,Nat.pow_mod,h]
    omega
