import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R3.H1 := by
  intro m p hp hpm hm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hpm
  have hk : k ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.mul_div_cancel_left _ hp.pos, padicValNat.mul hp.ne_zero hk, padicValNat_self, add_comm]
