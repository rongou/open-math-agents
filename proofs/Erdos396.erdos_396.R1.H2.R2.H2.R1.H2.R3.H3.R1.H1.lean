import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro p m hp hm h
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_mul hp.ne_zero (by rintro rfl; simp_all)]
  simp [hp.factorization_self]
  omega
