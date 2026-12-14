import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[1, 1], fun p hp => ⟨p 1, ?_⟩⟩
  have := h p hp
  ext i
  fin_cases i
  · simp; linarith
  · simp
