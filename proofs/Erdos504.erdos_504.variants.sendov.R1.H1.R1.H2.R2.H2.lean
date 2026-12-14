import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2

-- Step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H2.
-- Credit: @charlesbreeze

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2.H2 := by
  intro n N hn hN a hTB hNZ hWAR hWAL hedge
  exact OMA.SendovH2R2Support.H2_boundary_branch (by omega) hN a hTB hNZ hWAR hWAL hedge
