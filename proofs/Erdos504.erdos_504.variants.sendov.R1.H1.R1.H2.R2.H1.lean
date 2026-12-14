import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2

-- Step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H1.
-- Credit: @charlesbreeze

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2.H1 := by
  intro n N hn hCase a hTB hNZ hWAR hWAL
  rcases hCase with hn4 | hn5
  · subst n
    have h := OMA.SendovH2R2Support.tb_bound_n4_usable a hTB hNZ hWAR hWAL
    norm_num at h ⊢
    exact h
  · subst n
    have h := OMA.SendovH2R2Support.tb_bound_n5_usable a hTB hNZ hWAR hWAL
    norm_num at h ⊢
    exact h
