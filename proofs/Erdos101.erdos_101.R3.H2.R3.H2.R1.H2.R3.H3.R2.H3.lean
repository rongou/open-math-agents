import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R3.H3.R2
-- Credit: @tomo3141592653
-- H3 := ∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2
