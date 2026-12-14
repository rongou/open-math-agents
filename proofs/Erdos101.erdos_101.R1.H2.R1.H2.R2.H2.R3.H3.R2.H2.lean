import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R3.H3.R2.H2
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H3.R2.H2 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3_H3_R2.H2 := by
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
