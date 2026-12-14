import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
