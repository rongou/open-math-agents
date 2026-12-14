import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R2.H3.R2.H1: the union of three pairwise disjoint
-- finsets has the sum of their cardinalities (two applications of card_union_of_disjoint).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A B C hab hac hbc
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hac, hbc⟩),
    Finset.card_union_of_disjoint hab]
