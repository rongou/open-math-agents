import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib
-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H2.R1
-- Credit: @weed1231

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23
  classical
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
