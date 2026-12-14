import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3_H4_R1

/-! Pair-counting bound for Erdős Problem 101 `R1.H2.R3.H2.R1.H2.R2.H1`. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3_H4_R1.H2 := by
  intro S A hA
  have h := OMA.R_Erdos101_erdos_101_R1.pair_bound hA
  simpa [Nat.mul_sub_left_distrib, mul_one] using h
