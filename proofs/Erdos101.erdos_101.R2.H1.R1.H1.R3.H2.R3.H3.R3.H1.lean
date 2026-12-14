import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3.H1 := by
  intro S _ A hA
  classical
  rw [Nat.mul_comm]
  refine Finset.sum_const_nat fun L hL => ?_
  rw [← (hA L hL).2, ← Set.ncard_coe_finset]
  congr
  ext
  simp [and_comm]
