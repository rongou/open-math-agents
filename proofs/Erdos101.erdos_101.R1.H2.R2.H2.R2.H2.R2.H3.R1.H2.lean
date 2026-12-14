import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1
-- Credit: @dogaozden

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H2
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 1 c, EuclideanSpace.single 0 1, fun p hp => ⟨p 0, ?_⟩⟩
  have h := hS p hp
  ext i
  fin_cases i <;> simp [EuclideanSpace.single_apply, h] <;> linarith
