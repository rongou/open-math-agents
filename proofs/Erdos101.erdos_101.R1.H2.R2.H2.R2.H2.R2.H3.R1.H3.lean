import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1_H3

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H3
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  have h := hS p hp
  ext i
  fin_cases i <;> simp [EuclideanSpace.single_apply] <;> linarith

end ODStep_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H3 := ODStep_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1_H3.leaf
