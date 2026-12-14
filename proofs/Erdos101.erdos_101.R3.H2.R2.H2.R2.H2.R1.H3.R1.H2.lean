import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R1.H3.R1
-- Credit: @dogaozden

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1.H2
  intro c S hS
  rcases S.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · rw [h]
    exact collinear_empty ℝ _
  · rw [collinear_iff_of_mem hp₀]
    refine ⟨EuclideanSpace.single 0 1, fun p hp => ⟨p 0 - p₀ 0, ?_⟩⟩
    ext i
    fin_cases i
    · simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply, hS p hp, hS p₀ hp₀]
