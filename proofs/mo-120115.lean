import OMAStatements.S_mo_120115
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  refine ⟨by simp, ?_⟩
  have h := integral_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) (c := 1) one_pos
  have : (fun t : ℝ => 1 / t^2) = fun t => t ^ (-2:ℝ) := by
    funext t; rw [Real.rpow_neg_ofNat]; simp
  rw [this, h]; norm_num
