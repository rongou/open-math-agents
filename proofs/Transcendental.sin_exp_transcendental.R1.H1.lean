import OMAReductions.R_Transcendental_sin_exp_transcendental_R1
import Mathlib

/-! Step `Transcendental.sin_exp_transcendental.R1.H1`: `0 < e < 2.72 < 3 < π`. -/

theorem OMA.solution : OMA.R_Transcendental_sin_exp_transcendental_R1.H1 := by
  refine ⟨Real.exp_pos 1, ?_⟩
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.pi_gt_three
  norm_num at h1
  linarith
