import OMAStatements.S_mo_209075
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨fun t => ?_, by simp [m], fun t => by simp [q], by simp [q]; norm_num, ?_⟩
  · exact ((((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add ((hasDerivAt_neg t).exp)).div_const 2).congr_deriv (by simp [m]; ring)
  · have : (fun t => m t - q t) = fun t => Real.exp (-t) / 2 := by funext t; simp only [m, q]; ring
    rw [this]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
