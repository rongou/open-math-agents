import OMAStatements.S_arxiv_2503_06459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  set y := Real.exp (-z) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := by rw [hy]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1y : 0 < 1 - y := by linarith
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1y (by linarith)
  rw [abs_of_neg hlog_neg]
  -- exp z ≥ 1 + z, so y ≤ 1 / (1 + z)
  have hez : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hyz : y * Real.exp z = 1 := by rw [hy, ← Real.exp_add]; simp
  rcases le_or_gt z 1 with hz1 | hz1
  · -- 1 - y ≥ z / 2
    have hy_le : y * (1 + z) ≤ 1 := by nlinarith
    have hkey : z / 2 ≤ 1 - y := by nlinarith
    apply le_max_of_le_right
    have : Real.log (2 / z) = -Real.log (z / 2) := by
      rw [← Real.log_inv, inv_div]
    rw [this, neg_le_neg_iff]
    exact Real.log_le_log (by positivity) hkey
  · -- y ≤ 1/2
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hez1 : Real.exp 1 ≤ Real.exp z := Real.exp_le_exp.mpr hz1.le
    have hyhalf : y ≤ 1 / 2 := by nlinarith
    apply le_max_of_le_left
    have hl := Real.one_sub_inv_le_log_of_pos h1y
    have : (1 - y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1y (by norm_num)]; linarith
    linarith
