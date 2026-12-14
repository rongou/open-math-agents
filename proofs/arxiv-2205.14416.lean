import OMAStatements.S_arxiv_2205_14416
import Mathlib

-- Proof against a statement another account has sent (pull request 136540); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_14416.main)`.

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hzw
  have hre_z : ((q : ℂ) + z).re = q + z.re := by simp
  have hre_w : ((q : ℂ) + w).re = q + w.re := by simp
  have hSpos : 0 < ‖(q : ℂ) + z‖ := by
    have := Complex.re_le_norm ((q : ℂ) + z)
    rw [hre_z] at this
    linarith
  have hTpos : 0 < ‖(q : ℂ) + w‖ := by
    have := Complex.re_le_norm ((q : ℂ) + w)
    rw [hre_w] at this
    linarith
  have hqz : q ≤ ‖(q : ℂ) + z‖ := by
    have := Complex.re_le_norm ((q : ℂ) + z)
    rw [hre_z] at this
    linarith
  have hB : ‖(q : ℂ) + w‖ ≤ 2 * ‖(q : ℂ) + z‖ := by
    have h1 : ‖(q : ℂ) + w‖ ≤ ‖(q : ℂ) + z‖ + ‖w - z‖ := by
      have : (q : ℂ) + w = ((q : ℂ) + z) + (w - z) := by ring
      rw [this]
      exact norm_add_le _ _
    rw [norm_sub_rev] at h1
    linarith
  have hxu : z.re - w.re ≤ q := by
    have := Complex.abs_re_le_norm (z - w)
    rw [Complex.sub_re] at this
    have := (abs_le.mp (le_trans this hzw)).2
    linarith
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re, hre_z, hre_w,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  set A := ‖(q : ℂ) + z‖
  set B := ‖(q : ℂ) + w‖
  have hA2 : 0 < A ^ 2 := by positivity
  have hB2p : 0 < B ^ 2 := by positivity
  rw [show 8 * ((q + w.re) / B ^ 2) = (8 * (q + w.re)) / B ^ 2 by ring, div_le_div_iff₀ hA2 hB2p]
  have hB2 : B ^ 2 ≤ 4 * A ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hB2 (by linarith : (0 : ℝ) ≤ q + z.re)]
