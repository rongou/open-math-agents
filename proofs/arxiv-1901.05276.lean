import OMAStatements.S_arxiv_1901_05276

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_05276.main := by
  intro lam z hlam hz
  have hzn : (2 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hzpos : (0 : ℝ) < ‖z‖ := by linarith
  set w : ℂ := Complex.exp (-z) / z with hw
  have hE : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by
    rw [Complex.norm_exp]; simp
  have he2 : Real.exp (-z.re) ≤ 1 / 7 := by
    have h1 : Real.exp (-z.re) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have h6 : (Real.exp 2)⁻¹ ≤ 1 / 7 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2.le
    linarith [Real.exp_neg 2]
  have hwn : ‖w‖ * ‖z‖ = Real.exp (-z.re) := by
    rw [hw, norm_div, hE]; field_simp
  have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  have hb : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
  have hprod : ‖z * (Complex.exp w - 1)‖ ≤ 2 / 7 := by
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hb hzpos.le]
  have hre : -(2 / 7 : ℝ) ≤ (z * (Complex.exp w - 1)).re := by
    linarith [Complex.abs_re_le_norm (z * (Complex.exp w - 1)), neg_abs_le (z * (Complex.exp w - 1)).re]
  have hf : (OMA.S_arxiv_1901_05276.f lam z).re
      = lam * (z.re + (z * (Complex.exp w - 1)).re) := by
    have : OMA.S_arxiv_1901_05276.f lam z = (lam : ℂ) * (z + z * (Complex.exp w - 1)) := by
      unfold OMA.S_arxiv_1901_05276.f; rw [← hw]; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re]
  rw [hf]
  nlinarith

