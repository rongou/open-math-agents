import OMAStatements.S_arxiv_1905_11390

open OMA.S_arxiv_1905_11390

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390.main := by
  intro q t γ hq ht hγ
  have hq1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (1 : ℝ) ≤ q := by linarith
  set x : ℝ := (q : ℝ) ^ t with hx
  set y : ℝ := (q : ℝ) ^ (γ * t) with hy
  have hxy : (q : ℝ) ^ (γ * t + t) = y * x := by rw [pow_add]
  have hx2 : (q : ℝ) ^ 2 ≤ x := pow_le_pow_right₀ hq0 ht
  have hx4 : (4 : ℝ) ≤ x := by nlinarith
  have hqx : 2 * (q : ℝ) ≤ x := by nlinarith
  have hy3 : x ^ 3 ≤ y := by
    rw [hy, mul_comm, pow_mul, hx]
    exact pow_le_pow_right₀ (by linarith) hγ
  rw [hxy]
  intro h
  set a : ℝ := x - q - 1 with ha
  have ha0 : 0 < a := by linarith
  have hax : a < x := by linarith
  have hx3 : 4 * x ^ 2 ≤ x ^ 3 := by nlinarith
  have hy0 : 0 < y := by nlinarith
  have e : (y + x - q - 1) = y + a := by ring
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left hy3 hy0.le, mul_pos ha0 hy0, mul_pos ha0 ha0,
    mul_le_mul_of_nonneg_right hx3 hy0.le, mul_pos (show (0:ℝ) < x by linarith) hy0]
