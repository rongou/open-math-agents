import OMAStatements.S_mo_61946

theorem OMA.solution : type_of% @OMA.S_mo_61946.main := by
  intro x a b hx ha hb
  have hs0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have ht0 : 0 ≤ b ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hb.le _
  have ht3 : (b ^ ((1 : ℝ) / 3)) ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hu0 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
  have hu3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  generalize Real.sqrt a = s at hs0 hs2 ⊢
  generalize b ^ ((1 : ℝ) / 3) = t at ht0 ht3 ⊢
  generalize (2 : ℝ) ^ ((1 : ℝ) / 3) = u at hu0 hu3 ⊢
  have hv0 : 0 < 1 / x := by positivity
  have hv : x * (1 / x) = 1 := by field_simp
  generalize 1 / x = v at hv0 hv ⊢
  have hA : 2 * s ≤ v + (a + b) * x := by
    have e : v + a * x - 2 * s = v * (1 - s * x) ^ 2 := by
      linear_combination (2 * s - s ^ 2 * x) * hv - x * hs2
    have : 0 ≤ v * (1 - s * x) ^ 2 := by positivity
    nlinarith
  have hB : 3 * u / 2 * t ≤ v + (a + b) * x ^ 2 := by
    have e : v + b * x ^ 2 - 3 * u / 2 * t = v * (u * t * x - 1) ^ 2 * (u * t * x + 2) / 2 := by
      linear_combination (3 / 2 * u * t - 1 / 2 * u ^ 3 * t ^ 3 * x ^ 2) * hv -
        1 / 2 * x ^ 2 * t ^ 3 * hu3 - x ^ 2 * ht3
    have hy : 0 ≤ u * t * x := mul_nonneg (mul_nonneg hu0 ht0) hx.le
    have : 0 ≤ v * (u * t * x - 1) ^ 2 * (u * t * x + 2) / 2 := by
      have := mul_nonneg (mul_nonneg hv0.le (sq_nonneg (u * t * x - 1))) (by linarith : 0 ≤ u * t * x + 2)
      linarith
    nlinarith
  have hab : 0 < a + b := by linarith
  have key : a * (2 * s) + b * (3 * u / 2 * t) ≤ (a + b) * (v + a * x + b * x ^ 2) := by
    nlinarith
  have e : a / (a + b) * (2 * s) + b / (a + b) * (3 * u / 2 * t) =
      (a * (2 * s) + b * (3 * u / 2 * t)) / (a + b) := by
    field_simp
  rw [e, div_le_iff₀ hab]
  linarith
