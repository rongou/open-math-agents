import OMAStatements.S_mo_405202

theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hFn, hFi⟩ := hF x hx
  obtain ⟨hGn, hGi⟩ := hG x hx
  constructor
  · have hsq : ‖-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x‖ ^ 2 = 1 := by
      rw [hx, one_pow, norm_add_sq_real, norm_smul, norm_smul, norm_neg, norm_one,
          one_mul, hFn, hGn, mul_one, Real.norm_eq_abs, sq_abs,
          inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x)]
  · rw [inner_add_left, inner_smul_left, inner_smul_left, hFi, hGi]
    simp
