import OMAStatements.S_mo_142818

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨11/2, 6, by norm_num, by norm_num, ?_⟩
  rintro x ⟨h1, h2⟩ ⟨s, hs, hs2⟩
  nlinarith [sq_nonneg s, mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2), mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (by linarith : (0:ℝ) < x)]
