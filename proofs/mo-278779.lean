import OMAStatements.S_mo_278779

open OMA.S_mo_278779

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  refine ⟨fun E _ _ x y a h => h a, fun a ha => ⟨((1 : ℝ), (0 : ℝ)), (1 / a, 2 / a), ?_, ?_⟩⟩
  · have h1 : ((1 : ℝ), (0 : ℝ)) - a • ((1 / a, 2 / a) : ℝ × ℝ) = ((0 : ℝ), (-2 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    have h2 : ((1 : ℝ), (0 : ℝ)) + a • ((1 / a, 2 / a) : ℝ × ℝ) = ((2 : ℝ), (2 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    rw [h1, h2, Prod.norm_def, Prod.norm_def]
    norm_num
  · intro h
    have h3 := h (a / 2)
    have h1 : ((1 : ℝ), (0 : ℝ)) - (a / 2) • ((1 / a, 2 / a) : ℝ × ℝ) = ((1 / 2 : ℝ), (-1 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    have h2 : ((1 : ℝ), (0 : ℝ)) + (a / 2) • ((1 / a, 2 / a) : ℝ × ℝ) = ((3 / 2 : ℝ), (1 : ℝ)) := by
      ext <;> simp <;> field_simp <;> ring
    rw [h1, h2, Prod.norm_def, Prod.norm_def] at h3
    norm_num at h3
