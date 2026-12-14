import OMAStatements.S_mo_278893

open OMA.S_mo_278893

theorem OMA.solution : type_of% @OMA.S_mo_278893.main := by
  refine ⟨fun x y => |x - y|, fun x y => min |x - y| 1, fun x => x / 2,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨⟨ε, hε, fun x y h => lt_of_le_of_lt (min_le_left _ _) h⟩, ?_⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun x y h => ?_⟩
    simp only at h ⊢
    by_cases h1 : |x - y| ≤ 1
    · rw [min_eq_left h1] at h
      exact lt_of_lt_of_le h (min_le_left _ _)
    · push_neg at h1
      rw [min_eq_right h1.le] at h
      exact absurd (lt_of_lt_of_le h (min_le_right _ _)) (lt_irrefl _)
  · intro x y
    simp only
    rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul]
    norm_num
  · rintro ⟨c, _, hc1, h⟩
    have := h 2 0
    norm_num at this
    linarith
