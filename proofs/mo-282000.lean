import OMAStatements.S_mo_282000

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      simp only [zero_mul] at h
      rcases mul_eq_zero.mp h.symm with rfl | rfl
      · exact ⟨0, 1, c, d, by ring, by ring, by ring, by ring⟩
      · exact ⟨b, d, 0, 1, by ring, by ring, by ring, by ring⟩
    · refine ⟨a, c, 1, b / a, by ring, ?_, by ring, ?_⟩
      · field_simp [ha]
      · field_simp [ha]
        linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
