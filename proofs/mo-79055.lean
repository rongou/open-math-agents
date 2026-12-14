import OMAStatements.S_mo_79055

theorem OMA.solution : type_of% @OMA.S_mo_79055.main := by
  intro F _ h2 hiso a ha c hc
  by_cases hI : ∃ x y : F, ¬ (x = 0 ∧ y = 0) ∧ x ^ 2 + a * y ^ 2 = 0
  · obtain ⟨x, y, hne, h⟩ := hI
    have hy : y ≠ 0 := by
      rintro rfl
      exact hne ⟨by simpa using h, rfl⟩
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp (by simpa using h)).resolve_left ha))
    refine ⟨(c + 1) / 2, (c - 1) * y / (2 * x), ?_⟩
    field_simp
    linear_combination (c - 1) ^ 2 * h
  · obtain ⟨x, y, z, w, hne, h⟩ := hiso a (-c) ha (neg_ne_zero.mpr hc)
    have hn : z ^ 2 + a * w ^ 2 ≠ 0 := fun h0 => by
      by_cases hzw : z = 0 ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := hzw
        exact hI ⟨x, y, fun hxy0 => hne ⟨hxy0.1, hxy0.2, rfl, rfl⟩, by simpa using h⟩
      · exact hI ⟨z, w, hzw, h0⟩
    refine ⟨(x * z + a * y * w) / (z ^ 2 + a * w ^ 2),
      (y * z - x * w) / (z ^ 2 + a * w ^ 2), ?_⟩
    field_simp
    linear_combination (z ^ 2 + a * w ^ 2) * h

