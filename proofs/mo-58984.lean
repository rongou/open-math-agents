import OMAStatements.S_mo_58984

open OMA.S_mo_58984

theorem OMA.solution : type_of% @OMA.S_mo_58984.main := by
  intro K Γ₀ _ _ v
  refine ⟨?_, ?_⟩
  · intro x y
    constructor
    · intro h
      by_cases hx : x = 0
      · subst hx
        have : y = 0 := by simpa using h
        exact ⟨0, by simp, by simp [this]⟩
      · refine ⟨y / x, ?_, ?_⟩
        · have hpos : 0 < v x := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hx)
          rw [map_div₀, div_le_one₀ hpos]
          exact h
        · field_simp
    · rintro ⟨z, hz, rfl⟩
      rw [map_mul]
      calc v x * v z ≤ v x * 1 := by gcongr
        _ = v x := mul_one _
  · rintro ⟨x, y⟩ h
    simp only [Set.mem_setOf_eq] at h ⊢
    rcases lt_trichotomy (v x) (v y) with hlt | heq | hgt
    · have h1 : v (x + y) = v y := Valuation.map_add_eq_of_lt_right v hlt
      rw [h, map_one] at h1
      right; right
      exact ⟨h1.symm, le_of_lt (h1 ▸ hlt)⟩
    · left
      refine ⟨heq, ?_⟩
      have h2 := Valuation.map_add v x y
      rw [h, map_one, ← heq, max_self] at h2
      exact h2
    · have h1 : v (x + y) = v x := Valuation.map_add_eq_of_lt_left v hgt
      rw [h, map_one] at h1
      right; left
      exact ⟨h1.symm, le_of_lt (h1 ▸ hgt)⟩
