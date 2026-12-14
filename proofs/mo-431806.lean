import OMAStatements.S_mo_431806

open OMA.S_mo_431806

theorem OMA.solution : type_of% @OMA.S_mo_431806.main := by
  intro S _ f g m _ _ hc hg hx
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, Dense.mono ?_ hx⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨(m : ℤ) * k, ?_⟩
  have h : (g * f) ^ m = f ^ m := by rw [hc.mul_pow, hg, one_mul]
  simp only
  rw [zpow_mul, zpow_natCast, h]
