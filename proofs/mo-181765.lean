import OMAStatements.S_mo_181765

open OMA.S_mo_181765

theorem OMA.solution : type_of% @OMA.S_mo_181765.main := by
  intro E _ _ L w a ha v
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 := h x hx
    rw [smul_add] at h1
    rw [inv_smul_smul₀ ha]
    exact add_left_cancel h1
  · intro h x hx
    have h1 := h (a • x) ⟨x, hx, rfl⟩
    rw [inv_smul_smul₀ ha] at h1
    rw [h1, smul_add]
