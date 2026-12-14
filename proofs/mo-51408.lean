import OMAStatements.S_mo_51408

open OMA.S_mo_51408

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51408.main) := by
  intro h
  obtain ⟨p, hnn, -, -, h0, -⟩ := h (-1) 0
  have h1 := hnn 0 ⟨le_refl _, zero_le_one⟩
  rw [h0] at h1
  linarith
