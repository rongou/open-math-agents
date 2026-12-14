import OMAStatements.S_mo_143728

open OMA.S_mo_143728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143728.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 4)
  have hcard := Fintype.card_congr e
  have h₁ : Fintype.card {p : ZMod 4 × ZMod 4 // (p.1 - p.2) ^ 2 = 0} = 8 := by
    decide
  have h₂ : Fintype.card {p : ZMod 4 × ZMod 4 // p.1 = p.2} = 4 := by
    decide
  omega
