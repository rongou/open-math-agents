import OMAStatements.S_mo_409999

open OMA.S_mo_409999

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_409999.main := by
  intro k _ C _ _ _ G hG hgen hscal χ hχ
  refine ⟨G, hG, fun z => ?_⟩
  obtain ⟨a, ha⟩ := hscal (z.app G)
  have hz : z = scalar a := by
    ext Y
    apply hgen
    intro (h : G ⟶ Y)
    have hn : h ≫ z.app Y = z.app G ≫ h := z.naturality h
    rw [hn, ha]
    simp [scalar]
  rw [ha, hz, hχ]
