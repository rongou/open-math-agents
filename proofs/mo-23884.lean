import OMAStatements.S_mo_23884

open OMA.S_mo_23884

theorem OMA.solution : type_of% @OMA.S_mo_23884.main := by
  intro P L _ _ W F hF
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply sInf_le_sInf
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, Relation.ReflTransGen.trans hxy hw, rfl⟩
  · intro x
    apply sInf_le
    exact ⟨x, Relation.ReflTransGen.refl, rfl⟩
  · intro G hG hW hGF x
    apply le_sInf
    rintro z ⟨y, hy, rfl⟩
    have key : G x ≤ G y := by
      induction hy with
      | refl => exact le_rfl
      | tail _ hs ih =>
        rcases hs with h | h
        · exact ih.trans (hG h)
        · exact ih.trans (hW _ _ h).ge
    exact key.trans (hGF y)
