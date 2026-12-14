import OMAStatements.S_mo_282264

open OMA.S_mo_282264

theorem OMA.solution : type_of% @OMA.S_mo_282264.main := by
  intro inner hinner A
  intro R
  have hA : A ∈ ({A, R} : ZFSet) := ZFSet.mem_pair.2 (Or.inl rfl)
  have hR : R ∈ ({A, R} : ZFSet) := ZFSet.mem_pair.2 (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro M
    constructor
    · rintro ⟨hM, hMA, hMR⟩
      exact ⟨hM, (hinner M hM).2 hMA hMR⟩
    · rintro ⟨hM, hP⟩
      exact ⟨hM, (hinner M hM).1 hA hP, (hinner M hM).1 hR hP⟩
  · intro L
    constructor
    · rintro ⟨hL, hLA, hLR, hmin⟩
      refine ⟨hL, (hinner L hL).2 hLA hLR, ?_⟩
      intro M hM hP x hx
      exact hmin M hM ((hinner M hM).1 hA hP) ((hinner M hM).1 hR hP) x hx
    · rintro ⟨hL, hP, hmin⟩
      refine ⟨hL, (hinner L hL).1 hA hP, (hinner L hL).1 hR hP, ?_⟩
      intro M hM hMA hMR x hx
      exact hmin M hM ((hinner M hM).2 hMA hMR) x hx
  · intro hsub M
    have hU : A ∪ R = R := by
      ext z
      rw [ZFSet.mem_union]
      constructor
      · rintro (h | h)
        · exact hsub h
        · exact h
      · intro h
        exact Or.inr h
    rw [hU]
