import OMAStatements.S_mo_346450

open OMA.S_mo_346450

theorem OMA.solution : type_of% @OMA.S_mo_346450.main := by
  unfold RKxx RKrg RKYY leastSize
  constructor
  · apply sInf_le_sInf
    rintro k ⟨n, rfl, hn⟩
    refine ⟨n, rfl, ?_⟩
    intro G
    rcases hn G with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · apply sInf_le_sInf
    rintro k ⟨n, rfl, hn⟩
    refine ⟨n, rfl, ?_⟩
    intro G
    rcases hn G with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
