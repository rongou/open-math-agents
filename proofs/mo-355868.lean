import OMAStatements.S_mo_355868

open OMA.S_mo_355868

theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ?_, ?_, ?_⟩
  · unfold twoSegments incident
    decide
  · unfold twoSegments incident
    decide
  · rintro ⟨ve, ee, -⟩
    have h := Fintype.card_congr ve
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact absurd h (by decide)
