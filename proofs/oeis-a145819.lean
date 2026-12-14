import OMAStatements.S_oeis_a145819

open OMA.S_oeis_a145819

theorem OMA.solution : type_of% @OMA.S_oeis_a145819.main := by
  intro S hpos _ _
  refine ⟨0, ⟨0, by rfl⟩, ?_⟩
  rintro ⟨s, hs, t, ht, hsum⟩
  have hh := hpos s hs
  omega
