import OMAStatements.S_mo_431352

open OMA.S_mo_431352 in
theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB hBi
  constructor
  · rintro ⟨A, hBA, hAs, hAi, hAsp⟩
    have hdj : Disjoint B (A \ B) := Set.disjoint_sdiff_right
    have hu : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
    have key := (linearIndepOn_id_union_iff (R := R) hdj).1 (by rw [hu]; exact hAi)
    refine ⟨Submodule.span R (A \ B), A \ B, ?_, ?_, key.2.1, rfl⟩
    · refine ⟨key.2.2, ?_⟩
      rw [codisjoint_iff, ← Submodule.span_union, hu, hAsp]
    · intro g x hx
      refine ⟨hAs g x hx.1, fun h => hx.2 ?_⟩
      have := hB g⁻¹ _ h
      simpa [← Module.End.mul_apply, ← map_mul] using this
  · rintro ⟨N, C, hc, hCs, hCi, hCsp⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · intro g x hx
      rcases hx with hx | hx
      · exact Or.inl (hB g x hx)
      · exact Or.inr (hCs g x hx)
    · exact hBi.id_union hCi (hCsp ▸ hc.1)
    · rw [Submodule.span_union, hCsp]
      exact hc.2.eq_top
