import OMAStatements.S_mo_381130

open OMA.S_mo_381130

theorem OMA.solution : type_of% @OMA.S_mo_381130.main := by
  intro G M _ _ _ _ _ _ _ _ _ _
  have h : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact ⟨inferInstance, h.locallyCompactSpace, inferInstance, h⟩
