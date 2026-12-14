import OMAStatements.S_mo_355607

open OMA.S_mo_355607

theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f r s hr hs
    constructor
    · rintro rfl
      exact hs
    · intro h
      apply le_antisymm
      · obtain ⟨y, hy⟩ := hs.1
        obtain ⟨x, hx⟩ := h.2 y
        exact hx.trans (hy x)
      · obtain ⟨y, hy⟩ := h.1
        obtain ⟨x, hx⟩ := hs.2 y
        exact hx.trans (hy x)
  · intro X Y f e r h hr
    obtain ⟨x, hx⟩ := hr.1
    constructor
    · refine ⟨e x, fun z => ?_⟩
      change f z (e x) ≤ r
      rw [h z (e x), e.symm_apply_apply]
      exact hx (e z)
    · intro y
      obtain ⟨v, hv⟩ := hr.2 (e.symm y)
      refine ⟨e.symm v, ?_⟩
      change r ≤ f (e.symm v) y
      rw [h (e.symm v) y, e.apply_symm_apply]
      exact hv
  · refine ⟨fun p => Real.cos p.1, Real.contDiff_cos.comp contDiff_fst, ?_, ?_⟩
    · constructor
      · refine ⟨Real.pi, fun y => ?_⟩
        exact le_of_eq Real.cos_pi
      · intro x
        exact ⟨0, Real.neg_one_le_cos x⟩
    · constructor
      · exact ⟨0, fun x => Real.cos_le_one x⟩
      · intro y
        exact ⟨0, le_of_eq Real.cos_zero.symm⟩
