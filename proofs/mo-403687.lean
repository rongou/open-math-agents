import OMAStatements.S_mo_403687

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  let ex := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let ey := LinearEquiv.toSpanNonzeroSingleton K V y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (ex.symm.trans ey)
  refine ⟨g, ?_⟩
  have h := (hg (ex 1)).symm
  change g (ex 1).val = (ey (ex.symm (ex 1))).val at h
  rw [ex.symm_apply_apply] at h
  simpa [ex,ey] using h
