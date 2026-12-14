import OMAStatements.S_mo_123093

theorem OMA.solution : type_of% @OMA.S_mo_123093.main := by
  intro E _ _ _ S
  refine ⟨{
    toFun := fun p => (p.1.1, ⟨p.1.2 - p.1.1, p.2⟩)
    invFun := fun q => ⟨(q.1, q.1 + q.2.1), by simpa [add_sub_cancel_left] using q.2.2⟩
    left_inv := fun p => by
      ext
      · rfl
      · simp
    right_inv := fun q => by
      ext
      · rfl
      · simp
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_fst.comp continuous_subtype_val
      · refine Continuous.subtype_mk ?_ _
        exact (continuous_snd.comp continuous_subtype_val).sub
          (continuous_fst.comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk continuous_fst ?_
      exact continuous_fst.add (continuous_subtype_val.comp continuous_snd)
  }⟩
