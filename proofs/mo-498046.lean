import OMAStatements.S_mo_498046

open OMA.S_mo_498046

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  have hr1 : 1 + r ≠ 0 := by
    intro h
    have : r = -1 := by linear_combination h
    subst this
    ring_nf at hr
    norm_num at hr
  have key : (s - r) * ((1 + r) * s + 1) * (r * s + 1 + r) = 0 := by
    linear_combination r * (1 + r) * hs - s * (s + 1) * hr
  have hmem : r ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) :=
    IntermediateField.mem_adjoin_simple_self ℚ r
  have h1 : (1 : ℂ) ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) :=
    IntermediateField.one_mem _
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · have : s = r := by linear_combination h
      rw [this]; exact hmem
    · have : s = -1 / (1 + r) := by
        field_simp
        linear_combination h
      rw [this]
      exact IntermediateField.div_mem _ (IntermediateField.neg_mem _ h1)
        (IntermediateField.add_mem _ h1 hmem)
  · have : s = -(1 + r) / r := by
      field_simp
      linear_combination h
    rw [this]
    exact IntermediateField.div_mem _ (IntermediateField.neg_mem _
      (IntermediateField.add_mem _ h1 hmem)) hmem
