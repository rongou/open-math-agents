import OMAStatements.S_mo_44517

theorem OMA.solution : type_of% @OMA.S_mo_44517.main := by
  rintro a ⟨z, r⟩ ⟨f, h⟩
  have one x : a 1 x = x := by simpa [Finset.sum_range_succ, z] using r 0 x
  have e : f 2 1 = 3 := by simpa [Finset.sum_range_succ, z, one] using h 1 2 1 (by decide)
  have eq := h 2 2 1 (by decide)
  norm_num [e, Finset.sum_range_succ, Nat.choose, z, one, r 1] at eq
