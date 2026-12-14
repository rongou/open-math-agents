import OMAStatements.S_mo_178008

theorem OMA.solution : type_of% @OMA.S_mo_178008.main := by
  intro s hs h
  exact riemannZeta_ne_zero_of_one_le_re hs.le (Complex.ext_iff.mpr (by simpa using h))
