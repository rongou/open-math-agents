import OMAStatements.S_mo_464446

open OMA.S_mo_464446

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464446.main) := by
  intro h
  obtain ⟨_, left⟩ := h 2 2 Neg.neg neg_injective.injOn
  -- The opposite constant vectors and the zero input have the same image.
  have e := @left.injective _ _ _ _ ![1/4, -1/4] 0 (by
    funext i k
    fin_cases i <;> norm_num [message, Finset.sum_erase_eq_sub, Fin.sum_univ_two])
  -- Injectivity would equate the first coordinate, 1/4, with zero.
  simpa using congr($e 0 0)
