import OMAStatements.S_mo_96420

-- Problem: mo-96420 (statement written in this run, statements/mo-96420.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ENNReal, inferInstance, inferInstance, rfl, zero_ne_one, ?_, ?_, ?_⟩
  · intro S hS
    rcases S.eq_empty_or_nonempty with h | ⟨b, hb⟩
    · simp [h] at hS
    · exact ⟨b, hb, le_top⟩
  · intro a b ha hb
    rcases le_total a b with hab | hba
    · simpa only [inf_of_le_left hab] using ha
    · simpa only [inf_of_le_right hba] using hb
  · intro a S
    exact ⟨ENNReal.add_sInf, ENNReal.mul_sSup⟩
