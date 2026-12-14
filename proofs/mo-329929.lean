import OMAStatements.S_mo_329929

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun z _ => (M + 1) * z, by simp, fun x y => ⟨?_, hasDerivAt_const y _, by ring⟩, ?_⟩
  · simpa using (hasDerivAt_id' x).const_mul (M + 1)
  · simp
    rw [abs_of_pos (by linarith)]
    linarith
