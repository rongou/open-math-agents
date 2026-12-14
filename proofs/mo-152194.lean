import OMAStatements.S_mo_152194

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, ?_⟩
  · rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg a) (by exact_mod_cast Int.one_le_abs hk)
  · simp [div_right_comm, abs_ne_zero.mpr ha]
