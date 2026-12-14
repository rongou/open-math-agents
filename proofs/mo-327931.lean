import OMAStatements.S_mo_327931

open OMA.S_mo_327931

theorem OMA.solution : type_of% @OMA.S_mo_327931.main := by
  refine ⟨fun J _ _ => inferInstance, ?_⟩
  rw [ModuleCat.isZero_of_iff_subsingleton]
  intro h
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
