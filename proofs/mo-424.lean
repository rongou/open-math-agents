import OMAStatements.S_mo_424

open OMA.S_mo_424

theorem OMA.solution : type_of% @OMA.S_mo_424.main := by
  intro G _ _ _ _ _ _ X _ _ _ _ _
  have hX : Finite X := by
    rcases isEmpty_or_nonempty X with h | h
    · infer_instance
    · obtain ⟨x⟩ := h
      have hr : Set.range (fun g : G => g • x) = Set.univ := by
        ext y
        simp only [Set.mem_range, Set.mem_univ, iff_true]
        exact MulAction.exists_smul_eq G x y
      have hc : IsCompact (Set.univ : Set X) := by
        rw [← hr]
        exact isCompact_range (continuous_id.smul continuous_const)
      exact Set.finite_univ_iff.mp hc.finite_of_discrete
  exact ⟨hX, fun g a => Set.toFinite _⟩
