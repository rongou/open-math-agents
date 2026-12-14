import OMAStatements.S_wp_eden_s_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_eden_s_conjecture.main) := fun h => by
  obtain ⟨x, hx, _⟩ := h 1 (fun _ => 0) (fun _ x => x) ∅ contDiff_const (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => hasDerivAt_const _ _) ⟨isCompact_empty,
      fun _ _ => Set.image_empty _, fun _ _ _ hε => ⟨0, fun _ _ _ _ => by simpa using hε⟩⟩
  exact hx
