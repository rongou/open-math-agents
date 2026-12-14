import OMAStatements.S_mo_472437

open OMA.S_mo_472437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  have hp : IsPreference (inferInstance : PartialOrder (Fin 0))
      (fun _ _ => (0 : ℝ)) := by
    simp [IsPreference]
  obtain ⟨c, hc, ha⟩ := h 0 inferInstance (fun _ _ => 0) hp
  have hh := ha (fun _ => 0)
  have hz : c ≤ 0 := by simpa [loss] using hh
  exact (not_le_of_gt hc) hz
