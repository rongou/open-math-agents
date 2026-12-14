import OMAStatements.S_mo_391623

open OMA.S_mo_391623

theorem OMA.solution : type_of% @OMA.S_mo_391623.main := by
  intro s b _ _ _ _ _ _ hs
  refine ⟨fun _ θ => θ, 2, fun r _ => ⟨?_, ?_⟩⟩
  · refine ⟨contDiff_id, ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩,
      1, Or.inl rfl, fun θ => ?_⟩
    simp
  · intro θ
    refine ⟨differentiableAt_const θ, ?_, ?_⟩
    · simp [deriv_id'', hs θ]
    · norm_num
