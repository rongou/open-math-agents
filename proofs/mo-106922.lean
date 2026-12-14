import OMAStatements.S_mo_106922

open OMA.S_mo_106922

theorem OMA.solution : type_of% @OMA.S_mo_106922.main := by
  refine ⟨fun _ => 1, contDiff_const, ?_, ?_⟩
  · intro U _ a b s _ _ _ x _
    simp only [connection]
    ring
  · rintro p ⟨U, _, hp, s, _, hs, h⟩
    have := h (fun _ => 1) contDiffOn_const p hp
    simp only [connection, one_mul] at this
    exact hs p hp this
