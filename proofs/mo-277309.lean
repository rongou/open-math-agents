import OMAStatements.S_mo_277309

open OMA.S_mo_277309

theorem OMA.solution : type_of% @OMA.S_mo_277309.main := by
  refine ⟨Bool, {
    Mor := Bool
    src := fun x => x
    tgt := fun x => x
    id := fun x => x
    comp := fun g _ _ => g
    inv := fun g => g
    src_id := fun _ => rfl
    tgt_id := fun _ => rfl
    src_comp := fun _ _ _ => rfl
    tgt_comp := fun _ _ e => e
    comp_id_left := fun _ => rfl
    comp_id_right := fun _ => rfl
    src_inv := fun _ => rfl
    tgt_inv := fun _ => rfl
    comp_inv_left := fun _ => rfl
    comp_inv_right := fun _ => rfl
  }, {
    Fiber := fun _ => PUnit
    Tangent := fun _ => PUnit
    anchor := fun _ x => x
  }, ?_, ?_, ?_⟩
  · intro _ y
    exact ⟨y, rfl⟩
  · refine ⟨fun _ => inferInstance, fun x => ⟨fun a b => ?_⟩, fun _ => inferInstance⟩
    ext
    exact a.2.trans b.2.symm
  · intro h
    rcases h false true with ⟨g, h1, h2⟩
    exact Bool.false_ne_true (h1.symm.trans h2)
