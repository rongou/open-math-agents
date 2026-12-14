import OMAStatements.S_mo_68352

-- Forward: choose preimages of the coordinates of i; pi of them composed with f is i by funext (pi_proj_comp is rfl).
-- Backward: embed X into the product over all maps X to M by pi id; each map g extends as proj g.
theorem OMA.solution : type_of% @OMA.S_mo_68352.main := fun _ _ _ _ _ =>
  ⟨fun h X _ _ _ _ _ _ hf => let ⟨_, i, p, hp⟩ := h X
    ⟨p ∘ₗ .pi fun j => (hf (.proj j ∘ₗ i)).choose, hp ▸ congrArg (p ∘ₗ .pi ·) (funext fun _ => (hf _).choose_spec)⟩,
   fun h X _ _ => ⟨_, _, h X _ (.pi id) (⟨.proj ·, rfl⟩)⟩⟩
