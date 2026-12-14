import OMAStatements.S_mo_224312

open OMA.S_mo_224312

theorem OMA.solution : type_of% @OMA.S_mo_224312.main := by
  intro C _ Ω _ hsup N repr repr_natural
  let n : InternalNucleus Ω Ω :=
    { op := fun {Y} f q => f ⊔ q
      naturality := fun f g q => hsup g f q
      inflation := fun f q => le_sup_right
      idempotence := fun f q => sup_left_idem f q
      meet := fun f q r => sup_inf_left f q r }
  refine ⟨(repr Ω).symm n, ?_⟩
  intro X Y p f q
  rw [repr_natural, Equiv.apply_symm_apply]
  rfl
