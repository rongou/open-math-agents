import OMAStatements.S_mo_263291

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_263291.main := by
  intro R _ M _ E _ _ act act_id act_comp
  constructor
  · intro hbr
    refine ⟨fun {x y} f =>
      { toFun := act f
        invFun := (act f).symm
        left_inv := (act f).left_inv
        right_inv := (act f).right_inv
        map_add' := fun u v => (act f).map_add u v
        map_smul' := fun r u => (act f).map_smul r u
        map_lie' := fun {u v} => hbr f u v }, ?_, ?_, ?_⟩
    · intro x
      ext u
      exact congrArg (fun e => e u) (act_id x)
    · intro x y z f g
      ext u
      exact congrArg (fun e => e u) (act_comp f g)
    · intro x y f
      rfl
  · rintro ⟨lieAct, _, _, hlin⟩ x y f u v
    rw [← hlin f]
    exact (lieAct f).map_lie u v
