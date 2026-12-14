import OMAStatements.S_mo_337763

theorem OMA.solution : type_of% @OMA.S_mo_337763.main := by
  let G := Equiv.Perm (Fin 3)
  let a : G := Equiv.swap 0 1
  let b : G := Equiv.swap 1 2
  refine ⟨G, inferInstance, ?_⟩
  let evaluate (f : G →* MulAut (MulAut G)) : Fin 3 :=
    (((f a) (MulAut.conj b)) a) 0
  intro h
  have he := congrArg evaluate h
  change (0 : Fin 3) = 2 at he
  exact (by decide : (0 : Fin 3) ≠ 2) he
