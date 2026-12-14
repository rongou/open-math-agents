import OMAStatements.S_mo_459241

theorem OMA.solution : type_of% @OMA.S_mo_459241.main := by
  intro k _ _ _ _ _
  let R := Fin 3 → k
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : R ≃ₐ[k] R := AlgEquiv.piCongrLeft' k (fun _ : Fin 3 => k) σ
  refine ⟨R, inferInstance, inferInstance, inferInstance, g, ?_, ?_, ?_⟩
  · intro h
    let f : R := Pi.single 0 1
    have he := congrArg (fun e : R ≃ₐ[k] R => e f 0) h
    change f (σ 0) = f 0 at he
    simp [σ, f] at he
  · ext a i
    simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply]
    change a (σ (σ i)) = a i
    rw [Equiv.swap_apply_self]
  · intro U _ hU
    let x : R →ₐ[k] k := Pi.evalAlgHom k (fun _ : Fin 3 => k) 2
    have hclosed : IsClosed U := isClosed_discrete _
    refine ⟨x, ?_, ?_⟩
    · rw [← hclosed.closure_eq, hU.closure_eq]
      exact Set.mem_univ _
    · ext a
      change a (σ 2) = a 2
      rw [show σ 2 = 2 from Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
