import OMAStatements.S_mo_136616

theorem OMA.solution : type_of% @OMA.S_mo_136616.main := by
  intro k _
  have hkill : ∀ (S : Type) [CommRing S] [Algebra k S] [IsReduced S]
      (f : DualNumber k →ₐ[k] S),
      f DualNumber.eps = 0 ∧
      f = (Algebra.ofId k S).comp (TrivSqZeroExt.fstHom k k k) := by
    intro S _ _ _ f
    have heps0 : f DualNumber.eps = 0 := by
      apply IsReduced.eq_zero (f DualNumber.eps)
      refine ⟨2, ?_⟩
      rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]
    refine ⟨heps0, ?_⟩
    apply DualNumber.algHom_ext
    simp [heps0]
  have hsub : Subsingleton (k →ₐ[k] DualNumber k) := ⟨fun f g => by ext⟩
  have hequiv : (DualNumber k →ₐ[k] DualNumber k) ≃ k :=
    { toFun := fun f => (f DualNumber.eps).snd
      invFun := fun c => DualNumber.lift ⟨(Algebra.ofId k (DualNumber k), c • DualNumber.eps),
        ⟨by rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero],
         fun _ => Commute.all _ _⟩⟩
      left_inv := fun f => by
        apply DualNumber.algHom_ext
        have hf_sq : f DualNumber.eps * f DualNumber.eps = 0 := by
          rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
        have hf_fst : (f DualNumber.eps).fst = 0 := by
          have h1 : (f DualNumber.eps).fst * (f DualNumber.eps).fst = 0 := by
            simpa using congrArg TrivSqZeroExt.fst hf_sq
          exact mul_self_eq_zero.mp h1
        apply TrivSqZeroExt.ext
        · simp [hf_fst]
        · simp
      right_inv := fun c => by simp }
  refine ⟨hkill, hsub, ⟨hequiv⟩, ?_⟩
  rintro ⟨e⟩
  have h01 : (0 : k) ≠ 1 := zero_ne_one
  apply h01
  have hsub2 : Subsingleton (DualNumber k →ₐ[k] DualNumber k) := e.symm.injective.subsingleton
  have hsubk : Subsingleton k := hequiv.symm.injective.subsingleton
  exact Subsingleton.elim 0 1
