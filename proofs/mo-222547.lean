import OMAStatements.S_mo_222547

private lemma finrank_adjoin_map
    {K : Type} [Field K] {F : Type} [Field F] {L : Type} [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    (s : F) (hfin : 0 < Module.finrank (IntermediateField.adjoin K ({s} : Set F)) F)
    (hdeg : Module.finrank F L = 2) :
    Module.finrank (IntermediateField.adjoin K ({algebraMap F L s} : Set L)) L =
      2 * Module.finrank (IntermediateField.adjoin K ({s} : Set F)) F := by
  let M : IntermediateField K F := IntermediateField.adjoin K ({s} : Set F)
  let f : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
  let M' : IntermediateField K L := IntermediateField.adjoin K ({algebraMap F L s} : Set L)
  have hM'_eq : M' = M.map f := by
    change IntermediateField.adjoin K ({f s} : Set L) = (IntermediateField.adjoin K ({s} : Set F)).map f
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  have : FiniteDimensional M F := Module.finite_of_finrank_pos hfin
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  let e : M ≃ₐ[K] M' :=
    (IntermediateField.equivMap M f).trans (IntermediateField.equivOfEq hM'_eq.symm)
  let _ : Algebra M' F := RingHom.toAlgebra (M.val.toRingHom.comp e.symm.toRingHom)
  have : IsScalarTower M' F L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap M' L x = algebraMap F L (M.val (e.symm x))
    have hx : f (M.val (e.symm x)) = (x : L) := by
      have h1 : (e (e.symm x) : L) = (x : L) := by simp
      simpa [e, f] using h1
    simpa [f] using hx.symm
  have hrank : Module.finrank M' F = Module.finrank M F := by
    let b := Module.finBasis M F
    have hli : LinearIndependent M' b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 : ∑ j, e.symm (c j) • b j = 0 := hc
      have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => e.symm (c j)) h1 i
      exact e.symm.injective (by simpa using h2)
    have hsp : ⊤ ≤ Submodule.span M' (Set.range b) := by
      intro x _
      have hx := b.sum_repr x
      rw [← hx]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hsm : b.repr x i • b i = e (b.repr x i) • b i := by
        change (b.repr x i : F) * b i = (e.symm (e (b.repr x i)) : F) * b i
        simp
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let b' := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  have hmul := Module.finrank_mul_finrank M' F L
  rw [hrank, hdeg] at hmul
  change Module.finrank M' L = 2 * Module.finrank M F
  omega

theorem OMA.solution : type_of% @OMA.S_mo_222547.main := by
  intro K _ F _ L _ _ _ _ _ k hk hdeg ⟨t, ht⟩ hmin
  refine ⟨⟨algebraMap F L t, ?_⟩, ?_⟩
  · have h := finrank_adjoin_map t (by rw [ht]; exact hk) hdeg
    omega
  · intro hfac u hu
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := hfac u hu hlt
    have hs_pos : 0 < Module.finrank (IntermediateField.adjoin K ({s} : Set F)) F := by
      by_contra h0
      push Not at h0
      have h0' : Module.finrank (IntermediateField.adjoin K ({s} : Set F)) F = 0 := by omega
      have hinf : ¬ FiniteDimensional (IntermediateField.adjoin K ({s} : Set F)) F := by
        intro hfin
        have := Module.finrank_pos (R := IntermediateField.adjoin K ({s} : Set F)) (M := F)
        omega
      have : FiniteDimensional (IntermediateField.adjoin K ({u} : Set L)) L :=
        Module.finite_of_finrank_pos hu
      have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
      let M : IntermediateField K F := IntermediateField.adjoin K ({s} : Set F)
      let f : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
      let M' : IntermediateField K L := IntermediateField.adjoin K ({u} : Set L)
      have hM'_eq : M' = M.map f := by
        change IntermediateField.adjoin K ({u} : Set L) = (IntermediateField.adjoin K ({s} : Set F)).map f
        rw [IntermediateField.adjoin_map, Set.image_singleton, ← hs]
        rfl
      let e : M ≃ₐ[K] M' :=
        (IntermediateField.equivMap M f).trans (IntermediateField.equivOfEq hM'_eq.symm)
      let _ : Algebra M' F := RingHom.toAlgebra (M.val.toRingHom.comp e.symm.toRingHom)
      have : IsScalarTower M' F L := IsScalarTower.of_algebraMap_eq fun x => by
        change algebraMap M' L x = algebraMap F L (M.val (e.symm x))
        have hx : f (M.val (e.symm x)) = (x : L) := by
          have h1 : (e (e.symm x) : L) = (x : L) := by simp
          simpa [e, f] using h1
        simpa [f] using hx.symm
      have : FiniteDimensional M' F := Module.Finite.left M' F L
      let g : F →ₛₗ[e.symm.toRingHom] F :=
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : FiniteDimensional M F :=
        Module.Finite.of_surjective g Function.surjective_id
      exact hinf inferInstance
    have hmul := finrank_adjoin_map s hs_pos hdeg
    rw [hs] at hmul
    have hk_le := hmin s hs_pos
    omega
