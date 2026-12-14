import OMAStatements.S_arxiv_2201_09216

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216.main := by
  intro K C _ _ _ d hd C' hC' n z hz y
  set N := LinearMap.range d ⊔ C'
  set v := fun i => N.mkQ (z i : C)
  let g0 : Submodule.span K (Set.range v) →ₗ[K] K :=
    (Finsupp.linearCombination K y) ∘ₗ hz.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend g0
  refine ⟨g ∘ₗ N.mkQ, ?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have : d x ∈ N := le_sup_left (a := LinearMap.range d) (LinearMap.mem_range_self d x)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 this, map_zero]
  · intro x hx
    have : x ∈ N := le_sup_right (b := C') hx
    simp only [LinearMap.comp_apply]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 this, map_zero]
  · intro i
    have hmem : v i ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    have h1 := congrArg (fun f => f ⟨v i, hmem⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    show g (v i) = y i
    rw [h1]
    simp only [g0, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [hz.repr_eq_single i _ rfl, Finsupp.linearCombination_single, one_smul]

