import OMAStatements.S_mo_241747

open OMA.S_mo_241747

theorem OMA.solution : type_of% @OMA.S_mo_241747.main := by
  intro 𝕜 X _ _ _ _ _ T W _ _ hW ⟨H, hHc, ⟨F, hFfin, hHF⟩, hHdim, hHcodim⟩
  -- the restriction map `X* → W*`
  let r : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 W :=
    (ContinuousLinearMap.compL 𝕜 W X 𝕜).flip W.subtypeL
  have hr : ∀ f : StrongDual 𝕜 X, r f = f.comp W.subtypeL := fun f => rfl
  -- Hahn-Banach: the restriction map is onto
  have hsurj : Function.Surjective r := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq W g
    exact ⟨f, ContinuousLinearMap.ext fun w => by rw [hr]; exact hf w⟩
  have hcomm : ∀ f : StrongDual 𝕜 X,
      r (dualOp T f) = dualOp (restrictOp T W hW) (r f) := fun f => rfl
  obtain ⟨g, hg⟩ := r.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  have hg' : ∀ m, r (g m) = m := fun m => LinearMap.congr_fun hg m
  refine ⟨H.comap r.toLinearMap, ?_, ?_, ?_, ?_⟩
  · exact hHc.preimage r.continuous
  · refine ⟨F.map g, inferInstance, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have h1 : dualOp (restrictOp T W hW) (r f) ∈ H ⊔ F := hHF ⟨r f, hf, rfl⟩
    obtain ⟨h, hh, m, hm, hhm⟩ := Submodule.mem_sup.1 h1
    refine Submodule.mem_sup.2 ⟨dualOp T f - g m, ?_, g m, ⟨m, hm, rfl⟩, sub_add_cancel _ _⟩
    change r (dualOp T f - g m) ∈ H
    rw [map_sub, hcomm, hg', ← hhm, add_sub_cancel_right]
    exact hh
  · intro hfin
    apply hHdim
    have := Submodule.map_comap_eq_of_surjective (f := r.toLinearMap)
      hsurj H
    rw [← this]
    infer_instance
  · intro hfin
    apply hHcodim
    refine Module.Finite.of_surjective
      ((H.comap r.toLinearMap).mapQ H
        r.toLinearMap le_rfl) ?_
    intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective H y
    obtain ⟨f, rfl⟩ := hsurj w
    exact ⟨Submodule.Quotient.mk f, rfl⟩

