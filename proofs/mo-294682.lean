import OMAStatements.S_mo_294682

open Bundle Topology

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  let f : TotalSpace F E → ℝ := fun z => ‖z.2‖ ^ 2
  have hf_cont : Continuous f := by
    have heq : f = fun z : TotalSpace F E => @inner ℝ (E z.1) _ z.2 z.2 := by
      ext z; exact (real_inner_self_eq_norm_sq z.2).symm
    rw [heq]
    exact Continuous.inner_bundle (F := F) (E := E) continuous_id continuous_id
  have hsub_compact (R : ℝ) : IsCompact {z : TotalSpace F E | f z ≤ R} := by
    let M : ℝ := Real.sqrt (max R 0)
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    have hlocal (x : B) : ∃ K : Set B, K ∈ 𝓝 x ∧ ∃ T : Set (TotalSpace F E),
        IsCompact T ∧ ∀ z : TotalSpace F E, z.1 ∈ K → f z ≤ R → z ∈ T := by
      obtain ⟨C, hC_pos, hC⟩ := eventually_norm_trivializationAt_lt F E x
      let e := trivializationAt F E x
      have hU : {y : B | y ∈ e.baseSet ∧ ‖e.continuousLinearMapAt ℝ y‖ < C} ∈ 𝓝 x :=
        Filter.inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)) hC
      obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ := LocallyCompactSpace.local_compact_nhds x _ hU
      let T : Set (TotalSpace F E) :=
        e.toPartialHomeomorph.symm '' (K ×ˢ Metric.closedBall (0 : F) (C * M))
      refine ⟨K, hK_nhds, T, ?_, ?_⟩
      · have hprod : IsCompact (K ×ˢ Metric.closedBall (0 : F) (C * M)) :=
          hK_comp.prod (isCompact_closedBall 0 (C * M))
        have hsub_tgt : K ×ˢ Metric.closedBall (0 : F) (C * M) ⊆ e.target := by
          intro p hp
          rw [e.target_eq]
          exact ⟨(hK_sub hp.1).1, Set.mem_univ _⟩
        exact hprod.image_of_continuousOn (e.toPartialHomeomorph.continuousOn_symm.mono hsub_tgt)
      · intro z hzK hzf
        have ⟨hz_base, hz_norm⟩ := hK_sub hzK
        have hz_src : z ∈ e.source := by rw [e.source_eq]; exact hz_base
        refine ⟨e z, ⟨?_, ?_⟩, e.toPartialHomeomorph.left_inv hz_src⟩
        · simpa [e.coe_fst hz_src] using hzK
        · rw [Metric.mem_closedBall, dist_zero_right]
          have hnorm_le : ‖z.2‖ ≤ M := by
            have h1 : ‖z.2‖ ^ 2 ≤ max R 0 := le_trans hzf (le_max_left R 0)
            have h2 : ‖z.2‖ ^ 2 ≤ M ^ 2 := by rwa [Real.sq_sqrt (le_max_right R 0)]
            exact le_of_sq_le_sq h2 hM_nonneg
          have he2 : (e z).2 = e.continuousLinearMapAt ℝ z.1 z.2 := by
            rw [Trivialization.continuousLinearMapAt_apply,
              Trivialization.linearMapAt_def_of_mem _ hz_base]
            rfl
          rw [he2]
          calc ‖e.continuousLinearMapAt ℝ z.1 z.2‖
              ≤ ‖e.continuousLinearMapAt ℝ z.1‖ * ‖z.2‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ C * M := mul_le_mul hz_norm.le hnorm_le (norm_nonneg _) hC_pos.le
    choose K hK_nhds T hT_comp hT_cov using hlocal
    obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ => hK_nhds x)
    have hU_comp : IsCompact (⋃ x ∈ s, T x) := s.isCompact_biUnion fun x _ => hT_comp x
    refine hU_comp.of_isClosed_subset (isClosed_le hf_cont continuous_const) ?_
    intro z hz
    have hmem : z.1 ∈ ⋃ x ∈ s, K x := hs.2 (Set.mem_univ z.1)
    rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxs, hzx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxs, hT_cov x z hzx hz⟩
  have hproper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine (hsub_compact R).of_isClosed_subset (hK.isClosed.preimage hf_cont) ?_
    intro z hz
    have hball : f z ∈ Metric.closedBall (0 : ℝ) R := hR hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    exact le_trans (le_abs_self _) hball
  exact hproper.comp hS.isProperMap_subtypeVal
