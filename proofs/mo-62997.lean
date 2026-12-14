import OMAStatements.S_mo_62997

open OMA.S_mo_62997
open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62997.main) := by
  classical
  intro h
  apply h
  intro m r B _ _ _ _ _ E _ _ _ _ _ _ _ ht
  obtain ⟨e, he, hlin⟩ := ht
  letI : e.IsLinear ℝ := hlin
  let F := Coordinates r
  let I := 𝓘(ℝ, Coordinates m)
  letI : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℝ
  have he' (x : B) : x ∈ e.baseSet := by rw [he]; exact mem_univ _
  let a (x : B) := trivializationAt F E x
  letI : ∀ x, MemTrivializationAtlas (a x) := fun x => by
    change MemTrivializationAtlas (trivializationAt F E x)
    infer_instance
  letI : ∀ x, (a x).IsLinear ℝ := fun x => by
    change (trivializationAt F E x).IsLinear ℝ
    infer_instance
  have ha (x : B) : x ∈ (a x).baseSet := mem_baseSet_trivializationAt F E x
  let G := F →L[ℝ] F
  let V (x : B) := E x →L[ℝ] F
  let t (x : B) : Set (V x) :=
    {f | f.comp (e.symmL ℝ x) ∈ Metric.ball (1 : G) 1}
  have htconv (x : B) : Convex ℝ (t x) := by
    exact (convex_ball (1 : G) 1).linear_preimage
      { toFun := fun f : V x => f.comp (e.symmL ℝ x)
        map_add' := by intro f g; ext v; rfl
        map_smul' := by intro c f; ext v; rfl }
  let z := Trivial.trivialization B F
  letI : MemTrivializationAtlas z := ⟨by
    change z ∈ {Trivial.trivialization B F}
    simp [z]⟩
  let A (x : B) : Trivialization G (TotalSpace.proj (F := G) (E := V)) :=
    (a x).continuousLinearMap (RingHom.id ℝ) z
  letI : ∀ x, MemTrivializationAtlas (A x) := fun x => by
    change MemTrivializationAtlas ((a x).continuousLinearMap (RingHom.id ℝ) z)
    infer_instance
  have hA (x y : B) (f : V y) :
      (A x (TotalSpace.mk' G y f)).2 = f.comp ((a x).symmL ℝ y) := by
    change (z.continuousLinearMapAt ℝ y).comp (f.comp ((a x).symmL ℝ y)) = _
    have hz : z.continuousLinearMapAt ℝ y = ContinuousLinearMap.id ℝ F := by
      change (Trivial.trivialization B F).continuousLinearMapAt ℝ y = _
      simp
    rw [hz, ContinuousLinearMap.id_comp]
  have hAb (x : B) : (A x).baseSet = (a x).baseSet := by
    simp [A, z]
  letI : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (Coordinates m) B
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I V t htconv
    (n := (⊤ : ℕ∞)) (F_fiber := G) (by
      intro x
      let c : G := ((a x).coordChangeL ℝ e x : G)
      let g (y : B) : V y := c.comp ((a x).continuousLinearMapAt ℝ y)
      have hg : ContMDiffOn I (I.prod 𝓘(ℝ, G)) ∞
          (fun y => TotalSpace.mk' G y (g y)) (a x).baseSet := by
        apply ((A x).contMDiffOn_section_iff (a x).open_baseSet (by rw [hAb])).mpr
        refine (contMDiffOn_const (c := c)).congr ?_
        intro y hy
        rw [hA]
        ext v
        simp [g, (a x).continuousLinearMapAt_symmL hy]
      have hcont : ContinuousOn (fun y => (g y).comp (e.symmL ℝ y)) (a x).baseSet := by
        rw [continuousOn_clm_apply]
        intro v
        have h₁ : Continuous (fun y : B => e.toOpenPartialHomeomorph.symm (y, v)) := by
          apply e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (continuous_id.prodMk continuous_const)
          intro y
          simp [e.target_eq, he]
        have h₂ : ContinuousOn (fun y : B => (a x) (e.toOpenPartialHomeomorph.symm (y,v))) (a x).baseSet := by
          apply (a x).continuousOn.comp h₁.continuousOn
          intro y hy
          rw [(a x).mem_source, e.proj_symm_apply (by simp [e.target_eq, he])]
          exact hy
        apply (c.continuous.comp_continuousOn h₂.snd).congr
        intro y hy
        simp [g, Trivialization.continuousLinearMapAt_apply_of_mem ℝ (a x) hy,
          e.symmL_apply (he' y), e.mk_symm (he' y)]
      have hx : (g x).comp (e.symmL ℝ x) = (1 : G) := by
        ext v
        simp only [g, comp_apply, c, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.one_def, id_apply]
        rw [(a x).coordChangeL_apply e ⟨ha x, he' x⟩,
          ← Trivialization.symmL_apply (R := ℝ) (a x) (ha x),
          (a x).symmL_continuousLinearMapAt (ha x),
          ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (he' x),
          e.continuousLinearMapAt_symmL (he' x)]
        all_goals first | rfl | infer_instance
      have hcont' := (hcont x (ha x)).continuousAt ((a x).open_baseSet.mem_nhds (ha x))
      have hn : {y | g y ∈ t y} ∈ 𝓝 x := by
        change (fun y => (g y).comp (e.symmL ℝ y)) ⁻¹' Metric.ball (1 : G) 1 ∈ 𝓝 x
        apply hcont'.preimage_mem_nhds
        rw [hx]
        exact Metric.ball_mem_nhds _ zero_lt_one
      refine ⟨(a x).baseSet ∩ {y | g y ∈ t y}, inter_mem ((a x).open_baseSet.mem_nhds (ha x)) hn,
        g, hg.mono inter_subset_left, fun y hy => hy.2⟩)
  have hinv (x : B) : (s x).IsInvertible := by
    have hu : IsUnit ((s x).comp (e.symmL ℝ x)) := by
      by_contra hn
      exact nonunits.subset_compl_ball hn (hs x)
    obtain ⟨u, hu⟩ := hu
    have hu' : ((u : G)).IsInvertible := by
      apply IsInvertible.of_inverse (g := (↑u⁻¹ : G))
      · exact u.mul_inv
      · exact u.inv_mul
    have hh : ((s x).comp (e.symmL ℝ x)).IsInvertible := hu ▸ hu'
    rw [← e.symm_continuousLinearEquivAt_eq' (he' x), isInvertible_comp_equiv] at hh
    exact hh
  let f (p : TotalSpace F E) : B × F := (p.proj, s p.proj p.2)
  let k (p : B × F) : TotalSpace F E := ⟨p.1, (s p.1).inverse p.2⟩
  have hf (p : TotalSpace F E) : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ f p := by
    let x := p.proj
    let l (y : B) : G := (s y).comp ((a x).symmL ℝ y)
    have hl : ContMDiffAt I 𝓘(ℝ, G) ∞ l x := by
      have hh := ((A x).contMDiffAt_section_iff (by rw [hAb]; exact ha x)).mp (s.contMDiff x)
      exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hA x y (s y)).symm)
    have hp : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ (a x) p :=
      ((a x).contMDiffOn p ((a x).mem_source.mpr (ha x))).contMDiffAt
        ((a x).open_source.mem_nhds ((a x).mem_source.mpr (ha x)))
    have hproj : ContMDiffAt (I.prod 𝓘(ℝ, F)) I ∞ (TotalSpace.proj : TotalSpace F E → B) p :=
      (Bundle.contMDiff_proj E).contMDiffAt
    refine (hproj.prodMk ((hl.comp p hproj).clm_apply hp.snd)).congr_of_eventuallyEq ?_
    filter_upwards [(a x).open_source.mem_nhds ((a x).mem_source.mpr (ha x))] with q hq
    have hq' := (a x).mem_source.mp hq
    change (q.proj, s q.proj q.2) = (q.proj, s q.proj ((a x).symmL ℝ q.proj ((a x) q).2))
    cases q with
    | mk b v =>
      change (b, s b v) = (b, s b ((a x).symmL ℝ b ((a x) ⟨b, v⟩).2))
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ (a x) hq',
        (a x).symmL_continuousLinearMapAt hq']
  have hk (p : B × F) : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ k p := by
    let x := p.1
    let l (y : B) : G := (s y).comp ((a x).symmL ℝ y)
    have hl : ContMDiffAt I 𝓘(ℝ, G) ∞ l x := by
      have hh := ((A x).contMDiffAt_section_iff (by rw [hAb]; exact ha x)).mp (s.contMDiff x)
      exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hA x y (s y)).symm)
    have hi (y : B) (hy : y ∈ (a x).baseSet) : (l y).IsInvertible := by
      dsimp [l]
      rw [← (a x).symm_continuousLinearEquivAt_eq' hy, isInvertible_comp_equiv]
      exact hinv y
    have hl' : ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => (l y).inverse) x :=
      (hi x (ha x)).contDiffAt_map_inverse.contMDiffAt.comp x hl
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_fst, ((hl'.comp p contMDiffAt_fst).clm_apply contMDiffAt_snd).congr_of_eventuallyEq ?_⟩
    filter_upwards [continuous_fst.continuousAt ((a x).open_baseSet.mem_nhds (ha x))] with q hq
    change ((a x) ⟨q.1, (s q.1).inverse q.2⟩).2 = (l q.1).inverse q.2
    symm
    apply (hi q.1 hq).inverse_apply_eq.mpr
    have hq' : q.1 ∈ (a x).baseSet := hq
    change q.2 = s q.1 ((a x).symmL ℝ q.1 ((a x) ⟨q.1, (s q.1).inverse q.2⟩).2)
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ (a x) hq',
      (a x).symmL_continuousLinearMapAt hq', (hinv q.1).self_apply_inverse]
  let H : TotalSpace F E ≃ₜ B × F :=
    { toFun := f
      invFun := k
      left_inv := by
        rintro ⟨b, v⟩
        change (⟨b, (s b).inverse (s b v)⟩ : TotalSpace F E) = ⟨b,v⟩
        rw [(hinv b).inverse_apply_self]
      right_inv := by
        rintro ⟨b,v⟩
        exact Prod.ext rfl ((hinv b).self_apply_inverse v)
      continuous_toFun := (show ContMDiff _ _ ∞ f from hf).continuous
      continuous_invFun := (show ContMDiff _ _ ∞ k from hk).continuous }
  let T : Trivialization F (TotalSpace.proj (F := F) (E := E)) :=
    { toOpenPartialHomeomorph := H.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := by intros; rfl }
  refine ⟨T, rfl, ?_, hf, hk⟩
  constructor
  intro b hb
  exact (s b).toLinearMap.isLinear
