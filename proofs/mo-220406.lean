import OMAStatements.S_mo_220406
open OMA.S_mo_220406
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

noncomputable abbrev testA : Man where
  dim := 1
  carrier := EuclideanSpace ℝ (Fin 1)
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  charts := inferInstance
  smooth := inferInstance

noncomputable def testChart (n : ℕ) : OpenPartialHomeomorph ℕ (EuclideanSpace ℝ (Fin 0)) where
  toFun := fun _ => 0
  invFun := fun _ => n
  source := {n}
  target := Set.univ
  map_source' := by simp
  map_target' := by simp
  left_inv' := by intro x hx; exact (Set.mem_singleton_iff.mp hx).symm
  right_inv' := by intros; exact Subsingleton.elim _ _
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_discrete _
  open_target := isOpen_univ

noncomputable instance testCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℕ where
  atlas := Set.range testChart
  chartAt := testChart
  mem_chart_source := by intro x; exact Set.mem_singleton x
  chart_mem_atlas := by intro x; exact ⟨x, rfl⟩

instance testSmooth : IsManifold (𝓡 0) ∞ ℕ := by
  letI : HasGroupoid ℕ (contDiffGroupoid ∞ (𝓡 0)) := by
    constructor
    intro e e' h h'
    change ContDiffOn ℝ ∞ _ _ ∧ ContDiffOn ℝ ∞ _ _
    exact ⟨contDiffOn_of_subsingleton, contDiffOn_of_subsingleton⟩
  exact IsManifold.mk

noncomputable abbrev testN : Man where
  dim := 0
  carrier := ℕ
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  charts := testCharts
  smooth := testSmooth

noncomputable def testLine : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)

noncomputable def testCoord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

lemma testCoord_line (t : ℝ) : testCoord (testLine t) = t := by
  simp [testCoord, testLine]

noncomputable def testMarks : testN ⟶ testA :=
  ⟨fun n => testLine n, by
    intro n
    have he : (fun k : ℕ => testLine k) =ᶠ[nhds n] (fun _ => testLine (n : ℝ)) := by
      change ∀ᶠ k : ℕ in nhds n, testLine k = testLine (n : ℝ)
      simp [nhds_discrete, Filter.eventually_pure]
    exact he.contMDiffAt_iff.mpr contMDiffAt_const⟩

noncomputable def testOrigin : testN ⟶ testA := ⟨fun _ => testLine 0, contMDiff_const⟩

noncomputable def testBump (t : ℝ) : ℝ :=
  t * Real.smoothTransition (2 + 4 * t) * Real.smoothTransition (2 - 4 * t)

lemma testBump_smooth : ContDiff ℝ ∞ testBump := by
  unfold testBump
  exact (contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma testBump_zero (n k : ℕ) : testBump ((n : ℝ) - k) = 0 := by
  rcases lt_trichotomy n k with h | rfl | h
  · have hh : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    simp [testBump, Real.smoothTransition.zero_of_nonpos (show 2 + 4 * ((n : ℝ) - k) ≤ 0 by linarith)]
  · simp [testBump]
  · have hh : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    simp [testBump, Real.smoothTransition.zero_of_nonpos (show 2 - 4 * ((n : ℝ) - k) ≤ 0 by linarith)]

lemma testBump_deriv (n k : ℕ) :
    HasDerivAt (fun t : ℝ => testBump (t - k)) (if n = k then 1 else 0) (n : ℝ) := by
  classical
  rcases lt_trichotomy n k with h | rfl | h
  · have hh : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    rw [if_neg h.ne]
    apply (hasDerivAt_const (n : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨1/4, by norm_num, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    simp [testBump, Real.smoothTransition.zero_of_nonpos (show 2 + 4 * (t - k) ≤ 0 by linarith)]
  · rw [if_pos rfl]
    apply ((hasDerivAt_id (n : ℝ)).sub_const (n : ℝ)).congr_of_eventuallyEq
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨1/4, by norm_num, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    simp [testBump, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 + 4 * (t - n) by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - 4 * (t - n) by linarith)]
  · have hh : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    rw [if_neg h.ne']
    apply (hasDerivAt_const (n : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨1/4, by norm_num, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    simp [testBump, Real.smoothTransition.zero_of_nonpos (show 2 - 4 * (t - k) ≤ 0 by linarith)]

noncomputable def testFamily : SmoothFamily testA testN :=
  ⟨fun p => testBump (testCoord p.1 - p.2), by
    intro p
    have hs : ContDiff ℝ ∞ (fun x => testBump (testCoord x - (p.2 : ℝ))) :=
      testBump_smooth.comp (testCoord.contDiff.sub contDiff_const)
    have he : (fun s : testA.carrier × testN.carrier => testBump (testCoord s.1 - s.2)) =ᶠ[nhds p]
        (fun s => testBump (testCoord s.1 - p.2)) := by
      have hh : ∀ᶠ n : ℕ in nhds (p.2 : ℕ), n = p.2 := by simp [nhds_discrete, Filter.eventually_pure]
      exact (continuous_snd.continuousAt.eventually hh).mono (by intro s h; dsimp; rw [h])
    exact he.contMDiffAt_iff.mpr ((contMDiff_iff_contDiff.mpr hs).comp contMDiff_fst p)⟩

lemma testFamily_marks : pullback testN testMarks testFamily = pullback testN testOrigin testFamily := by
  apply ContMDiffMap.ext
  intro p
  change testBump (testCoord (testLine (p.1 : ℝ)) - p.2) = testBump (testCoord (testLine 0) - p.2)
  rw [testCoord_line, testCoord_line, testBump_zero]
  simpa using (testBump_zero 0 p.2).symm

lemma testFactor (h : IsIndObject (smoothPresheaf testN)) :
    ∃ (X : Man) (f : testA ⟶ X) (q : SmoothFamily X testN),
      pullback testN f q = testFamily ∧ testMarks ≫ f = testOrigin ≫ f := by
  classical
  let p := h.presentation
  let ev (S : Man) := (evaluation Manᵒᵖ (Type 0)).obj (Opposite.op S)
  have hc (S : Man) := isColimitOfPreserves (ev S) p.isColimit
  have hp (S : Man) (i : p.I) (a : S ⟶ p.F.obj i) :
      (p.ι.app i).app (Opposite.op S) a =
        pullback testN a (yonedaEquiv (p.ι.app i)) := by
    have hh := congrArg (fun e => e.app (Opposite.op S) a)
      (yonedaEquiv.symm_apply_apply (p.ι.app i))
    rw [yonedaEquiv_symm_app] at hh
    exact hh.symm
  obtain ⟨i, f, hf⟩ := Types.jointly_surjective _ (hc testA) testFamily
  change (p.ι.app i).app (Opposite.op testA) f = testFamily at hf
  have he :
      (p.ι.app i).app (Opposite.op testN) (testMarks ≫ f) =
        (p.ι.app i).app (Opposite.op testN) (testOrigin ≫ f) := by
    rw [hp, hp]
    change pullback testN testMarks (pullback testN f _) =
      pullback testN testOrigin (pullback testN f _)
    rw [← hp, hf, testFamily_marks]
  have he' := (Types.FilteredColimit.isColimit_eq_iff _ (hc testN)
    (i := i) (j := i) (xi := testMarks ≫ f) (xj := testOrigin ≫ f)).mp he
  obtain ⟨j, a, b, hab⟩ := he'
  change (testMarks ≫ f) ≫ p.F.map a = (testOrigin ≫ f) ≫ p.F.map b at hab
  let c := IsFiltered.coeqHom a b
  let k := IsFiltered.coeq a b
  have hn := p.ι.naturality (a ≫ c)
  change yoneda.map (p.F.map (a ≫ c)) ≫ p.ι.app k = p.ι.app i ≫ 𝟙 _ at hn
  refine ⟨p.F.obj k, f ≫ p.F.map (a ≫ c), yonedaEquiv (p.ι.app k), ?_, ?_⟩
  · rw [← hp]
    change (p.ι.app k).app (Opposite.op testA) (f ≫ p.F.map (a ≫ c)) =
      (testFamily : (smoothPresheaf testN).obj (Opposite.op testA))
    simpa using (congrArg (fun e => e.app (Opposite.op testA) f) hn).trans hf
  · rw [p.F.map_comp]
    simp only [← Category.assoc]
    rw [hab]
    simp only [Category.assoc, ← p.F.map_comp]
    rw [IsFiltered.coeq_condition a b]

lemma testNoFactor (X : Man) (f : testA ⟶ X) (q : SmoothFamily X testN)
    (hq : pullback testN f q = testFamily) (hf : testMarks ≫ f = testOrigin ≫ f) : False := by
  classical
  let g : ℝ → X.carrier := fun t => f.val (testLine t)
  let x : X.carrier := g 0
  have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 X.dim) ∞ g :=
    f.property.comp (contMDiff_iff_contDiff.mpr testLine.contDiff)
  have hx (n : ℕ) : g (n : ℝ) = x :=
    congrArg (fun a : testN ⟶ X => a.val n) hf
  let v (n : ℕ) : EuclideanSpace ℝ (Fin X.dim) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 X.dim) g (n : ℝ) 1
  let e (k : ℕ) : X.carrier → ℝ := fun y => q.val (y, k)
  have hes (k : ℕ) : ContMDiff (𝓡 X.dim) 𝓘(ℝ, ℝ) ∞ (e k) :=
    q.property.comp (contMDiff_id.prodMk contMDiff_const)
  let L (k : ℕ) : EuclideanSpace ℝ (Fin X.dim) →L[ℝ] ℝ :=
    mfderiv (𝓡 X.dim) 𝓘(ℝ, ℝ) (e k) x
  have hv (n k : ℕ) : L k (v n) = if n = k then 1 else 0 := by
    have heq : e k ∘ g = (fun t : ℝ => testBump (t - k)) := by
      funext t
      have hh := congrArg (fun a : SmoothFamily testA testN => a.val (testLine t, k)) hq
      change e k (g t) = testBump (testCoord (testLine t) - k) at hh
      simpa only [Function.comp_apply, testCoord_line] using hh
    have hchain := mfderiv_comp (n : ℝ)
      ((hes k).mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 X.dim) 𝓘(ℝ, ℝ) (e k) (g (n : ℝ)))
      (hgs.mdifferentiableAt (by simp))
    rw [heq, mfderiv_eq_fderiv, hx] at hchain
    have hh := congrArg (fun d : ℝ →L[ℝ] ℝ => d 1) hchain
    rw [(testBump_deriv n k).hasFDerivAt.fderiv] at hh
    change (ContinuousLinearMap.toSpanSingleton ℝ (if n = k then 1 else 0)) 1 =
      (mfderiv (𝓡 X.dim) 𝓘(ℝ, ℝ) (e k) x) (mfderiv 𝓘(ℝ, ℝ) (𝓡 X.dim) g (n : ℝ) 1) at hh
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hh
    exact hh.symm
  have hi : LinearIndependent ℝ (fun i : Fin (X.dim + 1) => v i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (L i.val) ha
    simpa [map_sum, map_smul, hv, Fin.val_inj, smul_eq_mul] using hh
  have hh := hi.fintype_card_le_finrank
  simp [finrank_euclideanSpace] at hh

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220406.main) := by
  intro h
  obtain ⟨X, f, q, hq, hf⟩ := testFactor (h testN)
  exact testNoFactor X f q hq hf
