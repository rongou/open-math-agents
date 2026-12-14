import OMAStatements.S_mo_475824

/- Crux. For every natural number n, every compact Hausdorff real Lie group G
of dimension n, and every smooth injective homomorphism i : Circle →* G whose
range lies in the center of G, there are a monoid homomorphism χ : G →* Circle
and a natural number d > 0 such that χ is smooth and χ (i z) = z ^ d for every
z : Circle. The determinant of a nonzero finite-dimensional translation
subrepresentation of central weight one gives this character. -/

open scoped Manifold ContDiff ENNReal InnerProductSpace Topology
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open ContinuousLinearMap InnerProductSpace Module.End

universe u v w

/- Average an extension of the inverse character over the embedded circle. -/
private theorem weightedFunction
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [FirstCountableTopology G]
    (i : Circle →* G) (hi : Continuous i) (hinj : Function.Injective i) :
    ∃ f : G → ℂ, Continuous f ∧ f 1 = 1 ∧
      ∀ (z : Circle) (x : G), f (i z * x) = (↑z⁻¹ : ℂ) * f x := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  let ν := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  haveI : IsProbabilityMeasure ν := ⟨haarMeasure_self⟩
  obtain ⟨F, hF⟩ :=
    ContinuousMap.exists_extension' (hi.isClosedEmbedding hinj)
      (⟨fun z : Circle => (↑z⁻¹ : ℂ), continuous_subtype_val.comp continuous_inv⟩ :
        C(Circle, ℂ))
  have hF' (z : Circle) : F (i z) = (↑z⁻¹ : ℂ) :=
    congrFun hF z
  let k (x : G) (z : Circle) := (↑z⁻¹ : ℂ) * F (i z⁻¹ * x)
  let f (x : G) := ∫ z, k x z ∂ν
  refine ⟨f, ?_, ?_, ?_⟩
  · change Continuous fun x => ∫ z, k x z ∂ν
    have hInv : Continuous (Inv.inv : Circle → Circle) := continuous_inv
    have hC : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    have hcont : Continuous (Function.uncurry k) :=
      (hC.comp (hInv.comp continuous_snd)).mul
        (F.continuous.comp ((hi.comp (hInv.comp continuous_snd)).mul continuous_fst))
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν) hcont isCompact_univ
  · have hk : k 1 = fun _ => 1 := by
      funext z
      simp only [k, mul_one, hF', ← Circle.coe_mul, inv_inv, inv_mul_cancel, Circle.coe_one]
    simp [f, hk]
  · intro z x
    have hk : (fun w => k (i z * x) (z * w)) =
        fun w => (↑z⁻¹ : ℂ) • k x w := by
      funext w
      have hc : i (z * w)⁻¹ * (i z * x) = i w⁻¹ * x := by
        simp [mul_inv_rev, map_mul, mul_assoc]
      simp [k, hc, mul_assoc, mul_comm, mul_left_comm]
    calc
      f (i z * x) = ∫ w, k (i z * x) (z * w) ∂ν :=
        (integral_mul_left_eq_self (k (i z * x)) z).symm
      _ = (↑z⁻¹ : ℂ) * f x := by rw [hk, integral_smul]; rfl

private theorem translationWeight
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]
    (i : Circle →* G) (f : G → ℂ) (hf : Continuous f) (hf₁ : f 1 = 1)
    (hfe : ∀ (z : Circle) (x : G), f (i z * x) = (↑z⁻¹ : ℂ) * f x) :
    let V := Lp ℂ 2 μ
    ∃ (ρ : G → V →ₗᵢ[ℂ] V) (v : V), v ≠ 0 ∧ (∀ x, ρ 1 x = x) ∧
      (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) ∧
      (∀ x, Continuous (fun g => ρ g x)) ∧
      ∀ z : Circle, ρ (i z) v = (z : ℂ) • v := by
  let V := Lp ℂ 2 μ
  let σ (g : G) (x : G) := g⁻¹ * x
  have hσ (g : G) : MeasurePreserving (σ g) μ μ := measurePreserving_mul_left μ g⁻¹
  let ρ (g : G) : V →ₗᵢ[ℂ] V := Lp.compMeasurePreservingₗᵢ ℂ (σ g) (hσ g)
  have hfm : MemLp f 2 μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v : V := hfm.toLp f
  refine ⟨ρ, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv
    have ha : f =ᵐ[μ] (0 : G → ℂ) :=
      (hfm.toLp_eq_toLp_iff MemLp.zero).mp hv
    have ha' := (hf.ae_eq_iff_eq μ continuous_const).mp ha
    have := congrFun ha' (1 : G)
    change f 1 = (0 : ℂ) at this
    exact one_ne_zero (hf₁.symm.trans this)
  · intro x
    change Lp.compMeasurePreserving (σ 1) (hσ 1) x = x
    have heq : σ 1 = id := by funext y; simp [σ]
    simp only [heq, Lp.compMeasurePreserving_id_apply]
  · intro g h x
    change Lp.compMeasurePreserving (σ (g * h)) (hσ (g * h)) x =
      Lp.compMeasurePreserving (σ g) (hσ g) (Lp.compMeasurePreserving (σ h) (hσ h) x)
    have heq : σ (g * h) = σ h ∘ σ g := by funext y; simp [σ, mul_assoc]
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hCongr (a b : G → G) (ha : MeasurePreserving a μ μ)
        (hb : MeasurePreserving b μ μ) (hab : a = b) :
        Lp.compMeasurePreserving a ha x = Lp.compMeasurePreserving b hb x := by
      subst b
      rfl
    exact hCongr _ _ _ _ heq
  · intro x
    change Continuous fun g => Lp.compMeasurePreserving (σ g) (hσ g) x
    have hσc : Continuous (fun p : G × G => σ p.1 p.2) :=
      (continuous_inv.comp continuous_fst).mul continuous_snd
    let σc (g : G) : C(G, G) := ⟨σ g, (continuous_const (y := g⁻¹)).mul continuous_id⟩
    have hc : Continuous σc := ContinuousMap.continuous_of_continuous_uncurry σc hσc
    exact (continuous_const (y := x)).compMeasurePreservingLp hc hσ (by norm_num)
  · intro z
    change Lp.compMeasurePreserving (σ (i z)) (hσ (i z)) v = (z : ℂ) • v
    rw [Lp.toLp_compMeasurePreserving, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    change f ((i z)⁻¹ * x) = (z : ℂ) * f x
    rw [← map_inv, hfe, inv_inv]

/- An average of rank-one operators on the orbit commutes with the translation action. -/
private theorem finiteWeightSpace
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] [IsOpenPosMeasure μ]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : G → V →ₗᵢ[ℂ] V) (hρone : ∀ x, ρ 1 x = x)
    (hρmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (i : Circle →* G) (hcentral : i.range ≤ Subgroup.center G)
    (v : V) (hv : v ≠ 0) (hcont : Continuous (fun g => ρ g v))
    (hweight : ∀ z : Circle, ρ (i z) v = (z : ℂ) • v) :
    ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ W ≠ ⊥ ∧
      (∀ (g : G) (x : V), x ∈ W → ρ g x ∈ W) ∧
      ∀ (z : Circle) (x : V), x ∈ W → ρ (i z) x = (z : ℂ) • x := by
  let U (g : G) := ρ g v
  let S (g : G) : V →L[ℂ] V := rankOne ℂ (U g) (U g)
  have hS : Continuous S := by
    change Continuous (fun g => smulRightL ℂ V V (innerSL ℂ (U g)) (U g))
    exact ((smulRightL ℂ V V).continuous.comp ((innerSL ℂ).continuous.comp hcont)).clm_apply hcont
  have hSi : Integrable S μ := hS.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace S)
  let T := ∫ g, S g ∂μ
  have hT_apply (x : V) : T x = ∫ g, S g x ∂μ :=
    ((ContinuousLinearMap.apply ℂ V x).integral_comp_comm hSi).symm
  have hcompact : IsCompactOperator T := by
    let K : Submodule ℂ (V →L[ℂ] V) := compactOperator (RingHom.id ℂ) V V
    change T ∈ K
    apply ((K.restrictScalars ℝ).convex).integral_mem isClosed_setOfPred_isCompactOperator _ hSi
    filter_upwards with g
    change IsCompactOperator (S g)
    change IsCompactOperator (rankOne ℂ (U g) (U g))
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ (U g))).comp_clm _
  have hsymmetric : T.toLinearMap.IsSymmetric := by
    apply IsSelfAdjoint.isSymmetric
    change ContinuousLinearMap.adjoint T = T
    have he := ContinuousLinearMap.integral_comp_commSL
      (by intro r z; simp) (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := V) (F := V)).toContinuousLinearEquiv.toContinuousLinearMap hSi
    change (∫ g, ContinuousLinearMap.adjoint (S g) ∂μ) = ContinuousLinearMap.adjoint T at he
    rw [← he]
    simp [S, T]
  have hnonzero : T.toLinearMap ≠ 0 := by
    intro h
    have hTv : T v = 0 := DFunLike.congr_fun h v
    let a (g : G) := (⟪v, S g v⟫_ℂ).re
    have haCont : Continuous a :=
      Complex.continuous_re.comp ((innerSL ℂ v).continuous.comp (hS.clm_apply continuous_const))
    have ha_nonneg : ∀ g, 0 ≤ a g := by
      intro g
      change 0 ≤ (⟪v, rankOne ℂ (U g) (U g) v⟫_ℂ).re
      simp only [rankOne_apply, inner_smul_right, ← inner_conj_symm (U g) v]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have ha_one : a 1 ≠ 0 := by
      simp only [a, S, U, hρone, rankOne_apply, inner_smul_right]
      simp only [inner_self_eq_norm_sq_to_K]
      change ((↑‖v‖ ^ 2 * ↑‖v‖ ^ 2 : ℂ)).re ≠ 0
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, sub_zero]
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      exact mul_ne_zero (mul_ne_zero hn hn) (mul_ne_zero hn hn)
    have ha_pos : 0 < ∫ g, a g ∂μ :=
      integral_pos_of_integrable_nonneg_nonzero haCont
        (haCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)) ha_nonneg ha_one
    have hInt : Integrable (fun g => S g v) μ := (ContinuousLinearMap.apply ℂ V v).integrable_comp hSi
    have hinnerInt : Integrable (fun g => ⟪v, S g v⟫_ℂ) μ :=
      (innerSL ℂ v).integrable_comp hInt
    have ha0 : (∫ g, a g ∂μ) = 0 := by
      change (∫ g, (⟪v, S g v⟫_ℂ).re ∂μ) = 0
      change (∫ g, Complex.reCLM ⟪v, S g v⟫_ℂ ∂μ) = 0
      rw [Complex.reCLM.integral_comp_comm hinnerInt]
      change Complex.reCLM (∫ g, (innerSL ℂ v) (S g v) ∂μ) = 0
      rw [(innerSL ℂ v).integral_comp_comm hInt , ← hT_apply]
      simp [hTv]
    exact ha_pos.ne' ha0
  obtain ⟨eigen, heigen, heigen₀⟩ : ∃ eigen : ℂ, HasEigenvalue T.toLinearMap eigen ∧ eigen ≠ 0 := by
    by_contra! h
    exact hnonzero (by
      have hZero := (eq_zero_of_forall_hasEigenvalue_eq_zero hcompact hsymmetric).mp h
      exact congrArg ContinuousLinearMap.toLinearMap hZero)
  let W := eigenspace T.toLinearMap eigen
  refine ⟨W, finite_dimensional_eigenspace hcompact eigen heigen₀, heigen, ?_, ?_⟩
  · intro g x hx
    have hx' : T x = eigen • x := mem_eigenspace_iff.mp hx
    apply mem_eigenspace_iff.mpr
    change T (ρ g x) = eigen • ρ g x
    have hSg (h : G) : S (g * h) (ρ g x) = ρ g (S h x) := by
      change rankOne ℂ (ρ (g * h) v) (ρ (g * h) v) (ρ g x) =
        ρ g (rankOne ℂ (ρ h v) (ρ h v) x)
      rw [hρmul, rankOne_apply, rankOne_apply, (ρ g).inner_map_map, map_smul]
    calc
      T (ρ g x) = ∫ h, S (g * h) (ρ g x) ∂μ :=
        (hT_apply _).trans (integral_mul_left_eq_self (fun h => S h (ρ g x)) g).symm
      _ = ∫ h, ρ g (S h x) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hSg)
      _ = ρ g (T x) := by
        rw [(ρ g).integral_comp_comm, hT_apply]
      _ = eigen • ρ g x := by rw [hx', map_smul]
  · intro z x hx
    have hx' : T x = eigen • x := mem_eigenspace_iff.mp hx
    have hUz (g : G) : ρ (i z) (U g) = (z : ℂ) • U g := by
      have hc := Subgroup.mem_center_iff.mp (hcentral ⟨z, rfl⟩) g
      change ρ (i z) (ρ g v) = (z : ℂ) • ρ g v
      rw [← hρmul, ← hc, hρmul, hweight, map_smul]
    have hSz (g : G) : ρ (i z) (S g x) = (z : ℂ) • S g x := by
      simp only [S, rankOne_apply, map_smul, hUz]
      rw [smul_comm]
    have hEq : ρ (i z) (T x) = (z : ℂ) • T x := by
      rw [hT_apply, ← (ρ (i z)).integral_comp_comm, ← integral_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall hSz)
    have hEq' : eigen • ρ (i z) x = eigen • ((z : ℂ) • x) := by
      rw [hx', map_smul, smul_comm (z : ℂ)] at hEq
      exact hEq
    have := congrArg (fun y : V => eigen⁻¹ • y) hEq'
    simpa [smul_smul, heigen₀] using this

private theorem weightDeterminant
    {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : G → V →ₗᵢ[ℂ] V) (hρone : ∀ x, ρ 1 x = x)
    (hρmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (hρcont : ∀ x, Continuous (fun g => ρ g x)) (i : Circle →* G)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hne : W ≠ ⊥)
    (hW : ∀ g x, x ∈ W → ρ g x ∈ W)
    (hweight : ∀ (z : Circle) (x : V), x ∈ W → ρ (i z) x = (z : ℂ) • x) :
    ∃ (χ : G →* Circle) (d : ℕ), 0 < d ∧ Continuous χ ∧
      ∀ z : Circle, χ (i z) = z ^ d := by
  let f (g : G) : W →ₗᵢ[ℂ] W :=
    { toLinearMap := (((ρ g).toLinearMap).restrict (fun x hx => hW g x hx))
      norm_map' := fun x => (ρ g).norm_map (x : V) }
  let fHom : G →* (W →ₗ[ℂ] W) :=
    { toFun := fun g => (f g).toLinearMap
      map_one' := LinearMap.ext fun x => Subtype.ext (hρone (x : V))
      map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (hρmul g h (x : V)) }
  let δ := LinearMap.det.comp fHom
  have hδ (g : G) : δ g ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact ((f g).toLinearMap.normDet_eq_norm_det).symm.trans (f g).normDet_eq_one
  let χ : G →* Circle :=
    { toFun := fun g => ⟨δ g, hδ g⟩
      map_one' := Circle.ext δ.map_one
      map_mul' := fun g h => Circle.ext (δ.map_mul g h) }
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine ⟨χ, Module.finrank ℂ W, Module.finrank_pos, ?_, ?_⟩
  · have hf : Continuous (fun g => (f g).toContinuousLinearMap) := by
      apply continuous_clm_apply.mpr
      intro x
      exact (hρcont (x : V)).subtype_mk _
    exact (ContinuousLinearMap.continuous_det.comp hf).subtype_mk _
  · intro z
    have hf : (f (i z)).toLinearMap = (z : ℂ) • LinearMap.id := by
      ext x
      exact hweight z (x : V) x.property
    apply Circle.ext
    change LinearMap.det (f (i z)).toLinearMap = ((z ^ Module.finrank ℂ W : Circle) : ℂ)
    rw [hf, LinearMap.det_smul, LinearMap.det_id, mul_one, Circle.coe_pow]

private theorem continuousCentralCharacter
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    [CompactSpace G] (i : Circle →* G) (hi : Continuous i) (hinj : Function.Injective i)
    (hcentral : i.range ≤ Subgroup.center G) :
    ∃ (χ : G →* Circle) (d : ℕ), 0 < d ∧ Continuous χ ∧
      ∀ z : Circle, χ (i z) = z ^ d := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  letI : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) G
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  letI : IsProbabilityMeasure μ := ⟨haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  obtain ⟨f, hf, hf₁, hfe⟩ := weightedFunction i hi hinj
  obtain ⟨ρ, v, hv, hρone, hρmul, hρcont, hweight⟩ := translationWeight μ i f hf hf₁ hfe
  obtain ⟨W, hWdim, hWne, hW, hWweight⟩ :=
    finiteWeightSpace μ ρ hρone hρmul i hcentral v hv (hρcont v) hweight
  exact weightDeterminant ρ hρone hρmul hρcont i W hWne hW hWweight

private theorem smoothWeightedIntegral
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {H : Type w} [TopologicalSpace H]
    [ChartedSpace H M] {D : Type w} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (I : ModelWithCorners ℝ D H) [IsManifold I ∞ M]
    (μ : Measure M) [IsFiniteMeasure μ]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (b : M → ℝ) (hb : Continuous b) (F : E → M → V)
    (hF : ContMDiff ((𝓘(ℝ, E)).prod I) (𝓘(ℝ, V)) ∞ (Function.uncurry F))
    (k : ℕ) : ContDiff ℝ k (fun x => ∫ y, b y • F x y ∂μ) := by
  let A (x : E) (y : M) := b y • F x y
  have hAc : Continuous (Function.uncurry A) := (hb.comp continuous_snd).smul hF.continuous
  have hCont : ∀ x, Continuous (A x) := fun x => hAc.comp (continuous_const.prodMk continuous_id)
  cases k with
  | zero =>
    apply contDiff_zero.mpr
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous hAc isCompact_univ (μ := μ))
  | succ k =>
    let F' (x : E) (y : M) := fderiv ℝ (fun x => F x y) x
    have hF' : ContMDiff ((𝓘(ℝ, E)).prod I) (𝓘(ℝ, E →L[ℝ] V)) ∞ (Function.uncurry F') := by
      intro p
      let f (p : E × M) (x : E) := F x p.2
      have hf : ContMDiff ((𝓘(ℝ, E).prod I).prod 𝓘(ℝ, E)) (𝓘(ℝ, V)) ∞ (Function.uncurry f) :=
        hF.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))
      have hg : ContMDiffAt ((𝓘(ℝ, E)).prod I) (𝓘(ℝ, E)) ∞ Prod.fst p := contMDiff_fst p
      have h := (hf (p, p.1)).mfderiv f Prod.fst hg (by simp)
      change ContMDiffAt ((𝓘(ℝ, E)).prod I) (𝓘(ℝ, E →L[ℝ] V)) ∞
        (fun p => fderiv ℝ (f p) p.1) p
      simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using h
    let B (x : E) (y : M) := b y • F' x y
    have hBc : Continuous (Function.uncurry B) := (hb.comp continuous_snd).smul hF'.continuous
    have hDer (x : E) : HasFDerivAt (fun x => ∫ y, A x y ∂μ) (∫ y, B x y ∂μ) x := by
      let s := closedBall x 1
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).bddAbove_image hBc.norm.continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (closedBall_mem_nhds x zero_lt_one : s ∈ 𝓝 x)
        (Filter.Eventually.of_forall fun t => (hCont t).aestronglyMeasurable)
        ((hCont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hBc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (bound := fun _ => C)
        (Filter.Eventually.of_forall fun y t ht => hC ⟨(t, y), ⟨ht, trivial⟩, rfl⟩)
        (integrable_const _) ?_
      filter_upwards with y t _
      have hSec : ContDiff ℝ ∞ (fun t : E => F t y) :=
        (hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
      exact ((hSec.differentiable (by simp) t).hasFDerivAt.const_smul (b y))
    have hRec := smoothWeightedIntegral I μ b hb F' hF' k
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨fun x => (hDer x).differentiableAt, by simp, by
      change ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ (fun x => ∫ y, A x y ∂μ))
      rw [show fderiv ℝ (fun x => ∫ y, A x y ∂μ) =
        (fun x => ∫ y, B x y ∂μ) from funext fun x => (hDer x).fderiv]
      exact hRec⟩
termination_by k

/- Convolution with a smooth bump expresses the character locally as a smooth integral. -/
private theorem smoothCircleCharacter
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (χ : G →* Circle) (hχ : Continuous χ) :
    ContMDiff (𝓡 n) (𝓡 1) ∞ χ := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  let E := EuclideanSpace ℝ (Fin n)
  let ψ : G → ℂ := fun x => χ x
  have hψ : Continuous ψ := continuous_subtype_val.comp hχ
  have hψone : ψ 1 = 1 := by simp [ψ]
  have hψmul (x y : G) : ψ (x * y) = ψ x * ψ y := by simp [ψ]
  have hN : {x : G | 0 < (ψ x).re} ∈ 𝓝 (1 : G) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hψ)).mem_nhds (by simp [hψone])
  obtain ⟨φ, _, hφpos⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (1 : G)).mem_iff.mp hN
  let c := ∫ y, (φ y : ℂ) * ψ y ∂μ
  have hci : Integrable (fun y => (φ y : ℂ) * ψ y) μ :=
    ((Complex.continuous_ofReal.comp φ.contMDiff.continuous).mul hψ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : c ≠ 0 := by
    have hRe (y : G) : ((φ y : ℂ) * ψ y).re = φ y * (ψ y).re := by simp
    have hcpos : 0 < ∫ y, φ y * (ψ y).re ∂μ := by
      have hcontinuous := φ.contMDiff.continuous.mul (Complex.continuous_re.comp hψ)
      refine integral_pos_of_integrable_nonneg_nonzero (x := (1 : G)) hcontinuous
        (hcontinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ ?_
      · intro y
        by_cases hy : φ y = 0
        · simp [hy]
        · exact mul_nonneg φ.nonneg (hφpos (subset_closure hy)).le
      · simp [φ.eq_one, hψone]
    intro hz
    apply hcpos.ne'
    simp_rw [← hRe]
    exact (Complex.reCLM.integral_comp_comm hci).trans (by change Complex.reCLM c = 0; simp [hz])
  let chart := chartAt E (1 : G)
  let a := chart 1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (chart.open_target.mem_nhds (chart.map_source (mem_chart_source E (1 : G))))
  let β : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let t (x : E) := a + β x • (x - a)
  have ht : ContDiff ℝ ∞ t := contDiff_const.add (β.contDiff.smul (contDiff_id.sub contDiff_const))
  have htmap (x : E) : t x ∈ chart.target := by
    apply hball
    change t x ∈ ball a r
    by_cases hx : β x = 0
    · simpa [t, hx] using mem_ball_self (x := a) hr
    · have hx' : x ∈ ball a r := by
        change x ∈ ball a β.rOut
        rw [← β.support_eq]
        exact hx
      rw [mem_ball_iff_norm] at hx' ⊢
      simp only [t, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt hx'
  let g := chart.symm ∘ t
  have hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g :=
    contMDiffOn_univ.mp ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := (1 : G))).comp
      ht.contMDiff.contMDiffOn (fun x _ => htmap x))
  let F (x : E) (y : G) := φ ((g x)⁻¹ * y)
  have hF : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞ (Function.uncurry F) :=
    φ.contMDiff.comp ((hg.comp contMDiff_fst).inv.mul contMDiff_snd)
  have hR : ContDiff ℝ ∞ (fun x => ∫ y, (ψ y).re • F x y ∂μ) :=
    contDiff_infty.mpr fun k =>
      smoothWeightedIntegral (𝓡 n) μ (fun y => (ψ y).re) (Complex.continuous_re.comp hψ) F hF k
  have hI : ContDiff ℝ ∞ (fun x => ∫ y, (ψ y).im • F x y ∂μ) :=
    contDiff_infty.mpr fun k =>
      smoothWeightedIntegral (𝓡 n) μ (fun y => (ψ y).im) (Complex.continuous_im.comp hψ) F hF k
  let J (x : E) := ∫ y, (F x y : ℂ) * ψ y ∂μ
  have hJ : ContDiff ℝ ∞ J := by
    have heq (x : E) :
        J x = (↑(∫ y, (ψ y).re • F x y ∂μ) : ℂ) + (↑(∫ y, (ψ y).im • F x y ∂μ) : ℂ) * Complex.I := by
      have hint : Integrable (fun y => (F x y : ℂ) * ψ y) μ := by
        apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        exact (Complex.continuous_ofReal.comp
          (hF.continuous.comp (continuous_const.prodMk continuous_id))).mul hψ
      apply Complex.ext
      · change Complex.reCLM (J x) = _
        rw [show Complex.reCLM (J x) = ∫ y, ((F x y : ℂ) * ψ y).re ∂μ from
          (Complex.reCLM.integral_comp_comm hint).symm]
        simp [smul_eq_mul, mul_comm]
      · change Complex.imCLM (J x) = _
        rw [show Complex.imCLM (J x) = ∫ y, ((F x y : ℂ) * ψ y).im ∂μ from
          (Complex.imCLM.integral_comp_comm hint).symm]
        simp [smul_eq_mul, mul_comm]
    rw [show J = _ from funext heq]
    exact (Complex.ofRealCLM.contDiff.comp hR).add ((Complex.ofRealCLM.contDiff.comp hI).mul contDiff_const)
  have heq (x : E) : J x = ψ (g x) * c := by
    calc
      J x = ∫ y, (F x (g x * y) : ℂ) * ψ (g x * y) ∂μ :=
        (integral_mul_left_eq_self (fun y => (F x y : ℂ) * ψ y) (g x)).symm
      _ = ∫ y, ψ (g x) • ((φ y : ℂ) * ψ y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [hψmul]
        simp only [F, inv_mul_cancel_left, smul_eq_mul]
        ring
      _ = ψ (g x) * c := by rw [integral_smul]; rfl
  have hψg : ContDiff ℝ ∞ (ψ ∘ g) := by
    have heq' : ψ ∘ g = fun x => J x * c⁻¹ := by
      funext x
      rw [heq, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      rfl
    rw [heq']
    exact hJ.mul contDiff_const
  have hloc : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℂ)) ∞ ψ 1 := by
    have hcomp : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℂ)) ∞ ((ψ ∘ g) ∘ chart) 1 :=
      hψg.contMDiff.contMDiffAt.comp _ (contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds E (1 : G)))
    apply hcomp.congr_of_eventuallyEq
    have hb : ball a β.rIn ∈ 𝓝 a := ball_mem_nhds _ β.rIn_pos
    filter_upwards [chart_source_mem_nhds E (1 : G),
      (chart.continuousAt (mem_chart_source E (1 : G))).preimage_mem_nhds hb] with x hx hxb
    have hβ := β.one_of_mem_closedBall (ball_subset_closedBall hxb)
    simp only [Function.comp_apply, g, t, hβ, one_smul, add_sub_cancel]
    rw [chart.left_inv hx]
  have hglobal : ContMDiff (𝓡 n) (𝓘(ℝ, ℂ)) ∞ ψ := by
    intro x
    have ht' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun y : G => x⁻¹ * y) x :=
      (contMDiff_const.mul contMDiff_id).contMDiffAt
    have hloc' : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℂ)) ∞ (fun y => ψ (x⁻¹ * y)) x :=
      hloc.comp_of_eq ht' (inv_mul_cancel x)
    have hh := ((ContinuousLinearMap.mul ℝ ℂ) (ψ x)).contDiff.contMDiff.contMDiffAt.comp x hloc'
    convert hh using 1
    funext y
    change ψ y = ψ x * ψ (x⁻¹ * y)
    rw [← hψmul, mul_inv_cancel_left]
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact hglobal.codRestrict_sphere (fun x => (χ x).property)

private theorem centralCharacter
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    [CompactSpace G] (i : Circle →* G)
    (hi : ContMDiff (𝓡 1) (𝓡 n) ∞ i) (hinj : Function.Injective i)
    (hcentral : i.range ≤ Subgroup.center G) :
    ∃ (χ : G →* Circle) (d : ℕ), 0 < d ∧
      ContMDiff (𝓡 n) (𝓡 1) ∞ χ ∧ ∀ z : Circle, χ (i z) = z ^ d := by
  obtain ⟨χ, d, hd, hχ, hpow⟩ := continuousCentralCharacter (n := n) i hi.continuous hinj hcentral
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  letI : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) G
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  exact ⟨χ, d, hd, smoothCircleCharacter μ χ hχ, hpow⟩

/- Use the regular function as the first coordinate and a linear projection for the rest. -/
private theorem regularSliceChart
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U)
    (s : EuclideanSpace ℝ (Fin n) → ℝ) (hs : ContDiffOn ℝ ∞ s U)
    (v : EuclideanSpace ℝ (Fin n)) (hv : (fderiv ℝ s a) v = 1) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin m))),
      a ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x, (e x).1 = s x := by
  let E := EuclideanSpace ℝ (Fin n)
  let D := fderiv ℝ s a
  let K := D.ker
  let m := Module.finrank ℝ K
  let B := EuclideanSpace ℝ (Fin m)
  let L : K ≃L[ℝ] B := (stdOrthonormalBasis ℝ K).repr.toContinuousLinearEquiv
  let P : E →L[ℝ] K := (ContinuousLinearMap.id ℝ E - (toSpanSingleton ℝ v).comp D).codRestrict K
    (fun x => by
      change D (x - D x • v) = 0
      simp [hv, D])
  have hP (x : E) : (P x : E) = x - D x • v := rfl
  have hPv : P v = 0 := Subtype.ext (by simp [hP, D, hv])
  have hPsub (w : K) : P (w : E) = w := by
    apply Subtype.ext
    have hw : D (w : E) = 0 := w.property
    simp [hP, hw]
  let R : E →L[ℝ] B := L.toContinuousLinearMap.comp P
  let A := U ∩ (fun x => (fderiv ℝ s x) v) ⁻¹' ({0} : Set ℝ)ᶜ
  have hEval : ContinuousOn (fun x => (fderiv ℝ s x) v) U :=
    (hs.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hA : IsOpen A := hEval.isOpen_inter_preimage hU isOpen_compl_singleton
  have haA : a ∈ A := ⟨ha, by change (fderiv ℝ s a) v ≠ 0; simp [hv]⟩
  let F (x : E) := (s x, R x)
  have hF : ContDiffOn ℝ ∞ F U := hs.prodMk R.contDiff.contDiffOn
  have hBij (x : E) (hx : x ∈ A) : Function.Bijective ((fderiv ℝ s x).prod R) := by
    let D' := fderiv ℝ s x
    have hv' : D' v ≠ 0 := hx.2
    constructor
    · intro y z heq
      have h₁ : D' (y - z) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Prod.fst heq
      have h₂ : P (y - z) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact L.injective (congrArg Prod.snd heq)
      have h₃ : y - z = D (y - z) • v :=
        sub_eq_zero.mp ((hP _).symm.trans (by rw [h₂]; rfl))
      rw [h₃, map_smul, smul_eq_mul, mul_eq_zero] at h₁
      exact sub_eq_zero.mp (by rw [h₃, h₁.resolve_right hv', zero_smul])
    · rintro ⟨r, b⟩
      let w := L.symm b
      let t := (r - D' (w : E)) / D' v
      refine ⟨(w : E) + t • v, Prod.ext ?_ ?_⟩
      · change D' ((w : E) + t • v) = r
        simp only [map_add, map_smul, smul_eq_mul, t, div_mul_cancel₀ _ hv']
        ring
      · change L (P ((w : E) + t • v)) = b
        rw [map_add, map_smul, hPv, smul_zero, add_zero, hPsub]
        exact L.apply_symm_apply b
  let equ (x : E) (hx : x ∈ A) : E ≃L[ℝ] ℝ × B :=
    (LinearEquiv.ofBijective ((fderiv ℝ s x).prod R).toLinearMap (hBij x hx)).toContinuousLinearEquiv
  have hD (x : E) (hx : x ∈ A) : HasFDerivAt F (equ x hx : E →L[ℝ] ℝ × B) x := by
    have hsd := ((hs.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
    exact hsd.prodMk R.hasFDerivAt
  let e := (hF.contDiffAt (hU.mem_nhds ha)).toOpenPartialHomeomorph F (hD a haA) (by simp)
  have hea : a ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  let e' := e.restr A
  have he' : e'.source = e.source ∩ A := e.restr_source' A hA
  have heU : e'.source ⊆ U := fun x hx => ((he' ▸ hx : x ∈ e.source ∩ A).2).1
  refine ⟨m, e', he'.symm ▸ ⟨hea, haA⟩, heU, hF.mono heU, ?_, fun _ => rfl⟩
  intro y hy
  have hy' : y ∈ e.target := (e'.map_target hy : e.symm y ∈ e'.source) |> fun h => e.map_source
    ((he' ▸ h : e.symm y ∈ e.source ∩ A).1) |> fun h => by
      exact e'.right_inv hy ▸ h
  have hxy : e.symm y ∈ A := (he' ▸ e'.map_target hy : e.symm y ∈ e.source ∩ A).2
  exact (e.contDiffAt_symm hy' (hD _ hxy) (hF.contDiffAt (hU.mem_nhds hxy.1))).contDiffWithinAt

/- Restrict the ambient product charts to the slice with first coordinate zero. -/
private theorem subgroupFromSliceCharts
    {n m : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    (S : Subgroup G)
    (e : S → OpenPartialHomeomorph G (ℝ × EuclideanSpace ℝ (Fin m)))
    (hx : ∀ x : S, (x : G) ∈ (e x).source)
    (hf : ∀ x : S, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ (e x) (e x).source)
    (hg : ∀ x : S, ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
      (e x).symm (e x).target)
    (hmem : ∀ (x : S) (g : G), g ∈ (e x).source → (g ∈ S ↔ (e x g).1 = 0)) :
    ∃ chart : ChartedSpace (EuclideanSpace ℝ (Fin m)) S,
      letI := chart
      LieGroup (𝓡 m) ∞ S ∧ ContMDiff (𝓡 m) (𝓡 n) ∞ (S.subtype : S → G) := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let j (w : E) : ℝ × E := (0, w)
  have hj : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ j := (contDiff_const.prodMk contDiff_id).contMDiff
  let t (x : S) := j ⁻¹' (e x).target
  let k (x : S) (w : E) : S :=
    if hw : w ∈ t x then
      ⟨(e x).symm (j w), (hmem x _ ((e x).map_target hw)).2 (by rw [(e x).right_inv hw])⟩
    else 1
  have hk (x : S) (w : E) (hw : w ∈ t x) :
      (k x w : G) = (e x).symm (j w) := by simp [k, hw]
  have hjf (x : S) (y : S) (hy : (y : G) ∈ (e x).source) :
      j (e x y).2 = e x y := Prod.ext ((hmem x y hy).1 y.property).symm rfl
  let C (x : S) : OpenPartialHomeomorph S E :=
    { toFun := fun y => (e x y).2
      invFun := k x
      source := Subtype.val ⁻¹' (e x).source
      target := t x
      map_source' := by
        intro y hy
        change j (e x y).2 ∈ (e x).target
        rw [hjf x y hy]
        exact (e x).map_source hy
      map_target' := by
        intro w hw
        change (k x w : G) ∈ (e x).source
        rw [hk x w hw]
        exact (e x).map_target hw
      left_inv' := by
        intro y hy
        have ht : (e x y).2 ∈ t x := by
          change j (e x y).2 ∈ (e x).target
          rw [hjf x y hy]
          exact (e x).map_source hy
        apply Subtype.ext
        rw [hk x _ ht, hjf x y hy, (e x).left_inv hy]
      right_inv' := by
        intro w hw
        rw [hk x w hw, (e x).right_inv hw]
      continuousOn_toFun :=
        continuous_snd.comp_continuousOn ((e x).continuousOn.comp continuous_subtype_val.continuousOn
          (fun _ h => h))
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        exact ((e x).symm.continuousOn.comp hj.continuous.continuousOn (fun _ h => h)).congr
          (fun w hw => hk x w hw)
      open_source := (e x).open_source.preimage continuous_subtype_val
      open_target := (e x).open_target.preimage hj.continuous }
  let chart : ChartedSpace E S :=
    { atlas := range C
      chartAt := C
      mem_chart_source := hx
      chart_mem_atlas := fun x => mem_range_self x }
  letI := chart
  have htransition (x y : S) :
      ContDiffOn ℝ ∞ ((C x).symm.trans (C y)) ((C x).symm.trans (C y)).source := by
    let A := ((C x).symm.trans (C y)).source
    have hA (w : E) (hw : w ∈ A) : w ∈ t x ∧ (k x w : G) ∈ (e y).source := hw
    have hg' : ContMDiffOn (𝓡 m) (𝓡 n) ∞ ((e x).symm ∘ j) A :=
      (hg x).comp hj.contMDiffOn (fun w hw => (hA w hw).1)
    have hf' := (hf y).comp hg' (show MapsTo ((e x).symm ∘ j) A (e y).source from by
      intro w hw
      change (e x).symm (j w) ∈ (e y).source
      rw [← hk x w (hA w hw).1]
      exact (hA w hw).2)
    apply ((contMDiffOn_prod_module_iff _).mp hf').2.contDiffOn.congr
    intro w hw
    change (e y (k x w)).2 = (e y ((e x).symm (j w))).2
    rw [hk x w (hA w hw).1]
  letI : HasGroupoid S (contDiffGroupoid ∞ (𝓡 m)) := by
    unfold contDiffGroupoid
    apply hasGroupoid_of_pregroupoid
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    change ContDiffOn ℝ ∞ ((C x).symm.trans (C y))
      (((C x).symm.trans (C y)).source ∩ range (id : E → E))
    simpa using htransition x y
  letI : IsManifold (𝓡 m) ∞ S := IsManifold.mk' (𝓡 m) ∞ S
  have hsub : ContMDiff (𝓡 m) (𝓡 n) ∞ (S.subtype : S → G) := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
    change ContMDiffAt (𝓡 m) (𝓡 n) ∞ (fun w => (k x w : G)) (C x x)
    have hct : C x x ∈ t x := (C x).map_source (hx x)
    have hlocal : ContMDiffOn (𝓡 m) (𝓡 n) ∞ ((e x).symm ∘ j) (t x) :=
      (hg x).comp hj.contMDiffOn (fun _ h => h)
    have hbase := hlocal.contMDiffAt ((C x).open_target.mem_nhds hct)
    apply hbase.congr_of_eventuallyEq
    filter_upwards [(C x).open_target.mem_nhds hct] with w hw
    exact hk x w hw
  have hcorestrict {X : Type u} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {B : Type} [TopologicalSpace B] [TopologicalSpace X] [ChartedSpace B X]
      (I : ModelWithCorners ℝ D B) (f : X → S)
      (hs : ContMDiff I (𝓡 n) ∞ (fun x => (f x : G))) : ContMDiff I (𝓡 m) ∞ f := by
    intro x
    rw [contMDiffAt_iff_target]
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hs x).continuousAt, ?_⟩
    change ContMDiffAt I (𝓡 m) ∞ (fun y => (e (f x) (f y)).2) x
    have hs' : ContMDiffAt (𝓡 n) (𝓡 m) ∞ (fun g : G => (e (f x) g).2) (f x : G) :=
      ((contMDiffOn_prod_module_iff _).mp (hf (f x))).2.contMDiffAt
        ((e (f x)).open_source.mem_nhds (hx (f x)))
    exact ContMDiffAt.comp (f := fun y => (f y : G)) (g := fun g : G => (e (f x) g).2)
      x hs' (hs x)
  refine ⟨chart, ?_, hsub⟩
  exact
    { contMDiff_mul := hcorestrict ((𝓡 m).prod (𝓡 m)) (fun p : S × S => p.1 * p.2)
        ((hsub.comp contMDiff_fst).mul (hsub.comp contMDiff_snd))
      contMDiff_inv := hcorestrict (𝓡 m) (fun x : S => x⁻¹) hsub.inv }

private theorem kernelCharts
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    (i : Circle →* G) (hi : ContMDiff (𝓡 1) (𝓡 n) ∞ i)
    (χ : G →* Circle) (hχ : ContMDiff (𝓡 n) (𝓡 1) ∞ χ)
    (d : ℕ) (hd : 0 < d) (hpow : ∀ z : Circle, χ (i z) = z ^ d) :
    ∃ (m : ℕ) (chart : ChartedSpace (EuclideanSpace ℝ (Fin m)) χ.ker),
      letI := chart
      LieGroup (𝓡 m) ∞ χ.ker ∧
        ContMDiff (𝓡 m) (𝓡 n) ∞ (χ.ker.subtype : χ.ker → G) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  let E := EuclideanSpace ℝ (Fin n)
  let c := chartAt E (1 : G)
  let a := c 1
  have h1 : (1 : G) ∈ c.source := mem_chart_source E 1
  have hat : a ∈ c.target := c.map_source h1
  let ψ (g : G) : ℂ := χ g
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hψ : ContMDiff (𝓡 n) (𝓘(ℝ, ℂ)) ∞ ψ :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hχ
  let f (g : G) : ℝ := (ψ g).im
  have hf : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f := Complex.imCLM.contDiff.contMDiff.comp hψ
  let U := c.target ∩ (fun x => (ψ (c.symm x)).re) ⁻¹' Set.Ioi (0 : ℝ)
  have hRe : ContinuousOn (fun x => (ψ (c.symm x)).re) c.target :=
    (Complex.continuous_re.comp hψ.continuous).comp_continuousOn c.symm.continuousOn
  have hU : IsOpen U := hRe.isOpen_inter_preimage c.open_target isOpen_Ioi
  have ha : a ∈ U := ⟨hat, by change 0 < (ψ (c.symm (c 1))).re; simp [ψ, c.left_inv h1]⟩
  have hcf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c c.source := contMDiffOn_chart
  have hcg : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target := contMDiffOn_chart_symm
  let s := f ∘ c.symm
  have hs : ContDiffOn ℝ ∞ s U := (hf.comp_contMDiffOn hcg).contDiffOn.mono
    inter_subset_left
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  let p (t : ℝ) := c (i (Circle.exp t))
  have hp0 : p 0 = a := by simp [p, a]
  have hpath : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun t : ℝ => i (Circle.exp t)) :=
    hi.comp contMDiff_circleExp
  have hp : ContDiffAt ℝ ∞ p 0 :=
    ((hcf.contMDiffAt (c.open_source.mem_nhds h1)).comp_of_eq hpath.contMDiffAt
      (by simp)).contDiffAt
  have hfpath : (s ∘ p) =ᶠ[𝓝 (0 : ℝ)] (fun t => Real.sin ((d : ℝ) * t)) := by
    have hn : ∀ᶠ t : ℝ in 𝓝 0, i (Circle.exp t) ∈ c.source := by
      apply hpath.continuous.continuousAt.preimage_mem_nhds
      simpa using c.open_source.mem_nhds h1
    filter_upwards [hn] with t ht
    change (ψ (c.symm (c (i (Circle.exp t))))).im = _
    rw [c.left_inv ht]
    change ((χ (i (Circle.exp t)) : Circle) : ℂ).im = _
    rw [hpow, ← Circle.exp_natCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hsin : HasDerivAt (fun t : ℝ => Real.sin ((d : ℝ) * t)) (d : ℝ) 0 := by
    simpa only [Function.comp_def, Real.cos_zero, one_mul] using
      (Real.hasDerivAt_sin 0).comp_of_eq 0
        (hasDerivAt_const_mul (x := (0 : ℝ)) (d : ℝ)) (by simp)
  have hD := ((hs.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hpD := (hp.differentiableAt (by simp)).hasDerivAt
  have hv' : (fderiv ℝ s a) (deriv p 0) = (d : ℝ) :=
    (hD.comp_hasDerivAt_of_eq 0 hpD hp0.symm).unique (hsin.congr_of_eventuallyEq hfpath)
  let v : E := (d : ℝ)⁻¹ • deriv p 0
  have hv : (fderiv ℝ s a) v = 1 := by simp [v, hv', hdR]
  obtain ⟨m, e, he1, heU, hef, heg, hecoord⟩ := regularSliceChart hU ha s hs v hv
  let b := c.trans e
  have hb1 : (1 : G) ∈ b.source := ⟨h1, he1⟩
  have hbf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))) ∞ b b.source :=
    hef.contMDiffOn.comp (hcf.mono (fun _ h => h.1)) (fun _ h => h.2)
  have hbg : ContMDiffOn (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))) (𝓡 n) ∞ b.symm b.target :=
    hcg.comp (heg.contMDiffOn.mono (fun _ h => h.1)) (fun _ h => h.2)
  have hfiber (g : G) (hg : g ∈ b.source) : g ∈ χ.ker ↔ (b g).1 = 0 := by
    change g ∈ χ.ker ↔ (e (c g)).1 = 0
    rw [hecoord]
    change g ∈ χ.ker ↔ (ψ (c.symm (c g))).im = 0
    rw [c.left_inv hg.1]
    have hpos : 0 < (ψ (c.symm (c g))).re := (heU hg.2).2
    rw [c.left_inv hg.1] at hpos
    change χ g = 1 ↔ (ψ g).im = 0
    constructor
    · intro h
      change ((χ g : Circle) : ℂ).im = 0
      simp [h]
    · intro h
      have hnorm : Complex.normSq (ψ g) = 1 := Circle.normSq_coe (χ g)
      rw [Complex.normSq_apply, h, mul_zero, add_zero] at hnorm
      apply Circle.ext
      apply Complex.ext
      · change (ψ g).re = (1 : ℂ).re
        simp only [Complex.one_re]
        exact (mul_self_inj hpos.le zero_le_one).mp (by simpa using hnorm)
      · exact h
  let t (x : χ.ker) := (Homeomorph.mulLeft (x : G)⁻¹).toOpenPartialHomeomorph
  let b' (x : χ.ker) := (t x).trans b
  have htf (x : χ.ker) : ContMDiff (𝓡 n) (𝓡 n) ∞ (t x) :=
    contMDiff_const.mul contMDiff_id
  have htg (x : χ.ker) : ContMDiff (𝓡 n) (𝓡 n) ∞ (t x).symm := by
    change ContMDiff (𝓡 n) (𝓡 n) ∞ (fun g : G => (x : G)⁻¹⁻¹ * g)
    exact contMDiff_const.mul contMDiff_id
  have hbx (x : χ.ker) : (x : G) ∈ (b' x).source :=
    ⟨mem_univ _, by change (x : G)⁻¹ * (x : G) ∈ b.source; simpa using hb1⟩
  obtain ⟨chart, hg, hsub⟩ :=
    subgroupFromSliceCharts χ.ker b' hbx
      (fun x => hbf.comp (htf x).contMDiffOn (fun _ h => h.2))
      (fun x => (htg x).comp_contMDiffOn (hbg.mono (fun _ h => h.1)))
      (by
        intro x g hg
        change g ∈ χ.ker ↔ (b ((x : G)⁻¹ * g)).1 = 0
        have hbg' : (x : G)⁻¹ * g ∈ b.source := hg.2
        rw [← hfiber ((x : G)⁻¹ * g) hbg']
        change χ g = 1 ↔ χ ((x : G)⁻¹ * g) = 1
        rw [map_mul, map_inv, show χ (x : G) = 1 from x.property, inv_one, one_mul])
  exact ⟨m, chart, hg, hsub⟩

theorem OMA.solution : type_of% @OMA.S_mo_475824.main := by
  intro n G _ _ _ _ _ _ _ i hi hinj hcentral
  obtain ⟨χ, d, hd, hχ, hpow⟩ := centralCharacter i hi hinj hcentral
  obtain ⟨m, chart, hLie, hsub⟩ := kernelCharts i hi χ hχ d hd hpow
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) χ.ker := chart
  letI : LieGroup (𝓡 m) ∞ χ.ker := hLie
  have hclosed : IsClosed (χ.ker : Set G) :=
    isClosed_eq hχ.continuous continuous_const
  letI : CompactSpace χ.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  let q : Circle × χ.ker →* G :=
    { toFun := fun p => i p.1 * p.2
      map_one' := by simp
      map_mul' := by
        intro x y
        have hc := Subgroup.mem_center_iff.mp (hcentral ⟨y.1, rfl⟩) (x.2 : G)
        change i (x.1 * y.1) * ((x.2 : G) * (y.2 : G)) =
          (i x.1 * (x.2 : G)) * (i y.1 * (y.2 : G))
        rw [map_mul, mul_assoc, ← mul_assoc (i y.1), ← hc]
        simp only [mul_assoc] }
  have hq : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 n) ∞ q :=
    (hi.comp contMDiff_fst).mul (hsub.comp contMDiff_snd)
  have hfirst : Function.Injective (fun z : q.ker => (z : Circle × χ.ker).1) := by
    intro x y hxy
    have hx : i (x : Circle × χ.ker).1 * ((x : Circle × χ.ker).2 : G) = 1 := x.property
    have hy : i (y : Circle × χ.ker).1 * ((y : Circle × χ.ker).2 : G) = 1 := y.property
    change (x : Circle × χ.ker).1 = (y : Circle × χ.ker).1 at hxy
    rw [hxy] at hx
    exact Subtype.ext (Prod.ext hxy (Subtype.ext (mul_left_cancel (hx.trans hy.symm))))
  have hroot (z : q.ker) : (z : Circle × χ.ker).1 ^ d = (1 : Circle) := by
    have hz : i (z : Circle × χ.ker).1 * ((z : Circle × χ.ker).2 : G) = 1 := z.property
    have hc : χ ((z : Circle × χ.ker).2 : G) = 1 := (z : Circle × χ.ker).2.property
    simpa only [map_mul, map_one, hpow, hc, mul_one] using congrArg χ hz
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let root : q.ker → rootsOfUnity d ℂ := fun z =>
    ⟨Circle.toUnits (z : Circle × χ.ker).1,
      (mem_rootsOfUnity d _).2 (by rw [← map_pow, hroot, map_one])⟩
  have hfinite : Finite q.ker := Finite.of_injective root (by
    intro x y hxy
    apply hfirst
    apply Circle.ext
    exact congrArg (fun w : rootsOfUnity d ℂ => ((w : ℂˣ) : ℂ)) hxy)
  refine ⟨m, χ.ker, inferInstance, inferInstance, chart, inferInstance, hLie, inferInstance,
    q, hq, ?_, hfinite, hfirst, ?_⟩
  · intro g
    obtain ⟨t, ht⟩ := Circle.exp_surjective (χ g)
    let z := Circle.exp (t / (d : ℝ))
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have hz : χ (i z) = χ g := by
      rw [hpow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hdR, ht]
    have hh : χ ((i z)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hz, inv_mul_cancel]
    exact ⟨(z, ⟨(i z)⁻¹ * g, hh⟩), by change i z * ((i z)⁻¹ * g) = g; simp⟩
  · have hcomp : q.comp (MonoidHom.inl Circle χ.ker) = i := by
      ext z
      change i z * 1 = i z
      exact mul_one _
    rw [hcomp]
