import OMAStatements.S_mo_352985

/- Crux: precise change of Hausdorff density on the approximate tangent plane.
For all natural numbers n and j, all Hausdorff second-countable smooth n-manifolds M
with their Borel measurable space, all smooth Riemannian metrics g and g' on M,
and all sets A ⊆ M that are null measurable for μ = metricHausdorff g j and
have a countable rectifiable cover for μ, there is a Borel measurable
d : M → ℝ≥0 such that
  (metricHausdorff g' j).restrict A = (μ.restrict A).withDensity (fun x ↦ ↑(d x)),
and for μ.restrict A almost every x, for every v : Fin j → Space n,
if g.inner x (v i) (v k) = (if i = k then 1 else 0) for all i and k,
and IsApproximateTangent A x v, then
  (d x : ℝ) = Real.sqrt (Matrix.det (fun i k ↦ g'.inner x (v i) (v k))).
-/

open OMA.S_mo_352985
open Bundle Manifold Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix NNReal Topology

noncomputable section

variable {n j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (Model n) ∞ M] [SecondCountableTopology M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

private abbrev bundleOf (g : Metric n M) :
    RiemannianBundle (TangentSpace (Model n) (M := M)) :=
  ⟨g.toRiemannianMetric⟩

private theorem continuousBundleOf (g : Metric n M) :
    letI := bundleOf g
    IsContinuousRiemannianBundle (Space n) (TangentSpace (Model n) (M := M)) :=
  letI := bundleOf g
  ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩

private theorem wedge_eq_det_smul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (b : Module.Basis (Fin j) ℝ E)
    (f : E [⋀^Fin j]→ₗ[ℝ] F) (v : Fin j → E) :
    f v = b.det v • f b := by
  let L := LinearMap.toSpanSingleton ℝ F (f b)
  have hf : f = L.compAlternatingMap b.det := by
    refine b.ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin j) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (b ∘ σ) = (L.compAlternatingMap b.det) (b ∘ σ)
    rw [LinearMap.compAlternatingMap_apply, AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [Module.Basis.det_self, L]
  exact congrArg (fun F : E [⋀^Fin j]→ₗ[ℝ] _ ↦ F v) hf

private theorem orthonormalize_frame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : Fin j → E) (hv : LinearIndependent ℝ v) :
    let J := Real.sqrt (Matrix.gram ℝ v).det
    0 < J ∧ ∃ w : Fin j → E,
      Orthonormal ℝ w ∧ Submodule.span ℝ (range w) = Submodule.span ℝ (range v) ∧
      (J⁻¹ • exteriorPower.ιMulti ℝ j v = exteriorPower.ιMulti ℝ j w ∨
        J⁻¹ • exteriorPower.ιMulti ℝ j v = -exteriorPower.ιMulti ℝ j w) := by
  let P := Submodule.span ℝ (range v)
  have hdim : Module.finrank ℝ P = j := by simp [P, finrank_span_eq_card hv]
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  let V (i : Fin j) : P := ⟨v i, Submodule.subset_span (mem_range_self i)⟩
  let w := P.subtype ∘ b
  let B := b.toBasis.toMatrix V
  have hgram : Matrix.gram ℝ v = Bᵀ * B := by
    have hm : Matrix.gram ℝ v = Matrix.gram ℝ V := rfl
    rw [hm, Matrix.gram_eq_conjTranspose_mul b V]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1 <;> (ext i k; simp [B, Module.Basis.toMatrix_apply, b.coe_toBasis_repr_apply])
  have hdet : (Matrix.gram ℝ v).det = B.det ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have hJ : Real.sqrt (Matrix.gram ℝ v).det = |B.det| := by
    rw [hdet, Real.sqrt_sq_eq_abs]
  have hd : B.det ≠ 0 := by
    have h0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv
    rw [hdet] at h0
    exact fun h ↦ h0 (by simp [h])
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp b.orthonormal
  have hspan : Submodule.span ℝ (range w) = P := by
    change Submodule.span ℝ (range (P.subtype ∘ b.toBasis)) = P
    rw [Set.range_comp, ← Submodule.map_span, b.toBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hwedge : exteriorPower.ιMulti ℝ j v = B.det • exteriorPower.ιMulti ℝ j w :=
    wedge_eq_det_smul b.toBasis ((exteriorPower.ιMulti ℝ j).compLinearMap P.subtype) V
  refine ⟨by rw [hJ]; exact abs_pos.mpr hd, w, hw, hspan, ?_⟩
  rw [hJ, hwedge, smul_smul]
  rcases lt_or_gt_of_ne hd with h | h
  · right
    rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hd, neg_one_smul]
  · left
    rw [abs_of_pos h, inv_mul_cancel₀ hd, one_smul]

private def frameVolume (g : Metric n M) (x : M) (v : Fin j → Space n) : ℝ :=
  Real.sqrt (Matrix.det (fun i k ↦ g.inner x (v i) (v k) : Matrix (Fin j) (Fin j) ℝ))

private def distanceOf (g : Metric n M) (x y : M) : ℝ≥0∞ :=
  letI := bundleOf g
  riemannianEDist (Model n) x y

private def speedOf (g : Metric n M) (x : M) (v : TangentSpace (Model n) x) : ℝ≥0∞ :=
  letI := bundleOf g
  ‖v‖ₑ

private def lengthOf (g : Metric n M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI := bundleOf g
  pathELength (Model n) γ a b

private theorem length_eq (g : Metric n M) (γ : ℝ → M) (a b : ℝ) :
    lengthOf g γ a b =
      ∫⁻ t in Icc a b, speedOf g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t 1) :=
  letI := bundleOf g
  pathELength_eq_lintegral_mfderiv_Icc

private theorem length_mono (g : Metric n M) (γ : ℝ → M) {a b c : ℝ} (h : b ≤ c) :
    lengthOf g γ a b ≤ lengthOf g γ a c :=
  letI := bundleOf g
  pathELength_mono le_rfl h

private theorem distance_le_length (g : Metric n M) {γ : ℝ → M} {a b : ℝ} {x y : M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc a b))
    (hx : γ a = x) (hy : γ b = y) (hab : a ≤ b) :
    distanceOf g x y ≤ lengthOf g γ a b :=
  letI := bundleOf g
  riemannianEDist_le_pathELength hγ hx hy hab

private theorem exists_short_path (g : Metric n M) {x y : M} {r : ℝ≥0∞}
    (hr : distanceOf g x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc 0 1) ∧
      lengthOf g γ 0 1 < r :=
  letI := bundleOf g
  exists_lt_of_riemannianEDist_lt hr

private abbrev tangentChart (p y : M) : TangentSpace (Model n) y →L[ℝ] Space n :=
  (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p).continuousLinearMapAt ℝ y

private abbrev tangentChartInv (p y : M) : Space n →L[ℝ] TangentSpace (Model n) y :=
  (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p).symmL ℝ y

private theorem tangentChart_left_inv {p y : M}
    (h : y ∈ (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p).baseSet)
    (v : TangentSpace (Model n) y) :
    tangentChartInv (n := n) p y (tangentChart (n := n) p y v) = v := by
  let e := (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p)
  change e.symmL ℝ y (e.continuousLinearMapAt ℝ y v) = v
  rw [← Trivialization.coe_continuousLinearEquivAt_eq' (R := ℝ) e h,
    ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e h]
  exact (e.continuousLinearEquivAt ℝ y h).symm_apply_apply v

private theorem eventual_forward_bound (g : Metric n M) (p : M) :
    ∃ C > (0 : ℝ≥0), ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (Model n) y,
      ‖tangentChart (n := n) p y v‖ₑ ≤ (C : ℝ≥0∞) * speedOf g y v := by
  letI := bundleOf g
  letI := continuousBundleOf g
  obtain ⟨C, hC, h⟩ := eventually_norm_trivializationAt_lt (Space n)
    (TangentSpace (Model n) (M := M)) p
  lift C to ℝ≥0 using hC.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with y hy v
  have hb : ‖tangentChart (n := n) p y‖ₑ ≤ (C : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (show ‖tangentChart (n := n) p y‖ ≤ (C : ℝ) from hy.le)
  refine (ContinuousLinearMap.le_opENorm (tangentChart (n := n) p y) v).trans ?_
  exact mul_le_mul_of_nonneg_right hb zero_le

private theorem eventual_backward_bound (g : Metric n M) (p : M) :
    ∃ C > (0 : ℝ≥0), ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (Model n) y,
      speedOf g y v ≤ (C : ℝ≥0∞) * ‖tangentChart (n := n) p y v‖ₑ := by
  letI := bundleOf g
  letI := continuousBundleOf g
  let e := (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p)
  obtain ⟨C, hC, h⟩ := eventually_norm_symmL_trivializationAt_lt (Space n)
    (TangentSpace (Model n) (M := M)) p
  lift C to ℝ≥0 using hC.le
  refine ⟨C, hC, ?_⟩
  have hp : e.baseSet ∈ 𝓝 p := e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)
  filter_upwards [h, hp] with y hy hy' v
  have hb : ‖tangentChartInv (n := n) p y‖ₑ ≤ (C : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (show ‖tangentChartInv (n := n) p y‖ ≤ (C : ℝ) from hy.le)
  calc
    speedOf g y v = ‖tangentChartInv (n := n) p y (tangentChart (n := n) p y v)‖ₑ :=
      congrArg (fun u ↦ speedOf g y u) (tangentChart_left_inv hy' v).symm
    _ ≤ ‖tangentChartInv (n := n) p y‖ₑ * ‖tangentChart (n := n) p y v‖ₑ :=
      ContinuousLinearMap.le_opENorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hb zero_le

private theorem eventual_speed_comparison (g g' : Metric n M) (p : M) :
    ∃ C > (0 : ℝ≥0), ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (Model n) y,
      speedOf g' y v ≤ (C : ℝ≥0∞) * speedOf g y v := by
  obtain ⟨C, hC, h⟩ := eventual_forward_bound g p
  obtain ⟨D, hD, h'⟩ := eventual_backward_bound g' p
  refine ⟨D * C, mul_pos hD hC, ?_⟩
  filter_upwards [h, h'] with y hy hy' v
  rw [ENNReal.coe_mul, mul_assoc]
  exact (hy' v).trans (by gcongr; exact hy v)

-- An almost minimizing path between sufficiently close points stays
-- in the neighborhood where the path comparison applies.
private theorem local_le_of_path_bound (g : Metric n M) (p : M) (C : ℝ≥0)
    (D : M → M → ℝ≥0∞) {S : Set M} (hS : S ∈ 𝓝 p)
    (hpath : ∀ {γ : ℝ → M}, ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc 0 1) →
      MapsTo γ (Icc 0 1) S → D (γ 0) (γ 1) ≤ (C : ℝ≥0∞) * lengthOf g γ 0 1) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, D x y ≤ (C : ℝ≥0∞) * distanceOf g x y := by
  letI := bundleOf g
  letI := continuousBundleOf g
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Space n) M
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (Model n) M
  have hg : ∀ x y : M, edist x y = distanceOf g x y := fun _ _ ↦ rfl
  have hgball : ∃ r > (0 : ℝ≥0∞), EMetric.ball p r ⊆ S :=
    EMetric.mem_nhds_iff.mp hS
  obtain ⟨r, hr, hball⟩ := hgball
  have hsum : Tendsto (fun s : ℝ≥0∞ ↦ s + s + s) (𝓝[>] 0) (𝓝 0) := by
    have hId : Tendsto (fun s : ℝ≥0∞ ↦ s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using (hId.add hId).add hId
  have hpositive : ∀ᶠ s : ℝ≥0∞ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδr⟩ := (hpositive.and ((tendsto_order.mp hsum).2 r hr)).exists
  refine ⟨EMetric.ball p δ, EMetric.ball_mem_nhds p hδ, ?_⟩
  intro x hx y hy
  have hxδ : edist x p < δ := hx
  have hyδ : edist y p < δ := hy
  have hxy : distanceOf g x y < δ + δ := by
    rw [← hg]
    exact (edist_triangle_right x y p).trans_lt (ENNReal.add_lt_add hxδ hyδ)
  suffices h : ∀ b > distanceOf g x y, D x y ≤ (C : ℝ≥0∞) * b by
    have E : (⨅ b : {b // distanceOf g x y < b}, (b : ℝ≥0∞)) = distanceOf g x y := by
      apply le_antisymm _ (le_iInf fun b ↦ b.2.le)
      exact le_of_forall_gt_imp_ge_of_dense fun b hb ↦ iInf_le _ (⟨b, hb⟩ : {b // distanceOf g x y < b})
    letI : Nonempty {b // distanceOf g x y < b} := ⟨⟨δ + δ, hxy⟩⟩
    calc
      _ ≤ ⨅ b : {b // distanceOf g x y < b}, (C : ℝ≥0∞) * b :=
        le_iInf (fun b ↦ h b b.2)
      _ = _ := by rw [← ENNReal.mul_iInf (by simp), E]
  intro b hb
  have hb' : distanceOf g x y < min b (δ + δ) := lt_min hb hxy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_short_path g hb'
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ EMetric.ball p r := by
    intro t ht
    have hle : distanceOf g x (γ t) ≤ lengthOf g γ 0 1 :=
      (distance_le_length g (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1).trans
        (length_mono g γ ht.2)
    have hδ' : edist (γ t) x < δ + δ := by
      rw [edist_comm, hg]
      exact hle.trans_lt (hlen.trans_le (min_le_right _ _))
    apply (edist_triangle _ x _).trans_lt
    exact (ENNReal.add_lt_add hδ' hxδ).trans hδr
  rw [← hγ0, ← hγ1]
  exact (hpath hγ (fun t ht ↦ hball (hstay t ht))).trans
    (mul_le_mul_of_nonneg_left (hlen.le.trans (min_le_left _ _)) zero_le)

private theorem eventual_distance_comparison (g g' : Metric n M) (p : M) :
    ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U,
      distanceOf g' x y ≤ (C : ℝ≥0∞) * distanceOf g x y := by
  obtain ⟨C, _, h⟩ := eventual_speed_comparison g g' p
  let S := {y | ∀ v : TangentSpace (Model n) y,
    speedOf g' y v ≤ (C : ℝ≥0∞) * speedOf g y v}
  have hpath {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc 0 1))
      (hstay : MapsTo γ (Icc 0 1) S) :
      distanceOf g' (γ 0) (γ 1) ≤ (C : ℝ≥0∞) * lengthOf g γ 0 1 := by
    apply (distance_le_length g' hγ rfl rfl zero_le_one).trans
    rw [length_eq, length_eq, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' measurableSet_Icc (fun t ht ↦ hstay ht _)
  obtain ⟨U, hU, hcomp⟩ := local_le_of_path_bound g p C (distanceOf g') (show S ∈ 𝓝 p from h) hpath
  exact ⟨U, hU, C, hcomp⟩

private abbrev emetricOf (g : Metric n M) : EMetricSpace M :=
  letI := bundleOf g
  letI := continuousBundleOf g
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Space n) M
  EMetricSpace.ofRiemannianMetric (Model n) M

private theorem local_measure_comparison (g g' : Metric n M) (p : M) :
    ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0,
      (metricHausdorff g' j).restrict U ≤ (C : ℝ≥0∞) • (metricHausdorff g j).restrict U := by
  obtain ⟨U, hU, C, hC⟩ := eventual_distance_comparison g g' p
  obtain ⟨V, hVU, hV, hp⟩ := mem_nhds_iff.mp hU
  let E := emetricOf g
  let E' := emetricOf g'
  have hLip : @LipschitzOnWith M M E.toPseudoEMetricSpace E'.toPseudoEMetricSpace C id V :=
    fun x hx y hy ↦ hC x (hVU hx) y (hVU hy)
  refine ⟨V, hV.mem_nhds hp, C ^ j, Measure.le_iff.mpr ?_⟩
  intro S hS
  rw [Measure.smul_apply, Measure.restrict_apply hS, Measure.restrict_apply hS]
  have hsub : S ∩ V ⊆ V := inter_subset_right
  have hLip' : @LipschitzOnWith M M E.toPseudoEMetricSpace E'.toPseudoEMetricSpace C id (S ∩ V) :=
    fun x hx y hy ↦ hLip (hsub hx) (hsub hy)
  have hh := @LipschitzOnWith.hausdorffMeasure_image_le M M E E' _ _ _ _
    C id (S ∩ V) hLip' (j : ℝ) (Nat.cast_nonneg _)
  rw [Set.image_id, ENNReal.rpow_natCast] at hh
  simp only [metricHausdorff, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.coe_pow, Measure.nnreal_smul_coe_apply, smul_eq_mul]
  rw [mul_left_comm ((C : ℝ≥0∞) ^ j)]
  exact mul_le_mul_of_nonneg_left hh zero_le

private theorem change_frame (g g' : Metric n M) (x : M) (v : Fin j → Space n)
    (hv : ∀ i k, g.inner x (v i) (v k) = if i = k then 1 else 0) :
    0 < frameVolume g' x v ∧ ∃ w : Fin j → Space n,
      (∀ i k, g'.inner x (w i) (w k) = if i = k then 1 else 0) ∧
      Submodule.span ℝ (range w) = Submodule.span ℝ (range v) ∧
      ((frameVolume g' x v)⁻¹ • exteriorPower.ιMulti ℝ j v =
        exteriorPower.ιMulti ℝ j w ∨
        (frameVolume g' x v)⁻¹ • exteriorPower.ιMulti ℝ j v =
        -exteriorPower.ιMulti ℝ j w) := by
  have hli : LinearIndependent ℝ v := by
    letI := bundleOf g
    let V : Fin j → TangentSpace (Model n) x := v
    have hv' : Orthonormal ℝ V := by
      rw [orthonormal_iff_ite]
      intro i k
      change g.inner x (v i) (v k) = _
      exact hv i k
    exact hv'.linearIndependent
  letI := bundleOf g'
  letI : FiniteDimensional ℝ (TangentSpace (Model n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Space n))
  let V : Fin j → TangentSpace (Model n) x := v
  obtain ⟨hpos, w, hw, hspan, hwedge⟩ := orthonormalize_frame V hli
  have hJ : frameVolume g' x v = Real.sqrt (Matrix.gram ℝ V).det := rfl
  rw [hJ]
  refine ⟨hpos, w, ?_, hspan, hwedge⟩
  intro i k
  exact orthonormal_iff_ite.mp hw i k

private theorem approx_of_span_eq {A : Set M} {x : M} {v w : Fin j → Space n}
    (h : Submodule.span ℝ (range w) = Submodule.span ℝ (range v))
    (hv : IsApproximateTangent A x v) : IsApproximateTangent A x w := by
  unfold IsApproximateTangent at hv ⊢
  dsimp only at hv ⊢
  have hD (u : Space n) :
      (mfderiv (Model n) (Model n) (chartAt (Space n) x) x) u = u := by
    exact DFunLike.congr_fun (mfderiv_extChartAt_self (I := Model n) (x := x)) u
  simpa only [hD, h] using hv

private theorem pair_smul (α : Space n [⋀^Fin j]→L[ℝ] ℝ)
    (a : ℝ) (v : Multivector n j) : pair α (a • v) = a * pair α v := by
  simp [pair]

private theorem absolutelyContinuous_of_locally_le_smul {μ ν : Measure M}
    (h : ∀ p : M, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, ν.restrict U ≤ (C : ℝ≥0∞) • μ.restrict U) :
    ν ≪ μ := by
  intro A hA
  have hlocal : ∀ p : M, ∃ U, p ∈ U ∧ IsOpen U ∧ ν (A ∩ U) = 0 := by
    intro p
    obtain ⟨U, hp, C, hC⟩ := h p
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hp
    refine ⟨V, hpV, hV, ?_⟩
    rw [← Measure.restrict_apply' hV.measurableSet]
    have hle := (Measure.restrict_mono_set ν hVU).trans hC
    have hn : μ.restrict U A = 0 :=
      (Measure.restrict_le_self (s := U)).absolutelyContinuous hA
    exact le_antisymm ((hle A).trans_eq (by simp [hn])) bot_le
  choose U hp hU hAU using hlocal
  obtain ⟨s, hs, hcover⟩ := isLindelof_univ.elim_countable_subcover U hU
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hp x⟩)
  have hsub : A ⊆ ⋃ p : s, A ∩ U p := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hx, hxp⟩
  letI : Countable s := hs.to_subtype
  exact measure_mono_null hsub (measure_iUnion_null fun p ↦ hAU p)

-- Measure chart displacements using the inner product at the chart center.
private def chartDistance (g : Metric n M) (p x y : M) : ℝ≥0∞ :=
  letI := bundleOf g
  edist (tangentChartInv (n := n) p p (extChartAt (Model n) p x))
    (tangentChartInv (n := n) p p (extChartAt (Model n) p y))

private theorem local_chart_lower (g : Metric n M) (p : M) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      chartDistance g p x y ≤ (C : ℝ≥0∞) * distanceOf g x y := by
  letI := bundleOf g
  letI := continuousBundleOf g
  let e := extChartAt (Model n) p
  let A : Space n →L[ℝ] TangentSpace (Model n) p := tangentChartInv (n := n) p p
  have hC' : (1 : ℝ) < C := hC
  have hbound := eventually_norm_symmL_trivializationAt_self_comp_lt (Space n)
    (TangentSpace (Model n) (M := M)) p hC'
  let S := (chartAt (Space n) p).source ∩
    {y | ‖A ∘L tangentChart (n := n) p y‖ < (C : ℝ)}
  have hS : S ∈ 𝓝 p := inter_mem (chart_source_mem_nhds _ _) hbound
  apply local_le_of_path_bound g p C (chartDistance g p) hS
  intro γ hγ hstay
  let η : ℝ → TangentSpace (Model n) p := A ∘ e ∘ γ
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace (Model n) p) 1 η (Icc 0 1) :=
    A.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.comp hγ (fun t ht ↦ (hstay ht).1))
  change edist (η 0) (η 1) ≤ _
  rw [edist_comm, edist_eq_enorm_sub]
  apply (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    (contMDiffOn_iff_contDiffOn.mp hη) zero_le_one).trans
  have hlen : lengthOf g γ 0 1 =
      ∫⁻ t in Icc (0 : ℝ) 1,
        speedOf g (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t 1) :=
    pathELength_eq_lintegral_mfderivWithin_Icc
  rw [hlen, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 1) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc zero_lt_one t ht
  let v := mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t 1
  have he : mfderivWithin 𝓘(ℝ, ℝ) (Model n) (e ∘ γ) (Icc 0 1) t =
      tangentChart (n := n) p (γ t) ∘L
        mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t := by
    unfold tangentChart
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n) (hstay ht).1]
    exact mfderiv_comp_mfderivWithin t (mdifferentiableAt_extChartAt (hstay ht).1)
      (hγ.mdifferentiableOn one_ne_zero t ht) hu
  have hD : derivWithin η (Icc 0 1) t = (A ∘L tangentChart (n := n) p (γ t)) v := by
    rw [← fderivWithin_derivWithin]
    have hc : ContDiffOn ℝ 1 (e ∘ γ) (Icc (0 : ℝ) 1) :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp hγ (fun q hq ↦ (hstay hq).1))
    have hd := (hc.differentiableOn one_ne_zero t ht).hasFDerivWithinAt
    have he' : fderivWithin ℝ (e ∘ γ) (Icc 0 1) t =
        tangentChart (n := n) p (γ t) ∘L mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t := by
      rw [← mfderivWithin_eq_fderivWithin]
      exact he
    have hcomp := (A.hasFDerivAt.comp_hasFDerivWithinAt t hd).fderivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
    change fderivWithin ℝ (A ∘ e ∘ γ) (Icc 0 1) t 1 = _
    rw [hcomp, he']
    rfl
  rw [hD]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact ENNReal.coe_le_coe.mpr (show ‖A ∘L tangentChart (n := n) p (γ t)‖₊ ≤ C from
    (hstay ht).2.le)

private theorem tangentChart_right_inv {p y : M}
    (h : y ∈ (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p).baseSet)
    (v : Space n) :
    tangentChart (n := n) p y (tangentChartInv (n := n) p y v) = v := by
  let e := (trivializationAt (Space n) (TangentSpace (Model n) (M := M)) p)
  change e.continuousLinearMapAt ℝ y (e.symmL ℝ y v) = v
  rw [← Trivialization.coe_continuousLinearEquivAt_eq' (R := ℝ) e h,
    ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e h]
  exact (e.continuousLinearEquivAt ℝ y h).apply_symm_apply v

private theorem local_chart_upper (g : Metric n M) (p : M) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      distanceOf g x y ≤ (C : ℝ≥0∞) * chartDistance g p x y := by
  letI := bundleOf g
  letI := continuousBundleOf g
  let e := extChartAt (Model n) p
  let A : Space n →L[ℝ] TangentSpace (Model n) p := tangentChartInv (n := n) p p
  let B : TangentSpace (Model n) p →L[ℝ] Space n := tangentChart (n := n) p p
  have hBA : ∀ v, B (A v) = v :=
    tangentChart_right_inv (FiberBundle.mem_baseSet_trivializationAt' p)
  have hC' : (1 : ℝ) < C := hC
  have hbound := eventually_norm_symmL_trivializationAt_comp_self_lt (Space n)
    (TangentSpace (Model n) (M := M)) p hC'
  let S := {y | ‖tangentChartInv (n := n) p y ∘L B‖ < (C : ℝ)}
  have hS : S ∈ 𝓝 p := hbound
  have htarget : e.target ∈ 𝓝 (e p) := extChartAt_target_mem_nhds p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem htarget (extChartAt_preimage_mem_nhds hS) :
      e.target ∩ e.symm ⁻¹' S ∈ 𝓝 (e p))
  let U := e.source ∩ e ⁻¹' Metric.ball (e p) r
  refine ⟨U, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), ?_⟩
  intro x hx y hy
  let η := ContinuousAffineMap.lineMap (R := ℝ) (e x) (e y)
  let γ : ℝ → M := e.symm ∘ η
  have hη : MapsTo η (Icc (0 : ℝ) 1) (e.target ∩ e.symm ⁻¹' S) := by
    intro t ht
    apply hball
    apply (convex_ball _ _).segment_subset hx.2 hy.2
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq] using lineMap_mem_segment ℝ (e x) (e y) ht
  have hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 η (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mpr η.contDiff.contDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm p).comp hη_smooth (fun t ht ↦ (hη ht).1)
  have hγ0 : γ 0 = x := by
    simpa only [γ, Function.comp_apply, η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero]
      using e.left_inv hx.1
  have hγ1 : γ 1 = y := by
    simpa only [γ, Function.comp_apply, η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_one]
      using e.left_inv hy.1
  apply (distance_le_length g hγ hγ0 hγ1 zero_le_one).trans
  have hlen : lengthOf g γ 0 1 =
      ∫⁻ t in Icc (0 : ℝ) 1,
        speedOf g (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t 1) :=
    pathELength_eq_lintegral_mfderivWithin_Icc
  have hdist : chartDistance g p x y = ‖A (e y - e x)‖ₑ := by
    change edist (A (e x)) (A (e y)) = _
    rw [edist_comm, edist_eq_enorm_sub, map_sub]
  have hconst (c : ℝ≥0∞) : ∫⁻ _ in Icc (0 : ℝ) 1, c = c := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  rw [hlen, hdist, ← hconst ((C : ℝ≥0∞) * ‖A (e y - e x)‖ₑ)]
  refine setLIntegral_mono' measurableSet_Icc ?_
  intro t ht
  have hηt : η t ∈ e.target := (hη ht).1
  have hγt : γ t ∈ (chartAt (Space n) p).source :=
    by simpa only [γ, Function.comp_apply, e, extChartAt_source] using e.map_target hηt
  have hm : mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t =
      tangentChartInv (n := n) p (γ t) ∘L mfderivWithin 𝓘(ℝ, ℝ) (Model n) η (Icc 0 1) t := by
    unfold tangentChartInv
    rw [TangentBundle.symmL_trivializationAt (I := Model n) hγt]
    have he : e (γ t) = η t := e.right_inv hηt
    change _ = (mfderivWithin (Model n) (Model n) e.symm (range (Model n)) (e (γ t))) ∘L _
    rw [he]
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm hηt
    · exact hη_smooth.mdifferentiableOn one_ne_zero t ht
    · exact fun u hu ↦ extChartAt_target_subset_range p (hη hu).1
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hD : mfderivWithin 𝓘(ℝ, ℝ) (Model n) η (Icc 0 1) t 1 = e y - e x := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueDiffOn_Icc zero_lt_one t ht) η.differentiableAt]
    change fderiv ℝ (ContinuousAffineMap.lineMap (R := ℝ) (e x) (e y)) t 1 = _
    simp
    all_goals
      first | rfl | trace_state
  have hv : mfderivWithin 𝓘(ℝ, ℝ) (Model n) γ (Icc 0 1) t 1 =
      (tangentChartInv (n := n) p (γ t) ∘L B) (A (e y - e x)) := by
    rw [hm]
    change tangentChartInv (n := n) p (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (Model n) η (Icc 0 1) t 1) =
      tangentChartInv (n := n) p (γ t) (B (A (e y - e x)))
    rw [hD, hBA]
  rw [hv]
  change ‖(tangentChartInv (n := n) p (γ t) ∘L B) (A (e y - e x))‖ₑ ≤ _
  refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact ENNReal.coe_le_coe.mpr (show ‖tangentChartInv (n := n) p (γ t) ∘L B‖₊ ≤ C from
    (hη ht).2.le)

private theorem normalized_image_le {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {C : ℝ≥0} {f : X → Y} {s : Set X} (j : ℕ) (h : LipschitzOnWith C f s) :
    Measure.euclideanHausdorffMeasure j (f '' s) ≤
      (C : ℝ≥0∞) ^ j * Measure.euclideanHausdorffMeasure j s := by
  have hh := h.hausdorffMeasure_image_le (d := (j : ℝ)) (Nat.cast_nonneg _)
  simp only [ENNReal.rpow_natCast] at hh
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.nnreal_smul_coe_apply, smul_eq_mul]
  rw [mul_left_comm ((C : ℝ≥0∞) ^ j)]
  exact mul_le_mul_of_nonneg_left hh zero_le

private theorem compare_images {D X Y : Type*} [Nonempty D] [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {C : ℝ≥0} {f : D → X} {h : D → Y} {s : Set D} (j : ℕ)
    (hf : InjOn f s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, edist (h x) (h y) ≤ (C : ℝ≥0∞) * edist (f x) (f y)) :
    Measure.euclideanHausdorffMeasure j (h '' s) ≤
      (C : ℝ≥0∞) ^ j * Measure.euclideanHausdorffMeasure j (f '' s) := by
  have hInv := hf.leftInvOn_invFunOn
  have hL : LipschitzOnWith C (h ∘ Function.invFunOn f s) (f '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, hInv hx, hInv hy] using hLip x hx y hy
  simpa only [Set.image_comp, hf.invFunOn_image Subset.rfl] using normalized_image_le j hL

private theorem local_deriv_distortion {j : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Space j → F} {L : Space j →L[ℝ] F} {p : Space j}
    (hf : HasStrictFDerivAt f L p) (hL : Function.Injective L) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 p, InjOn f U ∧ ∀ x ∈ U, ∀ y ∈ U,
      dist (f x) (f y) ≤ (C : ℝ) * dist (L x) (L y) ∧
      dist (L x) (L y) ≤ (C : ℝ) * dist (f x) (f y) := by
  obtain ⟨K, hK, hKL⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL
  have hK' : 0 < (K : ℝ) := hK
  have hC' : 1 < (C : ℝ) := hC
  have hC0 : 0 < (C : ℝ) := by linarith
  let c := Real.toNNReal (((C : ℝ) - 1) / ((C : ℝ) * (K : ℝ)))
  have cpos : 0 < ((C : ℝ) - 1) / ((C : ℝ) * (K : ℝ)) :=
    div_pos (sub_pos.mpr hC') (mul_pos hC0 hK')
  have hc : (c : ℝ) = ((C : ℝ) - 1) / ((C : ℝ) * (K : ℝ)) :=
    Real.coe_toNNReal _ cpos.le
  have hcc : 0 < c := by exact_mod_cast hc.symm ▸ cpos
  obtain ⟨U, hU, hApprox⟩ := hf.approximates_deriv_on_nhds (Or.inr hcc)
  have hpair x (hx : x ∈ U) y (hy : y ∈ U) :
      dist (f x) (f y) ≤ (C : ℝ) * dist (L x) (L y) ∧
      dist (L x) (L y) ≤ (C : ℝ) * dist (f x) (f y) := by
    let a := ‖L (x - y)‖
    let b := ‖f x - f y‖
    have herror : ‖f x - f y - L (x - y)‖ ≤ (c : ℝ) * ‖x - y‖ := hApprox x hx y hy
    have hanti : ‖x - y‖ ≤ (K : ℝ) * a := L.bound_of_antilipschitz hKL (x - y)
    have hck : (c : ℝ) * (K : ℝ) = ((C : ℝ) - 1) / (C : ℝ) := by
      rw [hc]
      field_simp
    have hbnd : ‖f x - f y - L (x - y)‖ ≤ (((C : ℝ) - 1) / (C : ℝ)) * a := by
      calc
        _ ≤ (c : ℝ) * ‖x - y‖ := herror
        _ ≤ (c : ℝ) * ((K : ℝ) * a) := by gcongr
        _ = _ := by rw [← mul_assoc, hck]
    have hba : b - a ≤ (((C : ℝ) - 1) / (C : ℝ)) * a :=
      (norm_sub_norm_le (f x - f y) (L (x - y))).trans hbnd
    have hab : a - b ≤ (((C : ℝ) - 1) / (C : ℝ)) * a := by
      refine (norm_sub_norm_le (L (x - y)) (f x - f y)).trans ?_
      rwa [norm_sub_rev]
    have ha : 0 ≤ a := norm_nonneg _
    simp only [dist_eq_norm, ← map_sub]
    change b ≤ (C : ℝ) * a ∧ a ≤ (C : ℝ) * b
    have hsmall : ((C : ℝ) - 1) / (C : ℝ) ≤ (C : ℝ) - 1 :=
      div_le_self (sub_nonneg.mpr hC'.le) hC'.le
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hsmall ha]
    · have h := (le_div_iff₀ hC0).mp (show a - b ≤ ((C : ℝ) - 1) * a / (C : ℝ) by
          convert hab using 1 <;> ring)
      nlinarith
  refine ⟨U, hU, ?_, hpair⟩
  intro x hx y hy hxy
  apply hL (dist_eq_zero.mp (le_antisymm ?_ dist_nonneg))
  simpa [hxy] using (hpair x hx y hy).2

private theorem local_euclidean_area_bounds {j : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {f : Space j → F} {L : Space j →L[ℝ] F} {p : Space j}
    (hf : HasStrictFDerivAt f L p) (hL : Function.Injective L) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 p, ∀ s ⊆ U,
      let J := ENNReal.ofReal L.toLinearMap.normDet
      Measure.euclideanHausdorffMeasure j (f '' s) ≤ (C : ℝ≥0∞) ^ j * (J * volume s) ∧
        J * volume s ≤ (C : ℝ≥0∞) ^ j * Measure.euclideanHausdorffMeasure j (f '' s) := by
  obtain ⟨U, hU, hInj, hdist⟩ := local_deriv_distortion hf hL hC
  refine ⟨U, hU, fun s hs ↦ ?_⟩
  have hlin : Measure.euclideanHausdorffMeasure j (L '' s) =
      ENNReal.ofReal L.toLinearMap.normDet * volume s := by
    simpa using L.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  dsimp only
  rw [← hlin]
  constructor
  · apply compare_images j hL.injOn
    intro x hx y hy
    simpa only [edist_dist, ENNReal.ofReal_mul (show (0 : ℝ) ≤ C from C.2),
      ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hdist x (hs hx) y (hs hy)).1
  · apply compare_images j (hInj.mono hs)
    intro x hx y hy
    simpa only [edist_dist, ENNReal.ofReal_mul (show (0 : ℝ) ≤ C from C.2),
      ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hdist x (hs hx) y (hs hy)).2

private def patchFrame (f : Space j → M) (U : Set (Space j)) (p : Space j)
    (i : Fin j) : Space n :=
  mfderivWithin (Model j) (Model n) f U p (EuclideanSpace.basisFun (Fin j) ℝ i)

private theorem chart_patch_hasStrictFDerivAt {U : Set (Space j)} {f : Space j → M}
    (hU : IsOpen U) (hf : ContMDiffOn (Model j) (Model n) 1 f U) {p : Space j}
    (hp : p ∈ U) :
    HasStrictFDerivAt (extChartAt (Model n) (f p) ∘ f)
      (mfderivWithin (Model j) (Model n) f U p) p := by
  let e := extChartAt (Model n) (f p)
  have hfp := (hf p hp).contMDiffAt (hU.mem_nhds hp)
  have he := (contMDiffOn_extChartAt (I := Model n) (x := f p) (n := 1)).contMDiffAt
    (chart_source_mem_nhds (Space n) (f p))
  apply (contMDiffAt_iff_contDiffAt.mp (he.comp p hfp)).hasStrictFDerivAt' _ one_ne_zero
  apply hasMFDerivAt_iff_hasFDerivAt.mp
  have hdf := (hfp.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hde := (mdifferentiableAt_extChartAt (I := Model n)
    (mem_chart_source (Space n) (f p))).hasMFDerivAt
  rw [mfderiv_extChartAt_self] at hde
  rw [mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn p hp) hdf.mdifferentiableAt,
    ← ContinuousLinearMap.id_comp (mfderiv (Model j) (Model n) f p)]
  exact hde.comp p hdf

private theorem local_riemannian_patch_bounds (g : Metric n M) {U : Set (Space j)} {f : Space j → M}
    (hU : IsOpen U) (hf : ContMDiffOn (Model j) (Model n) 1 f U)
    (hInjOn : InjOn f U) {p : Space j} (hp : p ∈ U)
    (hInj : Function.Injective (mfderivWithin (Model j) (Model n) f U p)) :
    0 < frameVolume g (f p) (patchFrame f U p) ∧
    ∀ C : ℝ≥0, 1 < C → ∃ V ∈ 𝓝 p, ∀ s ⊆ V,
      let J := ENNReal.ofReal (frameVolume g (f p) (patchFrame f U p))
      metricHausdorff g j (f '' s) ≤ (C : ℝ≥0∞) ^ j * (J * volume s) ∧
        J * volume s ≤ (C : ℝ≥0∞) ^ j * metricHausdorff g j (f '' s) := by
  let x := f p
  letI := bundleOf g
  letI := continuousBundleOf g
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Space n) M
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (Model n) M
  letI : FiniteDimensional ℝ (TangentSpace (Model n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Space n))
  letI : MeasurableSpace (TangentSpace (Model n) x) := borel _
  letI : BorelSpace (TangentSpace (Model n) x) := ⟨rfl⟩
  let e := extChartAt (Model n) x
  let A : Space n →L[ℝ] TangentSpace (Model n) x := tangentChartInv (n := n) x x
  let D := mfderivWithin (Model j) (Model n) f U p
  let L : Space j →L[ℝ] TangentSpace (Model n) x := A ∘L D
  let φ : Space j → TangentSpace (Model n) x := A ∘ e ∘ f
  have hA (v : Space n) : (A v : Space n) = v := by
    have h := tangentChart_right_inv (n := n) (p := x)
      (FiberBundle.mem_baseSet_trivializationAt' x) v
    unfold tangentChart at h
    rwa [TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n)
      (mem_chart_source (Space n) x), mfderiv_extChartAt_self] at h
  have hL : Function.Injective L := by
    refine (show Function.Injective A from fun v w hvw ↦ ?_).comp hInj
    exact (hA v).symm.trans (hvw.trans (hA w))
  have hstrict : HasStrictFDerivAt φ L p :=
    A.hasStrictFDerivAt.comp p (chart_patch_hasStrictFDerivAt hU hf hp)
  have hJ : frameVolume g x (patchFrame f U p) = L.toLinearMap.normDet := by
    have hsq := L.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin j) ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← Real.sqrt_sq (LinearMap.normDet_nonneg L.toLinearMap), hsq]
    unfold frameVolume
    congr 2
    ext i k
    change g.inner x (D (EuclideanSpace.basisFun (Fin j) ℝ i))
      (D (EuclideanSpace.basisFun (Fin j) ℝ k)) =
        g.inner x (A (D (EuclideanSpace.basisFun (Fin j) ℝ i)))
          (A (D (EuclideanSpace.basisFun (Fin j) ℝ k)))
    exact congrArg₂ (fun a b : Space n ↦ g.inner x a b) (hA _).symm (hA _).symm
  have hne : L.toLinearMap.normDet ≠ 0 :=
    (L.toLinearMap.normDet_ne_zero_tfae.out 0 4).mpr hL
  refine ⟨hJ.symm ▸ lt_of_le_of_ne (LinearMap.normDet_nonneg _) hne.symm, fun C hC ↦ ?_⟩
  rw [hJ]
  let K := NNReal.sqrt C
  have hK : 1 < K := by
    simpa [K] using NNReal.sqrt_lt_sqrt.mpr hC
  have hKK : (K : ℝ≥0∞) ^ j * (K : ℝ≥0∞) ^ j = (C : ℝ≥0∞) ^ j := by
    rw [← mul_pow, ← ENNReal.coe_mul, NNReal.mul_self_sqrt]
  obtain ⟨V₁, hV₁, hlo⟩ := local_chart_lower g x hK
  obtain ⟨V₂, hV₂, hhi⟩ := local_chart_upper g x hK
  obtain ⟨V₃, hV₃, harea⟩ := local_euclidean_area_bounds hstrict hL hK
  obtain ⟨V₄, hV₄, hφ, _⟩ := local_deriv_distortion hstrict hL hK
  have hfp := (hf p hp).continuousWithinAt.continuousAt (hU.mem_nhds hp)
  refine ⟨(U ∩ f ⁻¹' (V₁ ∩ V₂)) ∩ (V₃ ∩ V₄),
    inter_mem (inter_mem (hU.mem_nhds hp) (hfp (inter_mem hV₁ hV₂)))
      (inter_mem hV₃ hV₄), fun s hs ↦ ?_⟩
  have h₁ := compare_images (f := f) (h := φ) j
    (hInjOn.mono (fun q hq ↦ (hs hq).1.1))
    (fun q hq r hr ↦ hlo _ (hs hq).1.2.1 _ (hs hr).1.2.1)
  have h₂ := compare_images (f := φ) (h := f) j
    (hφ.mono (fun q hq ↦ (hs hq).2.2))
    (fun q hq r hr ↦ hhi _ (hs hq).1.2.2 _ (hs hr).1.2.2)
  have h := harea s (fun q hq ↦ (hs hq).2.1)
  change metricHausdorff g j (f '' s) ≤ _ at h₂
  change _ ≤ (K : ℝ≥0∞) ^ j * metricHausdorff g j (f '' s) at h₁
  exact ⟨h₂.trans ((mul_le_mul_of_nonneg_left h.1 zero_le).trans_eq (by rw [← mul_assoc, hKK])),
    h.2.trans ((mul_le_mul_of_nonneg_left h₁ zero_le).trans_eq (by rw [← mul_assoc, hKK]))⟩

private theorem continuousOn_patchFrame (f : Space j → M) {U : Set (Space j)}
    (hU : IsOpen U) (hf : ContMDiffOn (Model j) (Model n) 1 f U) (i : Fin j) :
    ContinuousOn (fun p ↦ TotalSpace.mk' (Space n) (E := TangentSpace (Model n))
      (f p) (patchFrame f U p i)) U := by
  let v : Space j → TangentBundle (Model j) (Space j) := fun p ↦
    ⟨p, EuclideanSpace.basisFun (Fin j) ℝ i⟩
  have hv : Continuous v :=
    (tangentBundleModelSpaceHomeomorph (Model j)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (hf.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).comp hv.continuousOn
    (fun p hp ↦ hp)

private theorem continuousOn_frameVolume_patchFrame (g : Metric n M) (f : Space j → M)
    {U : Set (Space j)} (hU : IsOpen U) (hf : ContMDiffOn (Model j) (Model n) 1 f U) :
    ContinuousOn (fun p ↦ frameVolume g (f p) (patchFrame f U p)) U := by
  letI := bundleOf g
  letI := continuousBundleOf g
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuous_id.matrix_det.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro k
  exact (continuousOn_patchFrame f hU hf i).inner_bundle (continuousOn_patchFrame f hU hf k)

private theorem measure_le_of_local_restrict {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    (h : ∀ x : X, ∃ V ∈ 𝓝 x, μ.restrict V ≤ ν.restrict V) : μ ≤ ν := by
  cases isEmpty_or_nonempty X with
  | inl hempty =>
    intro s
    rw [Set.eq_empty_of_isEmpty s, measure_empty, measure_empty]
  | inr hnonempty =>
    classical
    letI : Nonempty X := hnonempty
    have ho (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ μ.restrict V ≤ ν.restrict V := by
      obtain ⟨U, hU, hle⟩ := h x
      obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
      exact ⟨V, hV, hx, by
        simpa only [Measure.restrict_restrict_of_subset hVU] using Measure.restrict_mono_measure hle V⟩
    choose V hV hp hle using ho
    obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover V hV
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hp x⟩)
    let W := disjointed (V ∘ a)
    have hm : ∀ i, MeasurableSet (W i) :=
      MeasurableSet.disjointed (fun i ↦ (hV (a i)).measurableSet)
    have hcover : ⋃ i, W i = univ := by
      rw [show W = disjointed (V ∘ a) from rfl, iUnion_disjointed]
      exact Subset.antisymm (subset_univ _) ha
    have hleW i : μ.restrict (W i) ≤ ν.restrict (W i) := by
      have hsub : W i ⊆ V (a i) := disjointed_le (V ∘ a) i
      simpa only [Measure.restrict_restrict_of_subset hsub] using
        Measure.restrict_mono_measure (hle (a i)) (W i)
    have hsum (ρ : Measure X) : ρ = Measure.sum (fun i ↦ ρ.restrict (W i)) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed _) hm, hcover, Measure.restrict_univ]
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [hsum μ, hsum ν, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    exact ENNReal.tsum_le_tsum (fun i ↦ hleW i s)

private theorem measure_le_of_arbitrarily_close_smul {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : ∀ K : ℝ≥0, 1 < K → μ ≤ (K : ℝ≥0∞) • ν) : μ ≤ ν := by
  intro s
  have hlim : Tendsto (fun K : ℝ≥0 ↦ (K : ℝ≥0∞) * ν s) (𝓝[>] 1) (𝓝 (ν s)) := by
    simpa only [ENNReal.coe_one, one_mul] using ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_coe.tendsto (1 : ℝ≥0)).mono_left nhdsWithin_le_nhds)
      (b := ν s) (Or.inl (by simp))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ≥0)) (s := Ioi 1)] with K hK
  exact h K hK s

-- Local measure comparisons with arbitrarily small distortion give
-- the exact density by second countability and passage to the limit.
private theorem withDensity_of_local_bounds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ρ μ : Measure X) (J : X → ℝ≥0∞) (j : ℕ) (hJ : Continuous J)
    (hJpos : ∀ x, 0 < J x) (hJfin : ∀ x, J x ≠ ⊤)
    (hlocal : ∀ p (C : ℝ≥0), 1 < C → ∃ U ∈ 𝓝 p, ∀ S ⊆ U, MeasurableSet S →
      μ S ≤ (C : ℝ≥0∞) ^ j * (J p * ρ S) ∧
        J p * ρ S ≤ (C : ℝ≥0∞) ^ j * μ S) :
    μ = ρ.withDensity J := by
  let ν := ρ.withDensity J
  have hb (K : ℝ≥0) (hK : 1 < K) :
      μ ≤ (K : ℝ≥0∞) • ν ∧ ν ≤ (K : ℝ≥0∞) • μ := by
    have hpow : Tendsto (fun C : ℝ≥0 ↦ C ^ (j + 1)) (𝓝[>] 1) (𝓝 1) := by
      have ht : Continuous (fun C : ℝ≥0 ↦ C ^ (j + 1)) := continuous_id.pow _
      simpa only [one_pow] using (ht.tendsto (1 : ℝ≥0)).mono_left
        (show 𝓝[>] (1 : ℝ≥0) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    have hright : ∀ᶠ C : ℝ≥0 in 𝓝[>] 1, 1 < C := self_mem_nhdsWithin
    obtain ⟨C, hC, hCK⟩ := (hright.and ((tendsto_order.mp hpow).2 K hK)).exists
    have hC' : 1 < (C : ℝ≥0∞) := by exact_mod_cast hC
    have hCK' : (C : ℝ≥0∞) ^ j * (C : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by
      rw [← pow_succ, ← ENNReal.coe_pow]
      exact_mod_cast hCK.le
    have H (p : X) : ∃ V ∈ 𝓝 p,
        μ.restrict V ≤ ((K : ℝ≥0∞) • ν).restrict V ∧
          ν.restrict V ≤ ((K : ℝ≥0∞) • μ).restrict V := by
      obtain ⟨U, hU, hbound⟩ := hlocal p C hC
      have hlt : J p < (C : ℝ≥0∞) * J p := by
        simpa only [mul_comm (J p), one_mul] using ENNReal.mul_lt_mul_right (hJpos p).ne' (hJfin p) hC'
      have h₁ : ∀ᶠ x in 𝓝 p, J x < (C : ℝ≥0∞) * J p :=
        (tendsto_order.mp hJ.continuousAt).2 _ hlt
      have h₂ : ∀ᶠ x in 𝓝 p, J p < (C : ℝ≥0∞) * J x :=
        (tendsto_order.mp (ENNReal.Tendsto.const_mul hJ.continuousAt
          (Or.inr ENNReal.coe_ne_top))).1 _ hlt
      obtain ⟨V, hVsub, hV, hp⟩ := mem_nhds_iff.mp (inter_mem hU (h₁.and h₂))
      have H' (s : Set X) (hs : MeasurableSet s) (hVs : s ⊆ V) :
          μ s ≤ (K : ℝ≥0∞) * ν s ∧ ν s ≤ (K : ℝ≥0∞) * μ s := by
        have hloc := hbound s (hVs.trans (hVsub.trans inter_subset_left)) hs
        have hν₁ : ν s ≤ (C : ℝ≥0∞) * (J p * ρ s) := by
          rw [show ν s = ∫⁻ x in s, J x ∂ρ from withDensity_apply J hs, ← mul_assoc,
            ← setLIntegral_const s ((C : ℝ≥0∞) * J p)]
          exact setLIntegral_mono' hs (fun x hx ↦ (hVsub (hVs hx)).2.1.le)
        have hν₂ : J p * ρ s ≤ (C : ℝ≥0∞) * ν s := by
          rw [show ν s = ∫⁻ x in s, J x ∂ρ from withDensity_apply J hs,
            ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_const s (J p)]
          exact setLIntegral_mono' hs (fun x hx ↦ (hVsub (hVs hx)).2.2.le)
        constructor
        · calc
            _ ≤ (C : ℝ≥0∞) ^ j * (J p * ρ s) := hloc.1
            _ ≤ (C : ℝ≥0∞) ^ j * ((C : ℝ≥0∞) * ν s) := by gcongr
            _ = ((C : ℝ≥0∞) ^ j * C) * ν s := (mul_assoc _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hCK' zero_le
        · calc
            _ ≤ (C : ℝ≥0∞) * (J p * ρ s) := hν₁
            _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ j * μ s) :=
              mul_le_mul_of_nonneg_left hloc.2 zero_le
            _ ≤ _ := by
              rw [← mul_assoc, mul_comm (C : ℝ≥0∞) ((C : ℝ≥0∞) ^ j)]
              exact mul_le_mul_of_nonneg_right hCK' zero_le
      refine ⟨V, hV.mem_nhds hp, Measure.le_iff.mpr ?_, Measure.le_iff.mpr ?_⟩
      · intro s hs
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul]
        exact (H' _ (hs.inter hV.measurableSet) inter_subset_right).1
      · intro s hs
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul]
        exact (H' _ (hs.inter hV.measurableSet) inter_subset_right).2
    exact ⟨measure_le_of_local_restrict (fun p ↦
      let ⟨V, hV, hA, _⟩ := H p; ⟨V, hV, hA⟩),
      measure_le_of_local_restrict (fun p ↦
      let ⟨V, hV, _, hB⟩ := H p; ⟨V, hV, hB⟩)⟩
  exact le_antisymm (measure_le_of_arbitrarily_close_smul (fun C hC ↦ (hb C hC).1))
    (measure_le_of_arbitrarily_close_smul (fun C hC ↦ (hb C hC).2))

private theorem patch_reparametrization {U : Set (Space j)} {f : Space j → M}
    (hU : IsOpen U) (hEmb : Topology.IsEmbedding (fun u : U ↦ f u)) :
    MeasurableEmbedding (fun u : U ↦ f u) := by
  letI := hU.locallyCompactSpace
  obtain ⟨K, hK, hcover⟩ := isSigmaCompact_range hEmb.continuous
  exact hEmb.measurableEmbedding (hcover ▸ MeasurableSet.iUnion (fun i ↦ (hK i).measurableSet))

-- The pullback of Hausdorff measure by an embedded patch has the Gram Jacobian.
private theorem patch_area (g : Metric n M) {U : Set (Space j)} {f : Space j → M}
    (hU : IsOpen U) (hf : ContMDiffOn (Model j) (Model n) 1 f U)
    (hEmb : Topology.IsEmbedding (fun u : U ↦ f u))
    (hInj : ∀ p ∈ U, Function.Injective (mfderivWithin (Model j) (Model n) f U p)) :
    (metricHausdorff g j).comap (fun u : U ↦ f u) =
      ((volume : Measure (Space j)).comap (Subtype.val : U → Space j)).withDensity
        (fun u ↦ ENNReal.ofReal (frameVolume g (f u) (patchFrame f U u))) := by
  have hE := patch_reparametrization hU hEmb
  have hSub := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hInjOn : InjOn f U := fun a ha b hb h ↦ congrArg Subtype.val
    (hEmb.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hbounds (p : U) := local_riemannian_patch_bounds g hU hf hInjOn p.2 (hInj p p.2)
  apply withDensity_of_local_bounds _ _ _ j
  · exact ENNReal.continuous_ofReal.comp
      (continuousOn_iff_continuous_restrict.mp (continuousOn_frameVolume_patchFrame g f hU hf))
  · exact fun p ↦ ENNReal.ofReal_pos.mpr (hbounds p).1
  · exact fun _ ↦ ENNReal.ofReal_ne_top
  · intro p C hC
    obtain ⟨V, hV, hloc⟩ := (hbounds p).2 C hC
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
      fun s hs _ ↦ ?_⟩
    rw [hE.comap_apply, hSub.comap_apply]
    rw [show (fun u : U ↦ f u) '' s = f '' (Subtype.val '' s) from (image_image _ _ _).symm]
    exact hloc _ (image_subset_iff.mpr hs)

private theorem frameVolume_matrix (g : Metric n M) (x : M) (w : Fin j → Space n)
    (B : Matrix (Fin j) (Fin j) ℝ) :
    frameVolume g x (fun i ↦ ∑ k, B i k • w k) =
      |B.det| * frameVolume g x w := by
  unfold frameVolume
  let G : Matrix (Fin j) (Fin j) ℝ := fun i k ↦ g.inner x (w i) (w k)
  let I : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner x
  let b : Fin j → Fin j → ℝ := B
  have hG : (fun i k ↦ g.inner x (∑ l, B i l • w l) (∑ l, B k l • w l) :
      Matrix (Fin j) (Fin j) ℝ) = B * G * Bᵀ := by
    apply Matrix.ext
    intro i k
    change I (∑ l, b i l • w l) (∑ l, b k l • w l) = (B * G * Bᵀ) i k
    have hfirst : I (∑ l, b i l • w l) = ∑ l, b i l • I (w l) := by
      simp only [map_sum, map_smul]
    rw [hfirst, ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smul_apply]
    simp_rw [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [b, I]
    rw [Finset.sum_comm]
    congr 1
    ext a
    change (∑ l, b i l * (b k a * I (w l) (w a))) =
      (∑ l, b i l * I (w l) (w a)) * b k a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  change Real.sqrt (Matrix.det (fun i k ↦
    g.inner x (∑ l, B i l • w l) (∑ l, B k l • w l))) = |B.det| * Real.sqrt G.det
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show B.det * G.det * B.det = B.det ^ 2 * G.det by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem frameVolume_of_orthonormal (g : Metric n M) (x : M) (v : Fin j → Space n)
    (hv : ∀ i k, g.inner x (v i) (v k) = if i = k then 1 else 0) :
    frameVolume g x v = 1 := by
  unfold frameVolume
  have hI : (fun i k ↦ g.inner x (v i) (v k) : Matrix (Fin j) (Fin j) ℝ) =
      (1 : Matrix (Fin j) (Fin j) ℝ) := by
    ext i k
    exact (hv i k).trans Matrix.one_apply.symm
  rw [hI, Matrix.det_one, Real.sqrt_one]

private theorem frameVolume_ratio (g g' : Metric n M) (x : M) (w v : Fin j → Space n)
    (hw : ∀ i, w i ∈ Submodule.span ℝ (range v))
    (hpos : 0 < frameVolume g x w)
    (hv : ∀ i k, g.inner x (v i) (v k) = if i = k then 1 else 0) :
    frameVolume g' x w / frameVolume g x w = frameVolume g' x v := by
  choose b hb using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hw i)
  let B : Matrix (Fin j) (Fin j) ℝ := b
  have hW : w = fun i ↦ ∑ k, B i k • v k := funext fun i ↦ (hb i).symm
  have h₁ : frameVolume g x w = |Matrix.det (B : Matrix (Fin j) (Fin j) ℝ)| := by
    rw [hW, frameVolume_matrix g x v B, frameVolume_of_orthonormal g x v hv, mul_one]
  have h₂ : frameVolume g' x w =
      |Matrix.det (B : Matrix (Fin j) (Fin j) ℝ)| * frameVolume g' x v := by
    rw [hW, frameVolume_matrix g' x v B]
  exact (div_eq_iff hpos.ne').mpr (h₂.trans (by rw [h₁, mul_comm]))

private theorem ae_offcenter_density {j : ℕ} (S : Set (Space j)) :
    ∀ᵐ p ∂(volume : Measure (Space j)).restrict S, ∀ (a : Space j) {δ : ℝ}, 0 < δ →
      Tendsto (fun r : ℝ ↦
        volume (S ∩ Metric.closedBall (p + r • a) (r * δ)) /
          volume (Metric.closedBall (p + r • a) (r * δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := ae_all_iff.mpr (fun K : ℕ ↦
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure (Space j)) S (K : ℝ))
  filter_upwards [h] with p hp a δ hδ
  obtain ⟨K, hK⟩ := exists_nat_ge (‖a‖ / δ)
  refine hp K (fun r : ℝ ↦ p + r • a) (fun r : ℝ ↦ r * δ) ?_ ?_
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ r * δ) := continuous_id.mul continuous_const
      simpa only [zero_mul] using
        ((hc.tendsto (0 : ℝ)).mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      exact mul_pos hr hδ
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    have hr' : 0 < r := hr
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr']
    have hK' := (div_le_iff₀ hδ).mp hK
    nlinarith [mul_le_mul_of_nonneg_left hK' hr'.le]

private theorem eventually_offcenter_ball_subset {j : ℕ} {p a : Space j} {δ : ℝ}
    {V : Set (Space j)} (hV : V ∈ 𝓝 p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Metric.closedBall (p + r • a) (r * δ) ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  have hlim : Tendsto (fun r : ℝ ↦ r * (‖a‖ + δ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r * (‖a‖ + δ)) := continuous_id.mul continuous_const
    simpa only [zero_mul] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (gt_mem_nhds hε),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hrε hr
  intro q hq
  apply hεV
  have hr' : 0 < r := hr
  rw [Metric.mem_closedBall] at hq
  apply Metric.mem_ball.mpr
  calc
    dist q p ≤ dist q (p + r • a) + dist (p + r • a) p := dist_triangle ..
    _ ≤ r * δ + r * ‖a‖ := by
      rw [dist_eq_norm (p + r • a), add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr']
      exact add_le_add_left hq _
    _ = r * (‖a‖ + δ) := by ring
    _ < ε := hrε

private theorem rescaled_close {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {L : E →L[ℝ] F} {f : E → F}
    {p a q : E} {r δ η : ℝ}
    (hr : 0 < r) (hη : 0 ≤ η)
    (hq : q ∈ Metric.closedBall (p + r • a) (r * δ))
    (happrox : ‖f q - f p - L (q - p)‖ ≤ η * ‖q - p‖) :
    dist (r⁻¹ • (f q - f p)) (L a) ≤ η * (‖a‖ + δ) + ‖L‖ * δ := by
  have hqr : ‖q - (p + r • a)‖ ≤ r * δ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
  have hqp : ‖q - p‖ ≤ r * (‖a‖ + δ) := by
    calc
      ‖q - p‖ = ‖(q - (p + r • a)) + r • a‖ := by congr 1 <;> abel
      _ ≤ ‖q - (p + r • a)‖ + ‖r • a‖ := norm_add_le ..
      _ ≤ r * δ + r * ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact add_le_add_left hqr _
      _ = _ := by ring
  have hidentity :
      r⁻¹ • (f q - f p) - L a =
        r⁻¹ • (f q - f p - L (q - p)) + L (r⁻¹ • (q - (p + r • a))) := by
    simp only [map_smul, map_sub, map_add, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]
    abel
  have hcancel (b : ℝ) : r⁻¹ * (r * b) = b := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [dist_eq_norm, hidentity]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      _ ≤ r⁻¹ * (η * ‖q - p‖) := mul_le_mul_of_nonneg_left happrox (inv_nonneg.mpr hr.le)
      _ ≤ r⁻¹ * (η * (r * (‖a‖ + δ))) := by gcongr
      _ = _ := by rw [mul_left_comm η, hcancel]
  · apply (L.le_opNorm _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
    calc
      _ ≤ r⁻¹ * (r * δ) := mul_le_mul_of_nonneg_left hqr (inv_nonneg.mpr hr.le)
      _ = _ := hcancel δ

-- A test function supported near a point of the derivative image outside
-- the proposed tangent plane gives a positive lower bound for the blow-up.
set_option maxHeartbeats 500000 in
private theorem patchFrame_mem_approx {A : Set M} {U : Set (Space j)} {f : Space j → M}
    (hU : IsOpen U) (hf : ContMDiffOn (Model j) (Model n) 1 f U)
    {p : Space j} (hp : p ∈ U)
    (hInj : Function.Injective (mfderivWithin (Model j) (Model n) f U p))
    (hdens : ∀ (a : Space j) {δ : ℝ}, 0 < δ →
      Tendsto (fun r : ℝ ↦
        volume ((U ∩ f ⁻¹' A) ∩ Metric.closedBall (p + r • a) (r * δ)) /
          volume (Metric.closedBall (p + r • a) (r * δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1))
    {v : Fin j → Space n} (hv : IsApproximateTangent A (f p) v) :
    ∀ i, patchFrame f U p i ∈ Submodule.span ℝ (range v) := by
  let e := chartAt (Space n) (f p)
  let F : Space j → Space n := e ∘ f
  let L : Space j →L[ℝ] Space n := mfderivWithin (Model j) (Model n) f U p
  let S := U ∩ f ⁻¹' A
  let P := Submodule.span ℝ (range v)
  let μ : Measure (Space n) := Measure.euclideanHausdorffMeasure j
  have hstrict : HasStrictFDerivAt F L p := chart_patch_hasStrictFDerivAt hU hf hp
  have hD : mfderiv (Model n) (Model n) (chartAt (Space n) (f p)) (f p) =
      ContinuousLinearMap.id ℝ (Space n) := mfderiv_extChartAt_self (I := Model n) (x := f p)
  unfold IsApproximateTangent at hv
  dsimp only at hv
  simp only [hD, ContinuousLinearMap.id_apply] at hv
  suffices h : ∀ a, L a ∈ P by
    exact fun i ↦ h (EuclideanSpace.basisFun (Fin j) ℝ i)
  intro a
  by_contra ha
  have hc : IsClosed (P : Set (Space n)) := P.closed_of_finiteDimensional
  obtain ⟨R, hR, hRP⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds ha)
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hdisj : Metric.closedBall (L a : Space n) ρ ⊆ (P : Set (Space n))ᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRP
  let ψ : Space n → ℝ≥0 := fun z ↦ Real.toNNReal (ρ - dist z (L a : Space n))
  have hψcont : Continuous ψ :=
    continuous_real_toNNReal.comp (continuous_const.sub (continuous_id.dist continuous_const))
  have hψz (z : Space n) (hz : z ∉ Metric.closedBall (L a : Space n) ρ) : ψ z = 0 :=
    Real.toNNReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge hz))
  have hψcs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (L a : Space n) ρ) ?_
    exact fun z hz ↦ by by_contra h; exact hz (hψz z h)
  have hzero : (∫⁻ y in (P : Set (Space n)), (ψ y : ℝ≥0∞) ∂μ) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    have hh : ψ z = 0 := hψz z (fun h ↦ hdisj h hz)
    change (↑(ψ z) : ℝ≥0∞) = 0
    rw [hh, ENNReal.coe_zero]
  have hlim := hv ψ hψcont hψcs
  change Tendsto (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ ^ j *
    ∫⁻ y in e '' (A ∩ e.source), (ψ (r⁻¹ • (y - F p)) : ℝ≥0∞) ∂μ)
    (𝓝[>] 0) (𝓝 (∫⁻ y in (P : Set (Space n)), (ψ y : ℝ≥0∞) ∂μ)) at hlim
  rw [hzero] at hlim
  obtain ⟨δ, hδ, hδbd⟩ := exists_pos_mul_lt (show 0 < ρ / 4 by positivity) ‖L‖
  obtain ⟨η₀, hη₀, hηbd⟩ := exists_pos_mul_lt (show 0 < ρ / 4 by positivity) (‖a‖ + δ)
  let η : ℝ≥0 := ⟨η₀, hη₀.le⟩
  have hηpos : 0 < η := hη₀
  obtain ⟨V₁, hV₁, hApprox⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hηpos)
  obtain ⟨V₂, hV₂, hArea⟩ := local_euclidean_area_bounds hstrict hInj
    (C := 2) (by norm_num)
  have hV₃ : f ⁻¹' e.source ∈ 𝓝 p :=
    ((hf p hp).continuousWithinAt.continuousAt (hU.mem_nhds hp))
      (chart_source_mem_nhds (Space n) (f p))
  let J := ENNReal.ofReal L.toLinearMap.normDet
  have hLne : L.toLinearMap.normDet ≠ 0 :=
    (L.toLinearMap.normDet_ne_zero_tfae.out 0 4).mpr hInj
  have hJ : 0 < J := ENNReal.ofReal_pos.mpr
    (lt_of_le_of_ne (LinearMap.normDet_nonneg _) hLne.symm)
  let W := volume (Metric.closedBall (0 : Space j) δ)
  have hW : 0 < W := by
    exact Measure.measure_pos_of_mem_nhds volume (Metric.closedBall_mem_nhds _ hδ)
  let B (r : ℝ) := Metric.closedBall (p + r • a) (r * δ)
  have hvol (r : ℝ) (hr : 0 < r) :
      volume (B r) = ENNReal.ofReal r ^ j * W := by
    change volume (Metric.closedBall (p + r • a) (r * δ)) = _
    rw [Measure.addHaar_closedBall_mul_of_pos volume _ hr, finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.ofReal_pow hr.le]
  let b : ℝ≥0∞ := ENNReal.ofReal (ρ / 2)
  have hb : 0 < b := ENNReal.ofReal_pos.mpr (half_pos hρ)
  let K : ℝ≥0∞ := 2 ^ j
  have hK : K ≠ 0 := by positivity
  have hKtop : K ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  let c := b * (J * (W / 2) / K)
  have hcpos : 0 < c := ENNReal.mul_pos hb.ne' (ENNReal.div_pos
    (ENNReal.mul_pos hJ.ne' (ENNReal.div_pos hW.ne' (by simp)).ne').ne' hKtop).ne'
  apply hcpos.not_ge
  apply ge_of_tendsto hlim
  have hrat := (hdens a hδ).eventually (lt_mem_nhds (show (1 : ℝ≥0∞) / 2 < 1 by norm_num))
  filter_upwards [eventually_offcenter_ball_subset hV₁, eventually_offcenter_ball_subset hV₂,
    eventually_offcenter_ball_subset hV₃, hrat,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr₁ hr₂ hr₃ hratio hr
  have hr' : 0 < r := hr
  have hrn : ENNReal.ofReal r ^ j ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr').ne'
  have hrt : ENNReal.ofReal r ^ j ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hBpos : volume (B r) ≠ 0 := by rw [hvol r hr']; exact (ENNReal.mul_pos hrn hW.ne').ne'
  have hBtop : volume (B r) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hsvol : (ENNReal.ofReal r ^ j) * (W / 2) ≤ volume (S ∩ B r) := by
    calc
      _ = (1 / 2 : ℝ≥0∞) * volume (B r) := by
        rw [hvol r hr', div_eq_mul_inv, div_eq_mul_inv, one_mul]
        ac_rfl
      _ ≤ _ := (ENNReal.le_div_iff_mul_le (Or.inl hBpos) (Or.inl hBtop)).mp hratio.le
  have hsarea := (hArea (S ∩ B r) (fun q hq ↦ hr₂ hq.2)).2
  have hmass : ENNReal.ofReal r ^ j * (J * (W / 2) / K) ≤ μ (F '' (S ∩ B r)) := by
    rw [← mul_div_assoc, ENNReal.div_le_iff hK hKtop, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hsvol zero_le).trans (by simpa [J, K, μ, mul_comm] using hsarea)
  have hsub : F '' (S ∩ B r) ⊆ e '' (A ∩ e.source) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨f q, ⟨hq.1.2, hr₃ hq.2⟩, rfl⟩
  have htest (y : Space n) (hy : y ∈ F '' (S ∩ B r)) :
      b ≤ (ψ (r⁻¹ • (y - F p)) : ℝ≥0∞) := by
    obtain ⟨q, hq, rfl⟩ := hy
    have h := rescaled_close hr' η.coe_nonneg hq.2
      (hApprox q (hr₁ hq.2) p (mem_of_mem_nhds hV₁))
    have hh : (η : ℝ) * (‖a‖ + δ) < ρ / 4 := by
      change η₀ * (‖a‖ + δ) < _
      rwa [mul_comm]
    have hd : dist (r⁻¹ • (F q - F p)) (L a : Space n) ≤ ρ / 2 := by linarith
    have hle : ρ / 2 ≤ ρ - dist (r⁻¹ • (F q - F p)) (L a : Space n) := by linarith only [hd]
    simpa only [b, ψ, ENNReal.ofNNReal_toNNReal] using ENNReal.ofReal_le_ofReal hle
  have hintegral :
      b * μ (F '' (S ∩ B r)) ≤
        ∫⁻ y in e '' (A ∩ e.source), (ψ (r⁻¹ • (y - F p)) : ℝ≥0∞) ∂μ := by
    calc
      _ = ∫⁻ _ in F '' (S ∩ B r), b ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in F '' (S ∩ B r), (ψ (r⁻¹ • (y - F p)) : ℝ≥0∞) ∂μ :=
        setLIntegral_mono (by fun_prop) htest
      _ ≤ _ := lintegral_mono_set hsub
  have hscale : ENNReal.ofReal r⁻¹ ^ j * ENNReal.ofReal r ^ j = 1 := by
    rw [ENNReal.ofReal_inv_of_pos hr', ← ENNReal.inv_pow, ENNReal.inv_mul_cancel hrn hrt]
  calc
    c = 1 * c := (one_mul _).symm
    _ = ENNReal.ofReal r⁻¹ ^ j * (b * (ENNReal.ofReal r ^ j * (J * (W / 2) / K))) := by
      rw [← hscale]
      dsimp only [c]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hmass zero_le).trans hintegral) zero_le

private theorem map_withDensity_of_embedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : MeasurableEmbedding f) (μ : Measure X) {d : Y → ℝ≥0∞} (hd : Measurable d) :
    (μ.map f).withDensity d = (μ.withDensity (d ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, hf.restrict_map, lintegral_map hd hf.measurable,
    hf.map_apply, withDensity_apply _ (hf.measurable hs)]
  rfl

private theorem patch_hausdorff_change (g g' : Metric n M) (A : Set M)
    {S : Set M} (hS : IsSubmanifoldPatch (n := n) j S) :
    MeasurableSet S ∧ ∃ d : M → ℝ≥0, Measurable d ∧
      (metricHausdorff g' j).restrict S =
        ((metricHausdorff g j).restrict S).withDensity (fun x ↦ (d x : ℝ≥0∞)) ∧
      ∀ᵐ x ∂(metricHausdorff g j).restrict (A ∩ S), ∀ v : Fin j → Space n,
        (∀ i k, g.inner x (v i) (v k) = if i = k then 1 else 0) →
        IsApproximateTangent A x v → (d x : ℝ) = frameVolume g' x v := by
  obtain ⟨U, f, hU, hf, hEmb, hInj, rfl⟩ := hS
  let e : U → M := fun u ↦ f u
  have he : MeasurableEmbedding e := patch_reparametrization hU hEmb
  have heSub := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hRange : range e = f '' U := by ext x; simp [e]
  let ρ := (volume : Measure (Space j)).comap (Subtype.val : U → Space j)
  let J (h : Metric n M) (u : U) := frameVolume h (f u) (patchFrame f U u)
  let K (h : Metric n M) (u : U) := ENNReal.ofReal (J h u)
  have hcont (h : Metric n M) : Continuous (J h) :=
    continuousOn_iff_continuous_restrict.mp (continuousOn_frameVolume_patchFrame h f hU hf)
  have hm (h : Metric n M) : Measurable (K h) := ENNReal.measurable_ofReal.comp (hcont h).measurable
  have hpos (h : Metric n M) (u : U) : 0 < J h u := by
    have hInjOn : InjOn f U := fun p hp q hq hpq ↦
      congrArg Subtype.val (hEmb.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq)
    exact (local_riemannian_patch_bounds h hU hf hInjOn u.2 (hInj u u.2)).1
  let δ (u : U) := Real.toNNReal (J g' u / J g u)
  have hδ : Measurable δ := measurable_real_toNNReal.comp ((hcont g').measurable.div (hcont g).measurable)
  obtain ⟨d, hd, hdE⟩ := he.exists_measurable_extend hδ (fun _ ↦ ⟨0⟩)
  have hdE' (u : U) : d (e u) = δ u := congrFun hdE u
  have hdReal (u : U) : (d (e u) : ℝ) = J g' u / J g u := by
    rw [hdE', Real.coe_toNNReal _ (div_nonneg (hpos g' u).le (hpos g u).le)]
  have harea (h : Metric n M) : (metricHausdorff h j).comap e = ρ.withDensity (K h) :=
    patch_area h hU hf hEmb hInj
  have hd' : Measurable (fun x ↦ (d x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp hd
  rw [← hRange]
  refine ⟨he.measurableSet_range, d, hd, ?_, ?_⟩
  · rw [← he.map_comap, ← he.map_comap, map_withDensity_of_embedding he _ hd', harea, harea,
      ← withDensity_mul _ (hm g) (hd'.comp he.measurable)]
    congr 2
    funext u
    change ENNReal.ofReal (J g' u) = ENNReal.ofReal (J g u) * ↑(d (e u))
    rw [← ENNReal.ofReal_coe_nnreal, hdReal, ← ENNReal.ofReal_mul (hpos g u).le,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (hpos g u).ne']
  · let T := U ∩ f ⁻¹' A
    have himage : Subtype.val '' (e ⁻¹' A) = T := by ext u; simp [e, T, and_comm]
    let P (x : Space j) : Prop := ∀ (a : Space j) {δ₀ : ℝ}, 0 < δ₀ →
      Tendsto (fun r : ℝ ↦
        volume (T ∩ Metric.closedBall (x + r • a) (r * δ₀)) /
          volume (Metric.closedBall (x + r • a) (r * δ₀)))
        (𝓝[>] (0 : ℝ)) (𝓝 1)
    have hpd : ∀ᵐ u : U ∂ρ.restrict (e ⁻¹' A), P u := by
      change ∀ᵐ u : U ∂((volume : Measure (Space j)).comap Subtype.val).restrict (e ⁻¹' A), _
      rw [heSub.restrict_comap, himage]
      apply (ae_restrict_iff_subtype (p := P) hU.measurableSet).mp
      rw [Measure.restrict_restrict hU.measurableSet,
        inter_eq_right.mpr (show T ⊆ U from inter_subset_left)]
      exact ae_offcenter_density T
    rw [← Measure.restrict_restrict' he.measurableSet_range, ← he.map_comap,
      he.restrict_map, he.ae_map_iff, harea]
    apply ((withDensity_absolutelyContinuous ρ (K g)).restrict _).ae_le
    filter_upwards [hpd] with u hu v hv htan
    rw [hdReal]
    exact frameVolume_ratio g g' (f u) (patchFrame f U u) v
      (patchFrame_mem_approx hU hf u.2 (hInj u u.2) hu htan) (hpos g u) hv

private theorem restrict_withDensity_of_nullMeasurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A : Set X} (hA : NullMeasurableSet A μ) (d : X → ℝ≥0∞) :
    (μ.withDensity d).restrict A = (μ.restrict A).withDensity d := by
  obtain ⟨B, hB, hAB⟩ := hA
  rw [Measure.restrict_congr_set hAB,
    Measure.restrict_congr_set ((withDensity_absolutelyContinuous μ d).ae_eq hAB),
    restrict_withDensity hB]

-- Glue the patch densities on a disjoint measurable refinement of the cover.
set_option maxHeartbeats 500000 in
private theorem hausdorff_change (g g' : Metric n M) (A : Set M)
    (hA : NullMeasurableSet A (metricHausdorff g j))
    (hcover : HasRectifiableCover (n := n) j (metricHausdorff g j) A) :
    ∃ d : M → ℝ≥0, Measurable d ∧
      (metricHausdorff g' j).restrict A =
        ((metricHausdorff g j).restrict A).withDensity (fun x ↦ (d x : ℝ≥0∞)) ∧
      ∀ᵐ x ∂(metricHausdorff g j).restrict A, ∀ v : Fin j → Space n,
        (∀ i k, g.inner x (v i) (v k) = if i = k then 1 else 0) →
        IsApproximateTangent A x v → (d x : ℝ) = frameVolume g' x v := by
  classical
  let μ := metricHausdorff g j
  let ν := metricHausdorff g' j
  have hac : ν ≪ μ := absolutelyContinuous_of_locally_le_smul (local_measure_comparison g g')
  obtain ⟨sheets, hcount, hpatch, hnull⟩ := hcover
  rcases sheets.eq_empty_or_nonempty with hE | hNE
  · simp only [hE, sUnion_empty, sdiff_empty] at hnull
    have hμ : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hnull
    have hν : ν.restrict A = 0 := Measure.restrict_eq_zero.mpr (hac hnull)
    refine ⟨fun _ ↦ 0, measurable_const, ?_, ?_⟩
    · change ν.restrict A = (μ.restrict A).withDensity _
      simp [hμ, hν]
    · change ∀ᵐ x ∂μ.restrict A, _
      simp [hμ]
  obtain ⟨S, hS⟩ := hcount.exists_eq_range hNE
  have hsu : ⋃₀ sheets = ⋃ i, S i := by rw [hS, sUnion_range]
  have hlocal (i : ℕ) := patch_hausdorff_change g g' A (hpatch (S i) (hS ▸ mem_range_self i))
  have hSM (i : ℕ) : MeasurableSet (S i) := (hlocal i).1
  choose d hd hformula htan using fun i ↦ (hlocal i).2
  let B := disjointed S
  have hBM (i : ℕ) : MeasurableSet (B i) := MeasurableSet.disjointed hSM i
  have hBd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed S
  have hBS (i : ℕ) : B i ⊆ S i := disjointed_subset S i
  let D (x : M) := (⨆ i : ℕ, (B i).indicator (fun y ↦ (d i y : ℝ≥0∞)) x).toNNReal
  have hD : Measurable D := ENNReal.measurable_toNNReal.comp (Measurable.iSup
    (fun i ↦ (ENNReal.continuous_coe.measurable.comp (hd i)).indicator (hBM i)))
  have hDB (i : ℕ) : EqOn D (d i) (B i) := by
    intro x hx
    have hh : (⨆ k : ℕ, (B k).indicator (fun y ↦ (d k y : ℝ≥0∞)) x) = (d i x : ℝ≥0∞) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun k ↦ ?_
        by_cases hik : i = k
        · subst k
          exact (indicator_of_mem hx _).le
        · have hx' : x ∉ B k := fun h ↦ Set.disjoint_left.mp (hBd hik) hx h
          simp [hx']
      · calc
          (d i x : ℝ≥0∞) = (B i).indicator (fun y ↦ (d i y : ℝ≥0∞)) x :=
            (indicator_of_mem hx (fun y ↦ (d i y : ℝ≥0∞))).symm
          _ ≤ _ := le_iSup (fun k : ℕ ↦ (B k).indicator (fun y ↦ (d k y : ℝ≥0∞)) x) i
    simp [D, hh]
  have hsum (ρ : Measure M) (hρ : ρ (A \ ⋃₀ sheets) = 0) :
      ρ.restrict A = Measure.sum (fun i ↦ (ρ.restrict A).restrict (B i)) := by
    rw [← Measure.restrict_iUnion hBd hBM, show ⋃ i, B i = ⋃₀ sheets from
      iUnion_disjointed.trans hsu.symm]
    symm
    apply Measure.restrict_eq_self_of_ae_mem
    have hM : MeasurableSet (⋃₀ sheets) := hsu.symm ▸ MeasurableSet.iUnion hSM
    rw [ae_iff]
    change ρ.restrict A (⋃₀ sheets)ᶜ = 0
    rw [Measure.restrict_apply hM.compl]
    simpa [Set.sdiff_eq, inter_comm] using hρ
  have hsumμ := hsum μ hnull
  have hsumν := hsum ν (hac hnull)
  refine ⟨D, hD, ?_, ?_⟩
  · change ν.restrict A = (μ.restrict A).withDensity _
    rw [hsumν, hsumμ, withDensity_sum]
    congr 1
    funext i
    have hh := congrArg (fun τ : Measure M ↦ τ.restrict (B i)) (hformula i)
    change (ν.restrict (S i)).restrict (B i) =
      (((μ.restrict (S i)).withDensity (fun x ↦ (d i x : ℝ≥0∞))).restrict (B i)) at hh
    rw [Measure.restrict_restrict_of_subset (hBS i), restrict_withDensity (hBM i),
      Measure.restrict_restrict_of_subset (hBS i)] at hh
    calc
      _ = (ν.restrict (B i)).restrict A := Measure.restrict_comm (hBM i)
      _ = ((μ.restrict (B i)).restrict A).withDensity (fun x ↦ (d i x : ℝ≥0∞)) := by
        rw [hh, restrict_withDensity_of_nullMeasurable
          (hA.mono_ac Measure.absolutelyContinuous_restrict)]
      _ = _ := by
        rw [← Measure.restrict_comm (hBM i)]
        apply withDensity_congr_ae
        exact ((hDB i).aeEq_restrict (μ := μ.restrict A) (hBM i)).symm.mono
          (fun _ hx ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hx)
  · change ∀ᵐ x ∂μ.restrict A, _
    rw [hsumμ, Measure.ae_sum_iff]
    intro i
    have hh := htan i
    rw [Set.inter_comm, ← Measure.restrict_restrict (hSM i)] at hh
    have hhi := ae_restrict_of_ae_restrict_of_subset (hBS i) hh
    filter_upwards [hhi, ae_restrict_mem (μ := μ.restrict A) (hBM i)] with x hx hxB v hv htv
    rw [hDB i hxB]
    exact hx v hv htv

private theorem locallyIntegrable_of_locally_le_smul {μ ν : Measure M} {f : M → ℝ}
    (h : ∀ p : M, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, ν.restrict U ≤ (C : ℝ≥0∞) • μ.restrict U)
    (hf : LocallyIntegrable f μ) : LocallyIntegrable f ν := by
  intro p
  obtain ⟨U, hp, C, hC⟩ := h p
  obtain ⟨W, hW, hfW⟩ := hf p
  obtain ⟨V, hVW, hVo, hpV⟩ := mem_nhds_iff.mp hW
  have hV := hVo.mem_nhds hpV
  have hfV := hfW.mono_set hVW
  refine ⟨V ∩ U, inter_mem hV hp, ?_⟩
  have hle := Measure.restrict_mono_measure hC V
  rw [Measure.restrict_restrict hVo.measurableSet, Measure.restrict_smul,
    Measure.restrict_restrict hVo.measurableSet] at hle
  have hm : IntegrableOn f (V ∩ U) μ := hfV.mono_set inter_subset_left
  exact (hm.smul_measure ENNReal.coe_ne_top).mono_measure hle

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_352985.main := by
  intro n j M _ _ _ _ _ _ _ g g' T hT
  obtain ⟨A, ξ, θ, hA, hcover, hξ, hθ, hframe, hrep⟩ := hT
  let μ := metricHausdorff g j
  let ν := metricHausdorff g' j
  have hloc : ∀ p : M, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0,
      ν.restrict U ≤ (C : ℝ≥0∞) • μ.restrict U :=
    local_measure_comparison g g'
  have hac : ν ≪ μ := absolutelyContinuous_of_locally_le_smul hloc
  have hA' := hA.mono_ac hac
  have hlocA : ∀ p : M, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0,
      (ν.restrict A).restrict U ≤ (C : ℝ≥0∞) • (μ.restrict A).restrict U := by
    intro p
    obtain ⟨U, hp, C, hC⟩ := hloc p
    refine ⟨U, hp, C, ?_⟩
    have hle := Measure.restrict_mono_measure hC A
    rw [Measure.restrict_restrict₀' hA', Measure.restrict_restrict₀' hA]
    have hm : NullMeasurableSet A (μ.restrict U) :=
      hA.mono_ac Measure.absolutelyContinuous_restrict
    have hn : NullMeasurableSet A (ν.restrict U) :=
      hA'.mono_ac Measure.absolutelyContinuous_restrict
    rw [Measure.restrict_smul, Measure.restrict_restrict₀ hm,
      Measure.restrict_restrict₀ hn] at hle
    simpa only [Set.inter_comm A U] using hle
  obtain ⟨d, hd, hdens, hdet⟩ := hausdorff_change g g' A hA hcover
  let ξ' : M → Multivector n j := fun x ↦ ((d x : ℝ)⁻¹) • ξ x
  refine ⟨A, ξ', θ, hA', ?_, ?_, locallyIntegrable_of_locally_le_smul hlocA hθ, ?_, ?_⟩
  · obtain ⟨sheets, hs, hs', hnull⟩ := hcover
    exact ⟨sheets, hs, hs', hac hnull⟩
  · intro p α
    have hmeas := (hξ p α).mono_ac ((hac.restrict A).restrict (chartAt (Space n) p).source)
    simp only [ξ', pair_smul]
    exact ((NNReal.continuous_coe.measurable.comp hd).inv.aemeasurable).mul hmeas
  · apply (hac.restrict A).ae_le
    filter_upwards [hframe, hdet] with x hx hdx
    obtain ⟨v, hv, htan, hξv⟩ := hx
    obtain ⟨_, w, hw, hspan, hwedge⟩ := change_frame g g' x v hv
    refine ⟨w, hw, approx_of_span_eq hspan htan, ?_⟩
    change (d x : ℝ)⁻¹ • ξ x = _ ∨ (d x : ℝ)⁻¹ • ξ x = _
    rw [hdx v hv htan]
    rcases hξv with hξv | hξv
    · rw [hξv]
      exact hwedge
    · rw [hξv, smul_neg]
      rcases hwedge with hwedge | hwedge
      · exact Or.inr (congrArg Neg.neg hwedge)
      · exact Or.inl (by rw [hwedge, neg_neg])
  · intro form
    change T.toLinearMap form = ∫ x, pair (form.1 x) (ξ' x) * (θ x : ℝ) ∂ν.restrict A
    rw [hdens, integral_withDensity_eq_integral_smul hd]
    rw [hrep form]
    apply integral_congr_ae
    filter_upwards [hframe, hdet] with x hx hdx
    obtain ⟨v, hv, htan, _⟩ := hx
    have hp : 0 < (d x : ℝ) := (hdx v hv htan).trans_gt (change_frame g g' x v hv).1
    simp only [ξ', pair_smul, NNReal.smul_def, smul_eq_mul]
    field_simp [hp.ne']

end
