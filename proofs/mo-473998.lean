import OMAStatements.S_mo_473998

/-!
# Exhaustion with uniformly controlled level sets

The proof builds a finite regular partition on the base, lifts its local
subset sums, and smooths nested cutoffs while preserving the selected levels.
The local metric estimates and radial maps flatten entire ambient balls.
-/

section

open Set Filter Function Manifold
open scoped Topology ContDiff Manifold

namespace ControlledExhaustion

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [TopologicalSpace N]

/-- A compact base has a finite smooth partition supported in
neighborhoods on which the covering admits sheet coordinates. -/
theorem q0 (p : N → M) (hcov : IsCoveringMap p) :
    ∃ (s : Finset M) (U : s → Set M), (∀ i, IsOpen (U i)) ∧
      (∀ i : s, DiscreteTopology (p ⁻¹' {(i : M)})) ∧
      (∃ e : ∀ i : s, (p ⁻¹' U i) ≃ₜ U i × (p ⁻¹' {(i : M)}),
        ∀ i x, (e i x).1.1 = p x.1) ∧
      ∃ g : SmoothPartitionOfUnity s 𝓘(ℝ, E) M univ, g.IsSubordinate U := by
  classical
  choose U hx hU hUp e he using fun x : M => (hcov x).2
  have hcover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let V (i : s) := U i
  have hV (i : s) : IsOpen (V i) := hU i
  have hsV : (univ : Set M) ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hxi⟩
  refine ⟨s, V, hV, fun i => (hcov i).1, ⟨fun i => e i, fun i => he i⟩, ?_⟩
  exact SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V hV hsV

end ControlledExhaustion

end

section

open Function Set Filter MeasureTheory Manifold Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold

namespace ControlledExhaustion

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The Riemannian norm of the image of a coordinate vector under the
derivative of a coordinate parametrization. -/
noncomputable def q1 (φ : E → M) (x v : E) : ℝ≥0∞ :=
  ‖mfderiv 𝓘(ℝ, E) I φ x v‖ₑ

/-- The length of a path drawn in coordinates is obtained by integrating the
norm of its coordinate velocity in the pulled-back Riemannian metric. -/
theorem q2 {U : Set E} (hU : IsOpen U) {φ : E → M}
    (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ U) {a b : ℝ} {ζ : ℝ → E}
    (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) (hmap : MapsTo ζ (Icc a b) U) :
    pathELength I (φ ∘ ζ) a b =
      ∫⁻ t in Ioo a b, q1 (I := I) φ (ζ t) (fderiv ℝ ζ t 1) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hζt : DifferentiableAt ℝ ζ t :=
    ((hζ t ht').contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
  have hφt : MDifferentiableAt 𝓘(ℝ, E) I φ (ζ t) :=
    ((hφ (ζ t) (hmap ht')).contMDiffAt ((hU.mem_nhds (hmap ht')))).mdifferentiableAt one_ne_zero
  change ‖mfderiv 𝓘(ℝ, ℝ) I (φ ∘ ζ) t 1‖ₑ =
    q1 (I := I) φ (ζ t) (fderiv ℝ ζ t 1)
  rw [mfderiv_comp _ hφt hζt.mdifferentiableAt, ContinuousLinearMap.comp_apply,
    mfderiv_eq_fderiv, q1]
  rfl

/-- Scaling a coordinate path by `λ` scales its length by at most `λ K`
if the norm at a scaled point is at most `K` times the original norm. -/
theorem q3 {U : Set E} (hU : IsOpen U) {φ : E → M}
    (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ U) {a b : ℝ} {ζ : ℝ → E}
    (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) (hmap : MapsTo ζ (Icc a b) U)
    (p : E) (l K : ℝ≥0)
    (hmap' : MapsTo (fun t => p + (l : ℝ) • (ζ t - p)) (Icc a b) U)
    (hK : ∀ t ∈ Icc a b, ∀ v : E,
      q1 (I := I) φ (p + (l : ℝ) • (ζ t - p)) v ≤
        (K : ℝ≥0∞) * q1 (I := I) φ (ζ t) v) :
    pathELength I (φ ∘ fun t => p + (l : ℝ) • (ζ t - p)) a b ≤
      ((l * K : ℝ≥0) : ℝ≥0∞) * pathELength I (φ ∘ ζ) a b := by
  have hs : ContDiffOn ℝ 1 (fun t => p + (l : ℝ) • (ζ t - p)) (Icc a b) :=
    contDiffOn_const.add ((hζ.sub contDiffOn_const).const_smul (l : ℝ))
  rw [q2 hU hφ hs hmap', q2 hU hφ hζ hmap]
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hd : HasFDerivAt ζ (fderiv ℝ ζ t) t :=
    (((hζ t ht').contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasFDerivAt
  have hd' : HasFDerivAt (fun t => p + (l : ℝ) • (ζ t - p)) ((l : ℝ) • fderiv ℝ ζ t) t :=
    ((hd.sub_const p).const_smul (l : ℝ)).const_add p
  change q1 (I := I) φ (p + (l : ℝ) • (ζ t - p))
      (fderiv ℝ (fun t => p + (l : ℝ) • (ζ t - p)) t 1) ≤
    ((l * K : ℝ≥0) : ℝ≥0∞) * q1 (I := I) φ (ζ t) (fderiv ℝ ζ t 1)
  rw [hd'.fderiv, smul_apply]
  have hsNorm (x v : E) : q1 (I := I) φ x ((l : ℝ) • v) =
      (l : ℝ≥0∞) * q1 (I := I) φ x v := by
    let w : TangentSpace 𝓘(ℝ, E) x := v
    let A := mfderiv 𝓘(ℝ, E) I φ x
    change ‖A ((l : ℝ) • w)‖ₑ = (l : ℝ≥0∞) * ‖A w‖ₑ
    rw [A.map_smul, enorm_smul,
      Real.enorm_eq_ofReal (NNReal.coe_nonneg l), ENNReal.ofReal_coe_nnreal]
  rw [hsNorm, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK t ht' (fderiv ℝ ζ t 1)) zero_le

end ControlledExhaustion

end

section

open Function Set Filter MeasureTheory Manifold Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold

namespace ControlledExhaustion

variable {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

/-- The coordinate length dominates straight distance in the model space. -/
theorem q4 {a b : ℝ} {ζ : ℝ → E}
    (hab : a ≤ b) (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) :
    edist (ζ a) (ζ b) ≤ ∫⁻ t in Ioo a b, ‖fderiv ℝ ζ t 1‖ₑ := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  refine (riemannianEDist_le_pathELength hζ.contMDiffOn rfl rfl hab).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  simp only [mfderiv_eq_fderiv, enorm_tangentSpace_vectorSpace]
  rfl

omit [IsRiemannianManifold I M] in
/-- A lower bound for the metric on coordinate vectors gives a length bound
for any path contained in the coordinate neighborhood. -/
theorem q5 {U : Set E} (hU : IsOpen U)
    {φ : E → M} (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ U) {a b : ℝ} {ζ : ℝ → E}
    (hab : a ≤ b) (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) (hmap : MapsTo ζ (Icc a b) U)
    (l : ℝ≥0) (hl : ∀ x ∈ U, ∀ v : E,
      (l : ℝ≥0∞) * ‖v‖ₑ ≤ q1 (I := I) φ x v) :
    (l : ℝ≥0∞) * edist (ζ a) (ζ b) ≤ pathELength I (φ ∘ ζ) a b := by
  refine (mul_le_mul_of_nonneg_left (q4 hab hζ) zero_le).trans ?_
  rw [q2 hU hφ hζ hmap, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  exact fun t ht => hl (ζ t) (hmap ⟨ht.1.le, ht.2.le⟩) (fderiv ℝ ζ t 1)

/-- The straight coordinate segment gives the upper distance comparison. -/
theorem q6 {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {φ : E → M} (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) (L : ℝ≥0)
    (hL : ∀ z ∈ U, ∀ v : E,
      q1 (I := I) φ z v ≤ (L : ℝ≥0∞) * ‖v‖ₑ) :
    edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * edist x y := by
  let ζ := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hζ : ContDiffOn ℝ 1 ζ (Icc 0 1) := ζ.contDiff.contDiffOn
  have hmap : MapsTo ζ (Icc 0 1) U := by
    apply image_subset_iff.mp
    rw [show (ζ : ℝ → E) = AffineMap.lineMap x y by
      exact ContinuousAffineMap.coe_lineMap_eq (R := ℝ) x y,
      ← segment_eq_image_lineMap (𝕜 := ℝ) x y]
    exact hconv.segment_subset hx hy
  rw [IsRiemannianManifold.out (I := I)]
  refine (riemannianEDist_le_pathELength (hφ.comp hζ.contMDiffOn hmap) ?_ ?_
    zero_le_one).trans ?_
  · simp [ζ, ContinuousAffineMap.coe_lineMap_eq]
  · simp [ζ, ContinuousAffineMap.coe_lineMap_eq]
  rw [q2 hU hφ hζ hmap]
  have hseg : (∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ ζ t 1‖ₑ) = edist x y := by
    rw [← lintegral_fderiv_lineMap_eq_edist, ← restrict_Ioo_eq_restrict_Icc]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ‖fderiv ℝ ζ t 1‖ₑ = ‖fderivWithin ℝ ζ (Icc 0 1) t 1‖ₑ
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1.le, ht.2.le⟩)
      ζ.differentiableAt]
  rw [← hseg, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact setLIntegral_mono' measurableSet_Ioo
    (fun t ht => hL (ζ t) (hmap ⟨ht.1.le, ht.2.le⟩) (fderiv ℝ ζ t 1))

/-- Sufficiently short paths between points in a small metric ball can be
written in any coordinate neighborhood containing the concentric triple ball. -/
theorem q7 (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source) (q : M) (r : ℝ≥0∞)
    (hr : Metric.eball q (r + r + r) ⊆ e.source)
    {x y : M} (hx : x ∈ Metric.eball q r) (hy : y ∈ Metric.eball q r)
    {c : ℝ≥0∞} (hc : edist x y < c) :
    ∃ ζ : ℝ → E, ContDiffOn ℝ 1 ζ (Icc 0 1) ∧ MapsTo ζ (Icc 0 1) e.target ∧
      ζ 0 = e x ∧ ζ 1 = e y ∧ pathELength I (e.symm ∘ ζ) 0 1 < c := by
  have hxy : edist x y < r + r := (edist_triangle x q y).trans_lt
    (ENNReal.add_lt_add hx ((edist_comm q y).symm ▸ hy))
  have hshort : riemannianEDist I x y < min c (r + r) := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact lt_min hc hxy
  obtain ⟨γ, hγx, hγy, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hshort zero_lt_one
  have hsource : MapsTo γ (Icc 0 1) e.source := by
    intro t ht
    have htx : edist (γ t) x < r + r := by
      rw [edist_comm, IsRiemannianManifold.out (I := I)]
      refine (riemannianEDist_le_pathELength
        (hγ.contMDiffOn.mono (Icc_subset_Icc le_rfl ht.2)) hγx rfl ht.1).trans_lt ?_
      exact (pathELength_mono le_rfl ht.2).trans_lt (hlen.trans_le (min_le_right _ _))
    exact hr ((edist_triangle _ x _).trans_lt (ENNReal.add_lt_add htx hx))
  let ζ := e ∘ γ
  have hζ : ContDiffOn ℝ 1 ζ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (he.comp hγ.contMDiffOn hsource)
  refine ⟨ζ, hζ, e.mapsTo.comp hsource, by simp [ζ, hγx], by simp [ζ, hγy], ?_⟩
  have hlen' : pathELength I (e.symm ∘ ζ) 0 1 = pathELength I γ 0 1 :=
    pathELength_congr (fun t ht => e.left_inv (hsource ht))
  exact hlen' ▸ hlen.trans_le (min_le_left _ _)

/-- A coordinate lower norm bound controls ambient distances between pairs
in the smaller metric ball. -/
theorem q8 (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target) (q : M) (r : ℝ≥0∞)
    (hr : Metric.eball q (r + r + r) ⊆ e.source)
    {x y : M} (hx : x ∈ Metric.eball q r) (hy : y ∈ Metric.eball q r)
    (l : ℝ≥0) (hl : ∀ z ∈ e.target, ∀ v : E,
      (l : ℝ≥0∞) * ‖v‖ₑ ≤ q1 (I := I) e.symm z v) :
    (l : ℝ≥0∞) * edist (e x) (e y) ≤ edist x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨ζ, hζ, hmap, h0, h1, hlen⟩ := q7 e he q r hr hx hy hc
  rw [← h0, ← h1]
  exact (q5 e.open_target he' zero_le_one
    hζ hmap l hl).trans hlen.le

/-- If scaling changes the coordinate norm by a factor at most `K`,
distance from the center contracts by a factor at most `λ K`. -/
theorem q9 (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target)
    (hconv : Convex ℝ e.target) (q : M) (r : ℝ≥0∞)
    (hr : Metric.eball q (r + r + r) ⊆ e.source)
    {x y : M} (hx : x ∈ Metric.eball q r) (hy : y ∈ Metric.eball q r)
    (l K : ℝ≥0) (hl : l ≤ 1) (hK₀ : 0 < K)
    (hK : ∀ z ∈ e.target, ∀ v : E,
      q1 (I := I) e.symm (e x + (l : ℝ) • (z - e x)) v ≤
        (K : ℝ≥0∞) * q1 (I := I) e.symm z v) :
    edist x (e.symm (e x + (l : ℝ) • (e y - e x))) ≤
      ((l * K : ℝ≥0) : ℝ≥0∞) * edist x y := by
  have hxe : x ∈ e.source := by
    apply hr
    rw [Metric.mem_eball] at hx ⊢
    exact hx.trans_le (le_self_add.trans le_self_add)
  by_cases hl₀ : l = 0
  · simp [hl₀, e.left_inv hxe]
  let k : ℝ≥0∞ := ((l * K : ℝ≥0) : ℝ≥0∞)
  have hk₀ : k ≠ 0 := ENNReal.coe_ne_zero.mpr (mul_ne_zero hl₀ hK₀.ne')
  have hktop : k ≠ ⊤ := ENNReal.coe_ne_top
  change edist x (e.symm (e x + (l : ℝ) • (e y - e x))) ≤ k * edist x y
  rw [mul_comm k]
  apply (ENNReal.div_le_iff_le_mul (Or.inl hk₀) (Or.inl hktop)).mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  apply (ENNReal.div_le_iff_le_mul (Or.inl hk₀) (Or.inl hktop)).mpr
  have hpath {c' : ℝ≥0∞} (hc' : edist x y < c') :
      edist x (e.symm (e x + (l : ℝ) • (e y - e x))) ≤ k * c' := by
    obtain ⟨ζ, hζ, hζmap, h0, h1, hlen⟩ :=
      q7 e he q r hr hx hy hc'
    let γ : ℝ → E := fun t => e x + (l : ℝ) • (ζ t - e x)
    have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) :=
      contDiffOn_const.add ((hζ.sub contDiffOn_const).const_smul (l : ℝ))
    have hmap : MapsTo γ (Icc 0 1) e.target := fun t ht =>
      hconv.add_smul_sub_mem (e.map_source hxe) (hζmap ht)
        ⟨NNReal.coe_nonneg l, by exact_mod_cast hl⟩
    calc
      edist x (e.symm (e x + (l : ℝ) • (e y - e x))) =
          riemannianEDist I x (e.symm (e x + (l : ℝ) • (e y - e x))) :=
        IsRiemannianManifold.out (I := I) _ _
      _ ≤ pathELength I (e.symm ∘ γ) 0 1 :=
        riemannianEDist_le_pathELength (he'.comp hγ.contMDiffOn hmap)
          (by simp [γ, h0, e.left_inv hxe]) (by simp [γ, h1]) zero_le_one
      _ ≤ k * pathELength I (e.symm ∘ ζ) 0 1 :=
        q3 e.open_target he' hζ hζmap (e x) l K
          hmap (fun t ht v => hK (ζ t) (hζmap ht) v)
      _ ≤ k * c' := mul_le_mul_of_nonneg_left hlen.le zero_le
  simpa only [mul_comm c k] using hpath hc

end ControlledExhaustion

end

section

open Function Set Filter Manifold Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold Bundle RealInnerProductSpace

namespace ControlledExhaustion

variable {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The pulled-back Riemannian scalar product on constant coordinate vectors. -/
noncomputable def q10 (φ : E → M) (x v w : E) : ℝ :=
  inner ℝ (mfderiv 𝓘(ℝ, E) I φ x v) (mfderiv 𝓘(ℝ, E) I φ x w)

/-- The coefficients of the metric in a smooth coordinate map are
differentiable, including when the metric is defined as a bundle scalar product. -/
theorem q11 [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 F (fun x : M => TangentSpace I x)]
    {U : Set E} (hU : IsOpen U) {φ : E → M} (hφ : ContMDiffOn 𝓘(ℝ, E) I 2 φ U)
    (v w : E) : ContDiffOn ℝ 1 (fun x => q10 (I := I) φ x v w) U := by
  have ht := hφ.contMDiffOn_tangentMapWithin (m := 1) (by norm_num)
    (hU.uniqueDiffOn.uniqueMDiffOn)
  let D (u x : E) : TangentSpace I (φ x) := mfderiv[U] φ x u
  have hv (u : E) :
      ContMDiffOn 𝓘(ℝ, E) I.tangent 1
        (fun x => (Bundle.TotalSpace.mk' F (φ x) (D u x) : TangentBundle I M)) U := by
    let σ : E → TangentBundle 𝓘(ℝ, E) E := fun x => ⟨x, u⟩
    have hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 σ := by
      intro x
      apply (contMDiffAt_section (IB := 𝓘(ℝ, E)) (F := E)
        (E := fun z : E => TangentSpace 𝓘(ℝ, E) z) (s := fun _ => u) x).mpr
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    exact ht.comp hσ.contMDiffOn (fun x hx => hx)
  have hinner := ContMDiffOn.inner_bundle (IB := I) (F := F)
    (E := fun b : M => TangentSpace I b) (b := φ) (v := D v) (w := D w) (hv v) (hv w)
  apply contMDiffOn_iff_contDiffOn.mp
  apply hinner.congr
  intro x hx
  simp only [q10, D, mfderivWithin_of_mem_nhds (hU.mem_nhds hx)]

end ControlledExhaustion

end

section

open Function Set Filter Manifold Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold Bundle RealInnerProductSpace

namespace ControlledExhaustion

variable {ι F H M : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]


/-- The value of the pulled-back metric is the sum of its matrix entries
weighted by the corresponding two coordinates. -/
theorem q12 (φ : (EuclideanSpace ℝ ι) → M) (x v w : (EuclideanSpace ℝ ι)) :
    q10 (I := I) φ x v w =
      ∑ i, ∑ j, v i * w j * q10 (I := I) φ x ((EuclideanSpace.basisFun ι ℝ) i) ((EuclideanSpace.basisFun ι ℝ) j) := by
  classical
  have repr (v : (EuclideanSpace ℝ ι)) : (∑ i, v i • (EuclideanSpace.basisFun ι ℝ) i) = v := by
    simpa only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis] using
      (EuclideanSpace.basisFun ι ℝ).toBasis.sum_repr v
  let A : (EuclideanSpace ℝ ι) →ₗ[ℝ] TangentSpace I (φ x) := (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I φ x).toLinearMap
  change ⟪A v, A w⟫ = ∑ i, ∑ j, v i * w j * ⟪A ((EuclideanSpace.basisFun ι ℝ) i), A ((EuclideanSpace.basisFun ι ℝ) j)⟫
  conv_lhs => rw [← repr v, ← repr w]
  simp only [map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If the finitely many metric coefficients are Lipschitz, the difference
of the corresponding quadratic forms has a uniform bound on all vectors. -/
theorem q13 (φ : (EuclideanSpace ℝ ι) → M) {U : Set (EuclideanSpace ℝ ι)} (K : ι → ι → ℝ≥0)
    (hK : ∀ i j, LipschitzOnWith (K i j)
      (fun x => q10 (I := I) φ x ((EuclideanSpace.basisFun ι ℝ) i) ((EuclideanSpace.basisFun ι ℝ) j)) U)
    {x y : (EuclideanSpace ℝ ι)} (hx : x ∈ U) (hy : y ∈ U) (v : (EuclideanSpace ℝ ι)) :
    |q10 (I := I) φ x v v - q10 (I := I) φ y v v| ≤
      (∑ i, ∑ j, (K i j : ℝ)) * dist x y * ‖v‖ ^ 2 := by
  classical
  have hv (i : ι) : |v i| ≤ ‖v‖ := by
    simpa only [EuclideanSpace.basisFun_inner,
      (EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one i, one_mul] using
      abs_real_inner_le_norm ((EuclideanSpace.basisFun ι ℝ) i) v
  rw [q12, q12, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have h := (hK i j).dist_le_mul x hx y hy
  rw [Real.dist_eq] at h
  rw [abs_mul, abs_mul, pow_two]
  calc
    _ ≤ ‖v‖ * ‖v‖ * ((K i j : ℝ) * dist x y) := by gcongr <;> exact hv _
    _ = _ := by ring

/-- The metric coefficients have a common Lipschitz neighborhood. -/
theorem q14 [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 F (fun x : M => TangentSpace I x)]
    (φ : (EuclideanSpace ℝ ι) → M) {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ ι)) I 2 φ U)
    {q : (EuclideanSpace ℝ ι)} (hq : q ∈ U) :
    ∃ r > 0, Metric.ball q r ⊆ U ∧ ∃ K : ι → ι → ℝ≥0,
      ∀ i j, LipschitzOnWith (K i j)
        (fun x => q10 (I := I) φ x ((EuclideanSpace.basisFun ι ℝ) i) ((EuclideanSpace.basisFun ι ℝ) j)) (Metric.ball q r) := by
  classical
  have hlocal (ij : ι × ι) := ((q11 hU hφ ((EuclideanSpace.basisFun ι ℝ) ij.1) ((EuclideanSpace.basisFun ι ℝ) ij.2)).contDiffAt
    (hU.mem_nhds hq)).exists_lipschitzOnWith
  choose K T hT hKT using hlocal
  have hm : U ∩ (⋂ ij : ι × ι, T ij) ∈ 𝓝 q :=
    inter_mem (hU.mem_nhds hq) (Filter.iInter_mem.mpr hT)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨r, hr, fun x hx => (hrU hx).1, fun i j => K (i, j), fun i j => ?_⟩
  exact (hKT (i, j)).mono (fun x hx => mem_iInter.mp (hrU hx).2 (i, j))

end ControlledExhaustion

end

section

open Function Set Filter Manifold Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold Bundle RealInnerProductSpace

namespace ControlledExhaustion

variable {ι F H M : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]


/-- The pulled-back Riemannian norm in a fixed coordinate neighborhood. -/
noncomputable def q15 (φ : (EuclideanSpace ℝ ι) → M) (x v : (EuclideanSpace ℝ ι)) : ℝ :=
  ‖mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I φ x v‖

theorem q16 (φ : (EuclideanSpace ℝ ι) → M) (x v : (EuclideanSpace ℝ ι)) :
    q10 (I := I) φ x v v = q15 (I := I) φ x v ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- An injective coordinate derivative has positive lower and finite upper
norm bounds. The extrema are taken on the Euclidean unit sphere. -/
theorem q17 [Nonempty ι] (φ : (EuclideanSpace ℝ ι) → M) (q : (EuclideanSpace ℝ ι))
    (hinj : Injective fun v : (EuclideanSpace ℝ ι) => mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I φ q v) :
    ∃ l L : ℝ, 0 < l ∧ 0 ≤ L ∧ ∀ v : (EuclideanSpace ℝ ι),
      l * ‖v‖ ≤ q15 (I := I) φ q v ∧
        q15 (I := I) φ q v ≤ L * ‖v‖ := by
  classical
  let A : (EuclideanSpace ℝ ι) →L[ℝ] TangentSpace I (φ q) := mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I φ q
  let S := Metric.sphere (0 : (EuclideanSpace ℝ ι)) 1
  have hne : S.Nonempty := by
    let i : ι := Classical.choice inferInstance
    refine ⟨EuclideanSpace.basisFun ι ℝ i, ?_⟩
    simpa only [S, Metric.mem_sphere, dist_zero_right] using
      (EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one i
  have hcompact : IsCompact S := isCompact_sphere _ _
  have hc : ContinuousOn (fun v : (EuclideanSpace ℝ ι) => ‖A v‖) S := A.continuous.norm.continuousOn
  obtain ⟨a, ha, hamin⟩ := hcompact.exists_isMinOn hne hc
  obtain ⟨b, hb, hbmax⟩ := hcompact.exists_isMaxOn hne hc
  have ha₁ : ‖a‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using ha
  have ha₀ : a ≠ 0 := by
    intro he
    simp [he] at ha₁
  have hA₀ : A a ≠ 0 := fun hz =>
    ha₀ (hinj (hz.trans (A.map_zero).symm))
  refine ⟨‖A a‖, ‖A b‖, norm_pos_iff.mpr hA₀, norm_nonneg _, fun v => ?_⟩
  change ‖A a‖ * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ ‖A b‖ * ‖v‖
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ S := by
    change dist u 0 = 1
    rw [dist_zero_right, show u = ‖v‖⁻¹ • v from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have heu : ‖A u‖ = ‖A v‖ / ‖v‖ := by
    rw [show u = ‖v‖⁻¹ • v from rfl, A.map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), div_eq_mul_inv, mul_comm]
  have hl : ‖A a‖ ≤ ‖A u‖ := hamin hu
  have hL : ‖A u‖ ≤ ‖A b‖ := hbmax hu
  rw [heu] at hl hL
  exact ⟨(le_div_iff₀ hp).mp hl, (div_le_iff₀ hp).mp hL⟩

private theorem q18 (p z : (EuclideanSpace ℝ ι)) {s : ℝ} (hs : s ≤ 1) :
    dist (p + s • (z - p)) z = (1 - s) * dist p z := by
  have h : p + s • (z - p) - z = (1 - s) • (p - z) := by module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs), ← dist_eq_norm]

/-- On a sufficiently small coordinate ball, the Riemannian norm is
uniformly comparable to the model norm, and contracting a point along
a chord changes the norm of a fixed vector by at most a linear factor. -/
theorem q19 [Nonempty ι] [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 F (fun x : M => TangentSpace I x)]
    (φ : (EuclideanSpace ℝ ι) → M) {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ ι)) I 2 φ U)
    {q : (EuclideanSpace ℝ ι)} (hq : q ∈ U) (hinj : Injective fun v : (EuclideanSpace ℝ ι) => mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I φ q v) :
    ∃ r > 0, Metric.ball q r ⊆ U ∧ ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
      (∀ x ∈ Metric.ball q r, ∀ v : (EuclideanSpace ℝ ι),
        l * ‖v‖ ≤ q15 (I := I) φ x v ∧
          q15 (I := I) φ x v ≤ L * ‖v‖) ∧
      ∀ p ∈ Metric.ball q r, ∀ z ∈ Metric.ball q r, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ v : (EuclideanSpace ℝ ι),
        q15 (I := I) φ (p + s • (z - p)) v ≤
          (1 + (1 - s) / 2) * q15 (I := I) φ z v := by
  classical
  obtain ⟨δ, hδ, hδU, K, hK⟩ := q14 φ hU hφ hq
  obtain ⟨l₀, L₀, hl₀, hL₀, hbase⟩ := q17 φ q hinj
  let C : ℝ := ∑ i, ∑ j, (K i j : ℝ)
  let a : ℝ := l₀ ^ 2
  let b : ℝ := L₀ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := sq_nonneg _
  let r := min δ (a / (8 * (C + 1)))
  have hr : 0 < r := lt_min hδ (by positivity)
  have hrδ : Metric.ball q r ⊆ Metric.ball q δ := Metric.ball_subset_ball (min_le_left _ _)
  have hCr : C * r ≤ a / 8 := calc
    _ ≤ (C + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    _ ≤ (C + 1) * (a / (8 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = a / 8 := by field_simp
  let G (x v : (EuclideanSpace ℝ ι)) := q15 (I := I) φ x v ^ 2
  have hvariation {x y : (EuclideanSpace ℝ ι)} (hx : x ∈ Metric.ball q r) (hy : y ∈ Metric.ball q r) (v : (EuclideanSpace ℝ ι)) :
      |G x v - G y v| ≤ C * dist x y * ‖v‖ ^ 2 := by
    simpa only [G, q16] using
      q13 φ K hK (hrδ hx) (hrδ hy) v
  have hGbase (v : (EuclideanSpace ℝ ι)) : a * ‖v‖ ^ 2 ≤ G q v ∧ G q v ≤ b * ‖v‖ ^ 2 := by
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ l₀ * ‖v‖) (hbase v).1 2
    have hL := pow_le_pow_left₀ (by exact norm_nonneg _) (hbase v).2 2
    simpa only [mul_pow, a, b, G] using And.intro hl hL
  have hG (x : (EuclideanSpace ℝ ι)) (hx : x ∈ Metric.ball q r) (v : (EuclideanSpace ℝ ι)) :
      a / 2 * ‖v‖ ^ 2 ≤ G x v ∧ G x v ≤ (b + a / 2) * ‖v‖ ^ 2 := by
    have hdiff := hvariation hx (Metric.mem_ball_self hr) v
    have hdist : dist x q ≤ r := (Metric.mem_ball.mp hx).le
    have hsmall : |G x v - G q v| ≤ a / 8 * ‖v‖ ^ 2 :=
      hdiff.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hdist hC).trans hCr) (sq_nonneg _))
    have hl := neg_le_of_abs_le hsmall
    have hL := le_of_abs_le hsmall
    have ha' := mul_nonneg ha.le (sq_nonneg ‖v‖)
    exact ⟨by linarith only [hl, (hGbase v).1, ha'],
      by linarith only [hL, (hGbase v).2, ha']⟩
  let l := Real.sqrt (a / 2)
  let L := Real.sqrt (b + a / 2)
  have hl : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  refine ⟨r, hr, hrδ.trans hδU, l, L, hl, hL, ?_, ?_⟩
  · intro x hx v
    have h := hG x hx v
    constructor
    · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow, show l ^ 2 = a / 2 from Real.sq_sqrt (by positivity)]
      exact h.1
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, show L ^ 2 = b + a / 2 from Real.sq_sqrt (by positivity)]
      exact h.2
  intro p hp z hz s hs₀ hs₁ v
  let w := p + s • (z - p)
  have hw : w ∈ Metric.ball q r :=
    (convex_ball q r).add_smul_sub_mem hp hz ⟨hs₀, hs₁⟩
  have hpz : dist p z ≤ 2 * r := by
    have h1 : dist p q < r := Metric.mem_ball.mp hp
    have h2 : dist z q < r := Metric.mem_ball.mp hz
    have h := dist_triangle p q z
    rw [dist_comm q z] at h
    linarith only [h, h1, h2]
  have hCw : C * dist w z ≤ (1 - s) * (a / 4) := calc
    _ = (1 - s) * (C * dist p z) := by rw [q18 p z hs₁]; ring
    _ ≤ (1 - s) * (2 * (C * r)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs₁)
      calc
        _ ≤ C * (2 * r) := mul_le_mul_of_nonneg_left hpz hC
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hCr]) (sub_nonneg.mpr hs₁)
  have hGscale : G w v ≤ (1 + (1 - s) / 2) * G z v := by
    have hdiff := le_of_abs_le (hvariation hw hz v)
    have hdiff' := mul_le_mul_of_nonneg_right hCw (sq_nonneg ‖v‖)
    have hlow := mul_le_mul_of_nonneg_left (hG z hz v).1
      (show 0 ≤ (1 - s) / 2 by linarith)
    linarith only [hdiff, hdiff', hlow]
  let K' := 1 + (1 - s) / 2
  have hK' : 1 ≤ K' := by dsimp [K']; linarith
  have hK'₀ : 0 ≤ K' := zero_le_one.trans hK'
  change q15 (I := I) φ w v ≤ K' * q15 (I := I) φ z v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK'₀ (norm_nonneg _))).mp
  rw [mul_pow]
  refine hGscale.trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change K' ≤ K' ^ 2
  rw [pow_two]
  exact le_mul_of_one_le_left hK'₀ hK'

end ControlledExhaustion

end

section

open Function Set Filter Manifold Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold Bundle

namespace ControlledExhaustion

variable {ι F H M : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]


noncomputable def q20 (s : ℝ≥0) : ℝ≥0 := 1 + (1 - s) / 2

theorem q21 {s : ℝ≥0} (hs : s ≤ 1) :
    (q20 s : ℝ) = 1 + (1 - (s : ℝ)) / 2 := by
  simp [q20, NNReal.coe_sub hs]

theorem q22 (φ : (EuclideanSpace ℝ ι) → M) (x v : (EuclideanSpace ℝ ι)) :
    q1 (I := I) φ x v = ENNReal.ofReal (q15 (I := I) φ x v) := by
  simp only [q1, q15, ofReal_norm]

/-- The local norm bounds in the extended-norm form used to integrate
lengths of Riemannian paths. -/
theorem q23 [Nonempty ι] [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 F (fun x : M => TangentSpace I x)]
    (φ : (EuclideanSpace ℝ ι) → M) {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ ι)) I 2 φ U)
    {q : (EuclideanSpace ℝ ι)} (hq : q ∈ U) (hinj : Injective fun v : (EuclideanSpace ℝ ι) => mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I φ q v) :
    ∃ r > 0, Metric.ball q r ⊆ U ∧ ∃ l L : ℝ≥0, 0 < l ∧ 0 < L ∧
      (∀ x ∈ Metric.ball q r, ∀ v : (EuclideanSpace ℝ ι),
        (l : ℝ≥0∞) * ‖v‖ₑ ≤ q1 (I := I) φ x v ∧
          q1 (I := I) φ x v ≤ (L : ℝ≥0∞) * ‖v‖ₑ) ∧
      ∀ p ∈ Metric.ball q r, ∀ z ∈ Metric.ball q r, ∀ s : ℝ≥0, s ≤ 1 → ∀ v : (EuclideanSpace ℝ ι),
        q1 (I := I) φ (p + (s : ℝ) • (z - p)) v ≤
          (q20 s : ℝ≥0∞) * q1 (I := I) φ z v := by
  obtain ⟨r, hr, hrU, l, L, hl, hL, hbound, hscale⟩ :=
    q19 φ hU hφ hq hinj
  refine ⟨r, hr, hrU, l.toNNReal, L.toNNReal, Real.toNNReal_pos.mpr hl,
    Real.toNNReal_pos.mpr hL, ?_, ?_⟩
  · intro x hx v
    have h := hbound x hx v
    constructor
    · change ENNReal.ofReal l * ‖v‖ₑ ≤ q1 (I := I) φ x v
      simpa only [q22, ENNReal.ofReal_mul hl.le, ofReal_norm] using
        ENNReal.ofReal_le_ofReal h.1
    · change q1 (I := I) φ x v ≤ ENNReal.ofReal L * ‖v‖ₑ
      simpa only [q22, ENNReal.ofReal_mul hL.le, ofReal_norm] using
        ENNReal.ofReal_le_ofReal h.2
  intro p hp z hz s hs v
  have h := hscale p hp z hz (s : ℝ) s.coe_nonneg (by exact_mod_cast hs) v
  rw [← q21 hs] at h
  simpa only [q22, ENNReal.ofReal_mul,
    NNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h

end ControlledExhaustion

end

section

open Set Metric
open scoped NNReal

namespace ControlledExhaustion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev q24 (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

noncomputable def q25 (x : E) (hx : x ≠ 0) : q24 E :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

omit [NormedSpace ℝ E] in
private theorem q26 (v : q24 E) : ‖(v : E)‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using v.property

theorem q27 (x : E) (hx : x ≠ 0) :
    ‖x‖ • (q25 x hx : E) = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem q28 (x : E) (hx : x ≠ 0) (c : ℝ) (hc : 0 < c) :
    q25 (c • x) (smul_ne_zero hc.ne' hx) = q25 x hx := by
  apply Subtype.ext
  change ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp [hc.ne', norm_ne_zero_iff.mpr hx]

theorem q29 (x y : E) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ‖x‖ ≤ ‖y‖) :
    ‖x‖ * dist (q25 x hx) (q25 y hy) ≤ 2 * dist x y := by
  let u : E := q25 x hx
  let v : E := q25 y hy
  have hv : ‖v‖ = 1 := q26 _
  have hrepr₁ : ‖x‖ • u = x := q27 x hx
  have hrepr₂ : ‖y‖ • v = y := q27 y hy
  change ‖x‖ * dist u v ≤ 2 * dist x y
  rw [dist_eq_norm u v, ← abs_of_nonneg (norm_nonneg x), ← Real.norm_eq_abs,
    ← norm_smul, dist_eq_norm x y]
  have heq : ‖x‖ • (u - v) = (x - y) + (‖y‖ - ‖x‖) • v := by
    rw [smul_sub, sub_smul, hrepr₁, hrepr₂]
    abel
  rw [heq]
  calc
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • v‖ := norm_add_le _ _
    _ = ‖x - y‖ + (‖y‖ - ‖x‖) := by
      rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy), mul_one]
    _ ≤ _ := by
      have hh := norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      linarith

noncomputable def q30 (q : q24 E → ℝ) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0 else q (q25 x hx) • x

@[simp] theorem dilate_zero (q : q24 E → ℝ) : q30 q 0 = 0 := by
  simp [q30]

theorem q31 (q : q24 E → ℝ) {x : E} (hx : x ≠ 0) :
    q30 q x = q (q25 x hx) • x := by
  simp [q30, hx]

/-- The radial extension of a bounded Lipschitz multiplier on the unit sphere
is globally Lipschitz. -/
theorem q32 (q : q24 E → ℝ) {K B : ℝ≥0}
    (hK : LipschitzWith K q) (hB : ∀ v, ‖q v‖ ≤ B) :
    LipschitzWith (2 * K + B) (q30 q) := by
  apply LipschitzWith.of_dist_le_mul
  have hsorted (x y : E) (hxy : ‖x‖ ≤ ‖y‖) :
      dist (q30 q x) (q30 q y) ≤ (↑(2 * K + B) : ℝ) * dist x y := by
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · subst y
        simp
      · rw [dilate_zero, q31 q hy, dist_zero_left, dist_zero_left, norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg y)
        push_cast
        linarith [hB (q25 y hy), K.coe_nonneg]
    · have hy : y ≠ 0 := by
        intro ht
        rw [ht, norm_zero] at hxy
        exact hx (norm_eq_zero.mp (le_antisymm hxy (norm_nonneg _)))
      let u := q25 x hx
      let v := q25 y hy
      rw [q31 q hx, q31 q hy]
      change dist (q u • x) (q v • y) ≤ _
      have h₁ : dist (q u • x) (q v • x) = dist (q u) (q v) * ‖x‖ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
      have h₂ : dist (q v • x) (q v • y) = ‖q v‖ * dist x y := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
      calc
        _ ≤ dist (q u • x) (q v • x) + dist (q v • x) (q v • y) := dist_triangle _ _ _
        _ = dist (q u) (q v) * ‖x‖ + ‖q v‖ * dist x y := by rw [h₁, h₂]
        _ ≤ (K : ℝ) * (2 * dist x y) + B * dist x y := by
          apply add_le_add
          · calc
              _ ≤ (K : ℝ) * dist u v * ‖x‖ :=
                mul_le_mul_of_nonneg_right (hK.dist_le_mul u v) (norm_nonneg x)
              _ = (K : ℝ) * (‖x‖ * dist u v) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (q29 x y hx hy hxy)
                K.coe_nonneg
          · exact mul_le_mul_of_nonneg_right (hB v) dist_nonneg
        _ = _ := by push_cast; ring
  intro x y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact hsorted x y h
  · simpa only [dist_comm] using hsorted y x h

theorem q33 (q : q24 E → ℝ) (hq : ∀ v, 0 < q v) (x : E) :
    q30 (fun v => (q v)⁻¹) (q30 q x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · let u := q25 x hx
    have hpos := hq u
    rw [q31 q hx]
    change q30 (fun v => (q v)⁻¹) (q u • x) = x
    rw [q31 _ (smul_ne_zero hpos.ne' hx), q28 x hx _ hpos]
    change (q u)⁻¹ • (q u • x) = x
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

noncomputable def q34 (q : q24 E → ℝ) (hq : ∀ v, 0 < q v) : E ≃ E where
  toFun := q30 q
  invFun := q30 fun v => (q v)⁻¹
  left_inv := q33 q hq
  right_inv x := by
    simpa only [inv_inv] using q33 (fun v => (q v)⁻¹)
      (fun v => inv_pos.mpr (hq v)) x

theorem q35 (q : q24 E → ℝ) (hq : ∀ v, 0 < q v)
    (S : Submodule ℝ E) (x : E) : q30 q x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    rw [← q33 q hq x]
    by_cases h : q30 q x = 0
    · rw [h, dilate_zero]
      exact S.zero_mem
    · rw [q31 _ h]
      exact S.smul_mem _ hx
  · intro hx
    by_cases h : x = 0
    · rw [h, dilate_zero]
      exact S.zero_mem
    · rw [q31 _ h]
      exact S.smul_mem _ hx

omit [NormedSpace ℝ E] in
theorem q36 (q : q24 E → ℝ) {a K : ℝ≥0}
    (ha : 0 < a) (hLower : ∀ v, (a : ℝ) ≤ q v) (hK : LipschitzWith K q) :
    LipschitzWith (K / a ^ 2) (fun v => (q v)⁻¹) := by
  have hap : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  have hp (v : q24 E) : 0 < q v := hap.trans_le (hLower v)
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_inv_inv₀ (hp u).ne' (hp v).ne', NNReal.coe_div, NNReal.coe_pow,
    div_mul_eq_mul_div]
  have hdenom : (a : ℝ) ^ 2 ≤ ‖q u‖ * ‖q v‖ := by
    rw [pow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp u), abs_of_pos (hp v)]
    exact mul_le_mul (hLower u) (hLower v) hap.le (hp u).le
  calc
    _ ≤ dist (q u) (q v) / (a : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left dist_nonneg (sq_pos_of_pos hap) hdenom
    _ ≤ (K : ℝ) * dist u v / (a : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (hK.dist_le_mul u v) (sq_nonneg _)

/-- Rescaling a star-shaped ball with a positive, Lipschitz radial boundary
gives a bi-Lipschitz chart that preserves any submodule through the center. -/
theorem q37 (q : q24 E → ℝ) {a B K : ℝ≥0}
    (ha : 0 < a) (hLower : ∀ v, (a : ℝ) ≤ q v) (hUpper : ∀ v, q v ≤ B)
    (hK : LipschitzWith K q) :
    ∃ e : (q30 q '' ball (0 : E) 1) ≃ ball (0 : E) 1,
      LipschitzWith (2 * (K / a ^ 2) + a⁻¹) e ∧
      LipschitzWith (2 * K + B) e.symm ∧
      ∀ (S : Submodule ℝ E) (x : q30 q '' ball (0 : E) 1),
        (e x : E) ∈ S ↔ (x : E) ∈ S := by
  have hp (v : q24 E) : 0 < q v := (NNReal.coe_pos.mpr ha).trans_le (hLower v)
  let e := ((q34 q hp).image (ball (0 : E) 1)).symm
  have hqInv (v : q24 E) : ‖(q v)⁻¹‖ ≤ (↑(a⁻¹) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp v)), NNReal.coe_inv]
    exact inv_anti₀ (NNReal.coe_pos.mpr ha) (hLower v)
  have hq (v : q24 E) : ‖q v‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (hp v)]
    exact hUpper v
  refine ⟨e, LipschitzWith.of_dist_le_mul fun x y => ?_,
    LipschitzWith.of_dist_le_mul fun x y => ?_, fun S x => ?_⟩
  · exact (q32 _ (q36 q ha hLower hK) hqInv).dist_le_mul x.1 y.1
  · exact (q32 q hK hq).dist_le_mul x.1 y.1
  · exact q35 (fun v => (q v)⁻¹) (fun v => inv_pos.mpr (hp v)) S x.1

private theorem q38 (s : ℝ) (hs : 0 ≤ s) (v : q24 E) :
    ‖s • (v : E)‖ = s := by
  rw [norm_smul, q26 v, Real.norm_eq_abs, abs_of_nonneg hs, mul_one]

/-- A distance function that strictly increases at a uniform rate along rays
has a Lipschitz radial boundary for each sufficiently small ball. -/
theorem q39 (D : E → ℝ) {ρ m K r : ℝ≥0}
    (hD : LipschitzOnWith K D (closedBall (0 : E) ρ)) (hzero : D 0 = 0)
    (hm : 0 < m) (hK : 0 < K) (hr : 0 < r) (hrρ : (r : ℝ) < (m : ℝ) * ρ)
    (hmono : ∀ (v : q24 E) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ ρ →
      (m : ℝ) * (t - s) ≤ D (t • (v : E)) - D (s • (v : E))) :
    ∃ R : q24 E → ℝ, (∀ v, (↑(r / K) : ℝ) ≤ R v) ∧ (∀ v, R v ≤ ρ) ∧
      LipschitzWith (K * ρ / m) R ∧
      q30 R '' ball (0 : E) 1 = {x ∈ closedBall (0 : E) ρ | D x < r} := by
  have hρ : 0 ≤ (ρ : ℝ) := ρ.coe_nonneg
  have hmp : 0 < (m : ℝ) := NNReal.coe_pos.mpr hm
  have hrp : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hmem (s : ℝ) (hs : 0 ≤ s) (hsρ : s ≤ ρ) (v : q24 E) :
      s • (v : E) ∈ closedBall (0 : E) ρ := by
    simpa [mem_closedBall, dist_zero_right, q38 s hs v] using hsρ
  have hR (v : q24 E) : ∃ s ∈ Icc 0 (ρ : ℝ), D (s • (v : E)) = r := by
    have hc : ContinuousOn (fun s : ℝ => D (s • (v : E))) (Icc 0 (ρ : ℝ)) :=
      hD.continuousOn.comp (by fun_prop) (fun s hs => hmem s hs.1 hs.2 v)
    apply intermediate_value_Icc hρ hc
    refine ⟨?_, ?_⟩
    · simpa only [zero_smul, hzero] using hrp.le
    · have h := hmono v 0 ρ le_rfl hρ le_rfl
      simp only [zero_smul, hzero, sub_zero] at h
      exact hrρ.le.trans h
  choose R hRI hRD using hR
  have hLower (v : q24 E) : (↑(r / K) : ℝ) ≤ R v := by
    have h := hD.dist_le_mul (R v • (v : E)) (hmem (R v) (hRI v).1 (hRI v).2 v)
      0 (mem_closedBall_self hρ)
    rw [Real.dist_eq, hRD, hzero, sub_zero, abs_of_pos hrp, dist_zero_right,
      q38 (R v) (hRI v).1 v] at h
    rw [NNReal.coe_div, div_le_iff₀ (NNReal.coe_pos.mpr hK), mul_comm]
    exact h
  have hpos (v : q24 E) : 0 < R v :=
    (NNReal.coe_pos.mpr (div_pos hr hK)).trans_le (hLower v)
  have hLip : LipschitzWith (K * ρ / m) R := by
    apply LipschitzWith.of_dist_le_mul
    have hordered (u v : q24 E) (hle : R v ≤ R u) :
        dist (R u) (R v) ≤ (↑(K * ρ / m) : ℝ) * dist u v := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle),
        NNReal.coe_div, NNReal.coe_mul, div_mul_eq_mul_div, le_div_iff₀ hmp]
      have hl := hmono u (R v) (R u) (hRI v).1 hle (hRI u).2
      rw [hRD u, ← hRD v] at hl
      have hlip := hD.dist_le_mul (R v • (v : E)) (hmem _ (hRI v).1 (hRI v).2 v)
        (R v • (u : E)) (hmem _ (hRI v).1 (hRI v).2 u)
      rw [Real.dist_eq, dist_eq_norm (R v • (v : E)) (R v • (u : E)), ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hRI v).1, ← dist_eq_norm] at hlip
      have hb : (m : ℝ) * (R u - R v) ≤ K * (ρ * dist u v) := by
        refine hl.trans ((le_abs_self _).trans (hlip.trans ?_))
        rw [dist_comm (v : E) (u : E)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hRI v).2 dist_nonneg) K.coe_nonneg
      simpa only [mul_comm (R u - R v) (m : ℝ), mul_assoc] using hb
    intro u v
    rcases le_total (R u) (R v) with h | h
    · simpa only [dist_comm] using hordered v u h
    · exact hordered u v h
  refine ⟨R, hLower, fun v => (hRI v).2, hLip, ?_⟩
  have hzero₁ : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hzero₂ : (0 : E) ∈ closedBall 0 ρ := mem_closedBall_self hρ
  ext x
  by_cases hx : x = 0
  · subst x
    simp only [mem_ofPred_eq, hzero₂, hzero, hrp, and_self, iff_true]
    exact ⟨0, hzero₁, dilate_zero R⟩
  · let v := q25 x hx
    have hre : ‖x‖ • (v : E) = x := q27 x hx
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hynz : y ≠ 0 := by
        intro hz
        exact hx (by simp [hz])
      let w := q25 y hynz
      have hyrepr : ‖y‖ • (w : E) = y := q27 y hynz
      have hy1 : ‖y‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hy
      have hρ' : R w * ‖y‖ ≤ ρ := (mul_lt_of_lt_one_right (hpos w) hy1).le.trans (hRI w).2
      have hlt : R w * ‖y‖ < R w := mul_lt_of_lt_one_right (hpos w) hy1
      have h0 : 0 ≤ R w * ‖y‖ := mul_nonneg (hpos w).le (norm_nonneg y)
      rw [q31 R hynz]
      change R w • y ∈ _
      rw [← hyrepr, smul_smul]
      refine ⟨hmem _ h0 hρ' w, ?_⟩
      have h := hmono w _ _ h0 hlt.le (hRI w).2
      rw [hRD w] at h
      linarith [mul_pos hmp (sub_pos.mpr hlt)]
    · rintro ⟨hxρ, hxr⟩
      have hxρ' : ‖x‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hxρ
      have hxR : ‖x‖ < R v := by
        by_contra! hh
        have h := hmono v (R v) ‖x‖ (hRI v).1 hh hxρ'
        rw [hre, hRD v] at h
        linarith [mul_nonneg hmp.le (sub_nonneg.mpr hh)]
      let y := (R v)⁻¹ • x
      have hy : y ∈ ball (0 : E) 1 := by
        change dist y 0 < 1
        rw [dist_zero_right, show y = _ by rfl, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hpos v)), inv_mul_lt_iff₀ (hpos v)]
        simpa using hxR
      refine ⟨y, hy, ?_⟩
      have hyn : y ≠ 0 := smul_ne_zero (inv_ne_zero (hpos v).ne') hx
      rw [q31 R hyn]
      have heq : q25 y hyn = v := q28 _ hx _ (inv_pos.mpr (hpos v))
      rw [heq]
      change R v • ((R v)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (hpos v).ne', one_smul]

end ControlledExhaustion

end

section

open Set Metric
open scoped NNReal

namespace ControlledExhaustion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A distance lower bound and the radial contraction estimate imply a
uniform positive rate of increase on rays. -/
theorem q40 (D : E → ℝ) {ρ l : ℝ≥0}
    (hzero : D 0 = 0)
    (hlower : ∀ x ∈ closedBall (0 : E) ρ, (l : ℝ) * ‖x‖ ≤ D x)
    (hscale : ∀ x ∈ closedBall (0 : E) ρ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      D (a • x) ≤ a * (1 + (1 - a) / 2) * D x) :
    ∀ (v : q24 E) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ ρ →
      ((l / 2 : ℝ≥0) : ℝ) * (t - s) ≤ D (t • (v : E)) - D (s • (v : E)) := by
  intro v s t hs hst htρ
  have ht₀ : 0 ≤ t := hs.trans hst
  by_cases ht : t = 0
  · have hs₀ : s = 0 := le_antisymm (ht ▸ hst) hs
    simp [ht, hs₀, hzero]
  have htpos : 0 < t := lt_of_le_of_ne ht₀ (fun h => ht h.symm)
  have hvnorm : ‖(v : E)‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using v.property
  have hnorm : ‖t • (v : E)‖ = t := by
    rw [norm_smul, hvnorm, Real.norm_of_nonneg ht₀, mul_one]
  have hmem : t • (v : E) ∈ closedBall (0 : E) ρ := by
    simpa only [mem_closedBall, dist_zero_right, hnorm] using htρ
  let a := s / t
  have ha₀ : 0 ≤ a := div_nonneg hs ht₀
  have ha₁ : a ≤ 1 := (div_le_one₀ htpos).2 hst
  have hat : a * t = s := div_mul_cancel₀ _ ht
  have h := hscale (t • (v : E)) hmem a ha₀ ha₁
  rw [smul_smul, hat] at h
  have hlow := hlower (t • (v : E)) hmem
  rw [hnorm] at hlow
  have hnonneg : 0 ≤ D (t • (v : E)) := (mul_nonneg l.coe_nonneg ht₀).trans hlow
  have hdiff : (1 - a) / 2 * D (t • (v : E)) ≤
      D (t • (v : E)) - D (s • (v : E)) := by
    have hsquare := mul_nonneg (sq_nonneg (1 - a)) hnonneg
    nlinarith only [h, hsquare]
  have hbound := mul_le_mul_of_nonneg_left hlow
    (div_nonneg (sub_nonneg.mpr ha₁) (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ = (1 - a) / 2 * ((l : ℝ) * t) := by
      push_cast
      linear_combination (l : ℝ) / 2 * hat
    _ ≤ (1 - a) / 2 * D (t • (v : E)) := hbound
    _ ≤ _ := hdiff

end ControlledExhaustion

end

section

open Set Metric
open scoped NNReal

namespace ControlledExhaustion

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]

/-- Convert centered coordinates on a small metric ball into coordinates
on the entire unit ball. The final radial change preserves every linear
subspace through the coordinate origin. -/
theorem q41
    (p : X) (φ : E → X) (ψ : X → E) {ρ l L C r : ℝ≥0}
    (hφ₀ : φ 0 = p)
    (hψmem : MapsTo ψ (ball p r) (closedBall (0 : E) ρ))
    (hφψ : ∀ y ∈ ball p r, φ (ψ y) = y)
    (hψφ : ∀ z ∈ closedBall (0 : E) ρ, ψ (φ z) = z)
    (hφ : LipschitzOnWith L φ (closedBall (0 : E) ρ))
    (hψ : LipschitzOnWith C ψ (ball p r))
    (hl : 0 < l) (hL : 0 < L) (hr : 0 < r)
    (hrρ : (r : ℝ) < (↑(l / 2) : ℝ) * ρ)
    (hlower : ∀ z ∈ closedBall (0 : E) ρ, (l : ℝ) * ‖z‖ ≤ dist (φ z) p)
    (hscale : ∀ z ∈ closedBall (0 : E) ρ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      dist (φ (a • z)) p ≤ a * (1 + (1 - a) / 2) * dist (φ z) p) :
    let m : ℝ≥0 := l / 2
    let a : ℝ≥0 := r / L
    let K : ℝ≥0 := L * ρ / m
    ∃ e : ball p r ≃ ball (0 : E) 1,
      LipschitzWith ((2 * (K / a ^ 2) + a⁻¹) * C) e ∧
        LipschitzWith (L * (2 * K + ρ)) e.symm ∧
      ∀ (S : Submodule ℝ E) (y : ball p r), (e y : E) ∈ S ↔ ψ y ∈ S := by
  let D (z : E) := dist (φ z) p
  have hD : LipschitzOnWith L D (closedBall (0 : E) ρ) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro z hz w hw
    rw [Real.dist_eq]
    exact (abs_dist_sub_le (φ z) (φ w) p).trans (hφ.dist_le_mul z hz w hw)
  have hzero : D 0 = 0 := by simp [D, hφ₀]
  have hm : 0 < l / 2 := div_pos hl (by norm_num)
  obtain ⟨R, hRlo, hRhi, hRlip, hRset⟩ := q39 D
    hD hzero hm hL hr hrρ (q40 D hzero hlower hscale)
  obtain ⟨er, her, her', hS⟩ := q37 R (div_pos hr hL) hRlo hRhi hRlip
  let T := q30 R '' ball (0 : E) 1
  have hto (y : ball p r) : ψ y ∈ T := by
    change ψ y ∈ q30 R '' ball (0 : E) 1
    rw [hRset]
    refine ⟨hψmem y.2, ?_⟩
    change dist (φ (ψ y)) p < r
    simpa only [hφψ y y.2] using (mem_ball.mp y.2)
  have hfrom (z : T) : (z : E) ∈ closedBall (0 : E) ρ ∧ φ z ∈ ball p r := by
    have hz : (z : E) ∈ q30 R '' ball (0 : E) 1 := z.2
    rw [hRset] at hz
    exact hz
  let ec : ball p r ≃ T :=
    { toFun := fun y => ⟨ψ y, hto y⟩
      invFun := fun z => ⟨φ z, (hfrom z).2⟩
      left_inv := fun y => Subtype.ext (hφψ y y.2)
      right_inv := fun z => Subtype.ext (hψφ z (hfrom z).1) }
  have hc : LipschitzWith C ec := fun y z => hψ y.2 z.2
  have hc' : LipschitzWith L ec.symm := fun y z => hφ (hfrom y).1 (hfrom z).1
  refine ⟨ec.trans er, her.comp hc, hc'.comp her', fun S y => ?_⟩
  exact hS S (ec y)

end ControlledExhaustion

end

section

open Function Set Metric Manifold Bundle
open scoped NNReal ENNReal ContDiff Manifold Bundle

namespace ControlledExhaustion

variable {E F H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [MetricSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X => TangentSpace I x)] [IsRiemannianManifold I X]

/-- Assemble the estimates for a single coordinate neighborhood. The radius
and two Lipschitz bounds use only the inner balls and the given metric bounds. -/
theorem q42
    (e : OpenPartialHomeomorph X E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target)
    (hconv : Convex ℝ e.target) (q p : X) {R ρ l L r : ℝ≥0}
    (hR : eball q ((R : ℝ≥0∞) + R + R) ⊆ e.source)
    (hp : p ∈ eball q (R : ℝ≥0∞))
    (hb : ball p r ⊆ eball q (R : ℝ≥0∞))
    (hT : ∀ z ∈ closedBall (0 : E) ρ, e p + z ∈ e.target)
    (hB : ∀ z ∈ closedBall (0 : E) ρ, e.symm (e p + z) ∈ eball q (R : ℝ≥0∞))
    (hl : 0 < l) (hL : 0 < L) (hr : 0 < r) (hrρ : (r : ℝ) < (↑(l / 2) : ℝ) * ρ)
    (hlower : ∀ z ∈ e.target, ∀ v : E,
      (l : ℝ≥0∞) * ‖v‖ₑ ≤ q1 (I := I) e.symm z v)
    (hupper : ∀ z ∈ e.target, ∀ v : E,
      q1 (I := I) e.symm z v ≤ (L : ℝ≥0∞) * ‖v‖ₑ)
    (hscale : ∀ c ∈ e.target, ∀ z ∈ e.target, ∀ a : ℝ≥0, a ≤ 1 → ∀ v : E,
      q1 (I := I) e.symm (c + (a : ℝ) • (z - c)) v ≤
        (q20 a : ℝ≥0∞) * q1 (I := I) e.symm z v) :
    let b : ℝ≥0 := r / L
    let K : ℝ≥0 := L * ρ / (l / 2)
    ∃ chart : ball p r ≃ ball (0 : E) 1,
      LipschitzWith ((2 * (K / b ^ 2) + b⁻¹) * l⁻¹) chart ∧
        LipschitzWith (L * (2 * K + ρ)) chart.symm ∧
      ∀ (S : Submodule ℝ E) (y : ball p r), (chart y : E) ∈ S ↔ e y - e p ∈ S := by
  let φ (z : E) := e.symm (e p + z)
  let ψ (y : X) := e y - e p
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hsource {y : X} (hy : y ∈ eball q (R : ℝ≥0∞)) : y ∈ e.source := by
    apply hR
    rw [mem_eball] at hy ⊢
    exact hy.trans_le (le_self_add.trans le_self_add)
  have hlow {x y : X} (hx : x ∈ eball q (R : ℝ≥0∞)) (hy : y ∈ eball q (R : ℝ≥0∞)) :
      (l : ℝ) * dist (e x) (e y) ≤ dist x y := by
    have h := q8 e he he' q R hR hx hy l hlower
    simpa only [edist_dist, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono (by finiteness) h
  have hφ₀ : φ 0 = p := by simp [φ, e.left_inv (hsource hp)]
  have hφψ (y : X) (hy : y ∈ ball p r) : φ (ψ y) = y := by
    change e.symm (e p + (e y - e p)) = y
    rw [show e p + (e y - e p) = e y by abel]
    exact e.left_inv (hsource (hb hy))
  have hψφ (z : E) (hz : z ∈ closedBall (0 : E) ρ) : ψ (φ z) = z := by
    simp only [ψ, φ, e.right_inv (hT z hz), add_sub_cancel_left]
  have hψL : LipschitzOnWith l⁻¹ ψ (ball p r) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have h := hlow (hb hx) (hb hy)
    have hxy : dist (ψ x) (ψ y) = dist (e x) (e y) := by
      simp only [dist_eq_norm, ψ]
      congr 1
      abel
    rw [hxy, NNReal.coe_inv, ← div_eq_inv_mul]
    exact (le_div_iff₀ hl').mpr (by simpa only [mul_comm] using h)
  have hφL : LipschitzOnWith L φ (closedBall (0 : E) ρ) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have h := q6 e.open_target hconv he' (hT x hx) (hT y hy) L hupper
    have hxy : dist (e p + x) (e p + y) = dist x y := by
      simp only [dist_eq_norm]
      congr 1
      abel
    simpa only [edist_dist, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal dist_nonneg, hxy, φ] using ENNReal.toReal_mono (by finiteness) h
  have hψmem : MapsTo ψ (ball p r) (closedBall (0 : E) ρ) := by
    intro y hy
    have h := hlow (hb hy) hp
    have hy' : dist y p < r := Metric.mem_ball.mp hy
    have hrρ' : (r : ℝ) < (l : ℝ) * ρ := hrρ.trans_le
      (mul_le_mul_of_nonneg_right
        (by simp only [NNReal.coe_div, NNReal.coe_ofNat]; linarith) ρ.coe_nonneg)
    rw [dist_eq_norm] at h
    have hnorm : ‖ψ y‖ ≤ (ρ : ℝ) :=
      (le_of_mul_le_mul_left ((h.trans hy'.le).trans hrρ'.le) hl')
    simpa only [mem_closedBall, dist_zero_right] using hnorm
  have hlowφ (z : E) (hz : z ∈ closedBall (0 : E) ρ) : (l : ℝ) * ‖z‖ ≤ dist (φ z) p := by
    have h := hlow (hB z hz) hp
    change (l : ℝ) * dist (e (φ z)) (e p) ≤ dist (φ z) p at h
    rw [dist_eq_norm] at h
    change (l : ℝ) * ‖ψ (φ z)‖ ≤ dist (φ z) p at h
    simpa only [hψφ z hz] using h
  have hscaleφ (z : E) (hz : z ∈ closedBall (0 : E) ρ) (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
      dist (φ (s • z)) p ≤ s * (1 + (1 - s) / 2) * dist (φ z) p := by
    let a := s.toNNReal
    have ha : (a : ℝ) = s := Real.coe_toNNReal _ hs₀
    have ha₁ : a ≤ 1 := by exact_mod_cast (ha ▸ hs₁)
    have ha₀ : 0 < q20 a := by unfold q20; positivity
    have h := q9 e he he' hconv q R hR hp (hB z hz) a
      (q20 a) ha₁ ha₀
      (fun w hw v => hscale (e p) (e.map_source (hsource hp)) w hw a ha₁ v)
    have hφz : e (φ z) = e p + z := e.right_inv (hT z hz)
    rw [hφz] at h
    have hlin : e p + (a : ℝ) • (e p + z - e p) = e p + s • z := by
      rw [ha]
      congr 2
      abel
    rw [hlin] at h
    have h' := ENNReal.toReal_mono (by finiteness) h
    simp only [edist_dist, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal dist_nonneg, NNReal.coe_mul,
      q21 ha₁, ha] at h'
    simpa only [φ, dist_comm p] using h'
  exact q41 p φ ψ hφ₀ hψmem hφψ hψφ hφL hψL hl hL hr hrρ hlowφ hscaleφ

end ControlledExhaustion

end

section

open Function Filter Set Metric Manifold Bundle
open scoped NNReal ENNReal ContDiff Manifold Bundle Topology

namespace ControlledExhaustion

variable {ι F H X : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [MetricSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] [RiemannianBundle (fun x : X => TangentSpace I x)]


omit [Nonempty ι] [IsManifold I 1 X] [RiemannianBundle (fun x : X => TangentSpace I x)] in
/-- The smooth inverse of a coordinate map has injective derivative on
the coordinate target, by differentiating the right inverse identity. -/
theorem q43 (e : OpenPartialHomeomorph X (EuclideanSpace ℝ ι))
    (he : ContMDiffOn I 𝓘(ℝ, (EuclideanSpace ℝ ι)) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ ι)) I 1 e.symm e.target)
    {x : (EuclideanSpace ℝ ι)} (hx : x ∈ e.target) : Injective (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I e.symm x) := by
  have h₁ : MDifferentiableAt I 𝓘(ℝ, (EuclideanSpace ℝ ι)) e (e.symm x) :=
    ContMDiffAt.mdifferentiableAt
      ((he _ (e.map_target hx)).contMDiffAt (e.open_source.mem_nhds (e.map_target hx)))
      one_ne_zero
  have h₂ : MDifferentiableAt 𝓘(ℝ, (EuclideanSpace ℝ ι)) I e.symm x :=
    ((he' x hx).contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hfun : (e ∘ e.symm : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hid : (mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ ι)) e (e.symm x)).comp (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ ι)) I e.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ ι)) x) := by
    rw [← mfderiv_comp x h₁ h₂]
    exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, (EuclideanSpace ℝ ι))) (I' := 𝓘(ℝ, (EuclideanSpace ℝ ι))) hfun).trans mfderiv_id
  intro u v huv
  have hout := congrArg (fun z => (mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ ι)) e (e.symm x)) z) huv
  change ((mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ ι)) e (e.symm x)).comp _ ) u =
    ((mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ ι)) e (e.symm x)).comp _ ) v at hout
  exact (DFunLike.congr_fun hid u).symm.trans (hout.trans (DFunLike.congr_fun hid v))

/-- Restrict a smooth chart to a convex ball in its target on which the
coordinate norm has uniform bounds. -/
theorem q44
    [IsContMDiffRiemannianBundle I 1 F (fun x : X => TangentSpace I x)]
    (e₀ : OpenPartialHomeomorph X (EuclideanSpace ℝ ι))
    (he₀ : ContMDiffOn I 𝓘(ℝ, (EuclideanSpace ℝ ι)) 1 e₀ e₀.source)
    (he₀' : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ ι)) I 2 e₀.symm e₀.target)
    {p₀ : X} (hp₀ : p₀ ∈ e₀.source) :
    ∃ (e : OpenPartialHomeomorph X (EuclideanSpace ℝ ι)) (l L : ℝ≥0), 0 < l ∧ 0 < L ∧
      p₀ ∈ e.source ∧ e.source ⊆ e₀.source ∧ (e : X → (EuclideanSpace ℝ ι)) = e₀ ∧ Convex ℝ e.target ∧
      ContMDiffOn I 𝓘(ℝ, (EuclideanSpace ℝ ι)) 1 e e.source ∧
      ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ ι)) I 1 e.symm e.target ∧
      (∀ z ∈ e.target, ∀ v : (EuclideanSpace ℝ ι),
        (l : ℝ≥0∞) * ‖v‖ₑ ≤ q1 (I := I) e.symm z v ∧
          q1 (I := I) e.symm z v ≤ (L : ℝ≥0∞) * ‖v‖ₑ) ∧
      ∀ p ∈ e.target, ∀ z ∈ e.target, ∀ s : ℝ≥0, s ≤ 1 → ∀ v : (EuclideanSpace ℝ ι),
        q1 (I := I) e.symm (p + (s : ℝ) • (z - p)) v ≤
          (q20 s : ℝ≥0∞) * q1 (I := I) e.symm z v := by
  have he₀'₁ := he₀'.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hq := e₀.map_source hp₀
  have hinj := q43 e₀ he₀ he₀'₁ hq
  obtain ⟨δ, hδ, hδU, l, L, hl, hL, hcomp, hscale⟩ :=
    q23 e₀.symm e₀.open_target he₀' hq hinj
  let U := ball (e₀ p₀) δ
  let e := (e₀.symm.restrOpen U isOpen_ball).symm
  have heEq : (e : X → (EuclideanSpace ℝ ι)) = e₀ := rfl
  have heiEq : (e.symm : (EuclideanSpace ℝ ι) → X) = e₀.symm := rfl
  have htarget : e.target = U := by
    change (e₀.symm.restrOpen U isOpen_ball).source = U
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (show U ⊆ e₀.symm.source from hδU)
  have hsource : e.source ⊆ e₀.source := by
    intro p hp
    exact hp.1
  have hmem : p₀ ∈ e.source := by
    have hz : e₀ p₀ ∈ e.target := by rw [htarget]; exact mem_ball_self hδ
    simpa only [heiEq, e₀.left_inv hp₀] using e.map_target hz
  refine ⟨e, l, L, hl, hL, hmem, hsource, heEq, htarget ▸ convex_ball (e₀ p₀) δ,
    ?_, ?_, ?_, ?_⟩
  · rw [heEq]; exact he₀.mono hsource
  · rw [heiEq, htarget]; exact he₀'₁.mono hδU
  · rw [htarget, heiEq]; exact hcomp
  · rw [htarget, heiEq]; exact hscale

end ControlledExhaustion

end

section

open Function Set Filter
open scoped ContDiff Topology

namespace ControlledExhaustion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-- Replace a coordinate whose partial derivative is nonzero by the
defining function, and permute it to the requested position. -/
theorem q45 (j : ι) (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U)
    (g : (EuclideanSpace ℝ ι) → ℝ) (hg : ContDiffOn ℝ 2 g U) {q : (EuclideanSpace ℝ ι)} (hq : q ∈ U)
    (hreg : fderiv ℝ g q ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι), q ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ∀ x ∈ e.source, e x j = g x := by
  let d := fderiv ℝ g q
  have hi : ∃ i : ι, d (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra! hz
    apply hreg
    change d = 0
    have hlin : d.toLinearMap = 0 := by
      apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
      intro i
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, LinearMap.zero_apply] using hz i
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun hlin x)
  obtain ⟨i, hi⟩ := hi
  let u : (EuclideanSpace ℝ ι) := EuclideanSpace.single i 1
  let l : (EuclideanSpace ℝ ι) →L[ℝ] ℝ := EuclideanSpace.proj i
  let D : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) + (d - l).smulRight u
  have hDi (x : (EuclideanSpace ℝ ι)) : (D x) i = d x := by
    change (x i + (d x - x i) * u i) = d x
    simp [u]
  have hDk (x : (EuclideanSpace ℝ ι)) (k : ι) (hk : k ≠ i) : (D x) k = x k := by
    change x k + (d x - x i) * u k = x k
    simp [u, hk]
  have hinj : Injective D := by
    change Injective D.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hz : D x = 0 := hx
    have hdi : d x = 0 := by rw [← hDi, hz]; rfl
    have hx' : x = x i • u := by
      ext k
      by_cases hk : k = i
      · subst k
        change x i = x i * u i
        simp [u]
      · have h := congrArg (fun z : (EuclideanSpace ℝ ι) => z k) hz
        rw [hDk _ _ hk] at h
        change x k = x i * u k
        simpa [u, hk] using h
    rw [hx', map_smul, smul_eq_mul] at hdi
    rw [hx', (mul_eq_zero.mp hdi).resolve_right hi, zero_smul]
  let D₀ := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  let P : (EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ ι) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let F₀ (x : (EuclideanSpace ℝ ι)) := x + (g x - x i) • u
  let F (x : (EuclideanSpace ℝ ι)) := P (F₀ x)
  have hF₀ : ContDiffOn ℝ 2 F₀ U :=
    contDiffOn_id.add ((hg.sub l.contDiff.contDiffOn).smul contDiffOn_const)
  have hF : ContDiffOn ℝ 2 F U := P.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF₀
  have hgf : HasFDerivAt g d q :=
    (((hg q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
  have hF₀d : HasFDerivAt F₀ D q :=
    (hasFDerivAt_id q).add ((hgf.sub l.hasFDerivAt).smul_const u)
  have hFd : HasFDerivAt F (D₀.trans P.toContinuousLinearEquiv : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) q :=
    P.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q hF₀d
  have hFj (x : (EuclideanSpace ℝ ι)) : F x j = g x := by
    change P (F₀ x) j = g x
    have hperm : (Equiv.swap i j).symm j = i := by simp
    change F₀ x ((Equiv.swap i j).symm j) = g x
    rw [hperm]
    change x i + (g x - x i) * u i = g x
    simp [u]
  have hFq := (hF q hq).contDiffAt (hU.mem_nhds hq)
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let e₀ := hFq.toOpenPartialHomeomorph F hFd hn
  have hq₀ : q ∈ e₀.source := hFq.mem_toOpenPartialHomeomorph_source hFd hn
  have he₀q : ContDiffAt ℝ 2 e₀.symm (F q) := hFq.to_localInverse hFd hn
  obtain ⟨B, hB, hBo, hBq⟩ := mem_nhds_iff.mp (he₀q.eventually (by norm_num))
  let W := U ∩ (e₀.source ∩ e₀ ⁻¹' B)
  have hWo : IsOpen W := hU.inter (e₀.continuousOn.isOpen_inter_preimage e₀.open_source hBo)
  let e := e₀.restrOpen W hWo
  have hsource : e.source = e₀.source ∩ W := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hqₑ : q ∈ e.source := by rw [hsource]; exact ⟨hq₀, hq, hq₀, hBq⟩
  have hUₑ : e.source ⊆ U := by intro x hx; rw [hsource] at hx; exact hx.2.1
  refine ⟨e, hqₑ, hUₑ, hF.mono hUₑ, ?_, fun x _ => hFj x⟩
  intro y hy
  have hy₀ : e.symm y ∈ e.source := e.map_target hy
  rw [hsource] at hy₀
  have hyB : y ∈ B := by
    have h := hy₀.2.2.2
    change e (e.symm y) ∈ B at h
    rwa [e.right_inv hy] at h
  have hs : ContDiffAt ℝ 2 e₀.symm y := hB hyB
  exact hs.contDiffWithinAt

end ControlledExhaustion

end

section

open Function Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace ControlledExhaustion

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ ι) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) 2 X]


omit [DecidableEq ι] in
theorem q46 (a : X) : ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 (chartAt (EuclideanSpace ℝ ι) a) (chartAt (EuclideanSpace ℝ ι) a).source :=
  contMDiffOn_chart

omit [DecidableEq ι] in
theorem q47 (a : X) :
    ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 (chartAt (EuclideanSpace ℝ ι) a).symm (chartAt (EuclideanSpace ℝ ι) a).target :=
  contMDiffOn_chart_symm

/-- The coordinate whose derivative detects the level can be made a
coordinate of a chart about the original manifold point. -/
theorem q48 (j : ι) (a : X) (g : X → ℝ)
    (hg : ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) 2 g) {p : X} (hp : p ∈ (chartAt (EuclideanSpace ℝ ι) a).source)
    (hreg : fderiv ℝ (g ∘ (chartAt (EuclideanSpace ℝ ι) a).symm) (chartAt (EuclideanSpace ℝ ι) a p) ≠ 0) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ ι), p ∈ e.source ∧
      ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 e e.source ∧ ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 e.symm e.target ∧
      ∀ x ∈ e.source, e x j = g x := by
  let e₀ := chartAt (EuclideanSpace ℝ ι) a
  have hge : ContDiffOn ℝ 2 (g ∘ e₀.symm) e₀.target :=
    (hg.comp_contMDiffOn (q47 a)).contDiffOn
  obtain ⟨b, hpb, hbsub, hb, hb', hbj⟩ := q45 j e₀.target
    e₀.open_target (g ∘ e₀.symm) hge (e₀.map_source hp) hreg
  let e := e₀.trans b
  have hsrc : e.source ⊆ e₀.source := fun x hx => hx.1
  have hmap : MapsTo e₀ e.source b.source := fun x hx => hx.2
  have htgt : e.target ⊆ b.target := fun x hx => hx.1
  have himap : MapsTo b.symm e.target e₀.target := fun x hx => hx.2
  refine ⟨e, ⟨hp, hpb⟩, hb.contMDiffOn.comp ((q46 a).mono hsrc) hmap,
    (q47 a).comp (hb'.contMDiffOn.mono htgt) himap, ?_⟩
  intro x hx
  change b (e₀ x) j = g x
  rw [hbj _ (hmap hx), Function.comp_apply, e₀.left_inv (hsrc hx)]

end ControlledExhaustion

end

section

open Function Set
open scoped ContDiff Topology

namespace ControlledExhaustion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private noncomputable def q49 (v : F) (A : E →L[ℝ] F) : ℝ × E →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight v + A.comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- Evaluation on the value and derivative of an immersed vector-valued
function can realize every scalar value and derivative. -/
theorem q50 (v : F) (A : E →L[ℝ] F)
    (hinj : Injective (fun z : ℝ × E => z.1 • v + A z.2)) :
    Surjective (fun b : F →L[ℝ] ℝ => (b v, b.comp A)) := by
  have hj : Injective (q49 v A) := hinj
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hj
  rintro ⟨c, C⟩
  let b₀ : ℝ × E →L[ℝ] ℝ :=
    c • ContinuousLinearMap.fst ℝ ℝ E + C.comp (ContinuousLinearMap.snd ℝ ℝ E)
  let b := b₀.comp L
  have h₁ : q49 v A (1, 0) = v := by simp [q49]
  have h₂ (x : E) : q49 v A (0, x) = A x := by simp [q49]
  have h (z : ℝ × E) : b (q49 v A z) = b₀ z := congrArg b₀ (hL z)
  refine ⟨b, Prod.ext ?_ ?_⟩
  · simpa [h₁, b₀] using h (1, 0)
  · ext x
    simpa [h₂, b₀] using h (0, x)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Multiplying `(1, embedding)` by a nonzero scalar function preserves
injectivity of the combined value and derivative at that point. -/
theorem q51 {a : E → ℝ} {e : E → G} {x : E}
    (ha : DifferentiableAt ℝ a x) (he : DifferentiableAt ℝ e x)
    (ha₀ : a x ≠ 0) (he₀ : Injective (fderiv ℝ e x)) :
    let ψ (y : E) : ℝ × G := a y • (1, e y)
    Injective (fun z : ℝ × E => z.1 • ψ x + fderiv ℝ ψ x z.2) := by
  let ψ (y : E) : ℝ × G := a y • (1, e y)
  change Injective (q49 (ψ x) (fderiv ℝ ψ x))
  let b (y : E) : ℝ × G := (1, e y)
  have hDb : HasFDerivAt b
      ((0 : E →L[ℝ] ℝ).prod (fderiv ℝ e x)) x := by
    simpa only using (hasFDerivAt_const x (c := (1 : ℝ))).prodMk he.hasFDerivAt
  have hD (u : E) : fderiv ℝ ψ x u =
      (fderiv ℝ a x u, fderiv ℝ a x u • e x + a x • fderiv ℝ e x u) := by
    have hψ : HasFDerivAt ψ
        (a x • (0 : E →L[ℝ] ℝ).prod (fderiv ℝ e x) + (fderiv ℝ a x).smulRight (b x)) x :=
      ha.hasFDerivAt.smul hDb
    rw [hψ.fderiv]
    simp [b, add_comm]
  change Injective (q49 (ψ x) (fderiv ℝ ψ x)).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro z hz
  have hz' : z.1 • ψ x + fderiv ℝ ψ x z.2 = 0 := hz
  rw [hD] at hz'
  have h₁ : z.1 * a x + fderiv ℝ a x z.2 = 0 := by
    have h := congrArg Prod.fst hz'
    change z.1 * (a x * 1) + fderiv ℝ a x z.2 = 0 at h
    simpa only [mul_one] using h
  have h₂ : a x • fderiv ℝ e x z.2 = 0 := by
    have h := congrArg Prod.snd hz'
    change z.1 • (a x • e x) + (fderiv ℝ a x z.2 • e x + a x • fderiv ℝ e x z.2) = 0 at h
    rwa [smul_smul, ← add_assoc, ← add_smul, h₁, zero_smul, zero_add] at h
  have hz₂ : z.2 = 0 := he₀ (by simpa [ha₀, smul_eq_zero] using h₂)
  have hz₁ : z.1 = 0 := by
    simpa [hz₂, ha₀, mul_eq_zero] using h₁
  exact Prod.ext hz₁ hz₂

end ControlledExhaustion

end

section

open Set Function Filter Module
open scoped Topology ContDiff Manifold ENNReal

namespace ControlledExhaustion

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A Lipschitz projection of a regular fiber has Hausdorff dimension at
most the dimension of the kernel of the derivative. -/
theorem q52 {U : Set E} (hU : IsOpen U) {f : E → F} {c : F}
    (hf : ContDiffOn ℝ 1 f U)
    (hreg : ∀ x ∈ U, f x = c → Surjective (fderiv ℝ f x))
    (L : E →L[ℝ] W) :
    dimH (L '' (U ∩ f ⁻¹' {c})) ≤ ((finrank ℝ E - finrank ℝ F : ℕ) : ℝ≥0∞) := by
  let S := U ∩ f ⁻¹' {c}
  let d := finrank ℝ E - finrank ℝ F
  have hloc (a : S) : ∃ V : Set E, IsOpen V ∧ a.1 ∈ V ∧
      dimH (L '' (V ∩ S)) ≤ (d : ℝ≥0∞) := by
    let A := fderiv ℝ f a.1
    have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr (hreg a.1 a.2.1 a.2.2)
    have hderiv : HasStrictFDerivAt f A a.1 :=
      (hf.contDiffAt (hU.mem_nhds a.2.1)).hasStrictFDerivAt (by norm_num)
    let e := hderiv.implicitToOpenPartialHomeomorph f A hA
    let φ := hderiv.implicitFunction f A hA (f a.1)
    obtain ⟨K, D, hD, hLip⟩ := (hderiv.to_implicitFunction hA).exists_lipschitzOnWith
    have he : Tendsto (fun x => (e x).2) (𝓝 a.1) (𝓝 (0 : A.ker)) := by
      have h := (continuous_snd.continuousAt.comp
        (e.continuousAt (hderiv.mem_implicitToOpenPartialHomeomorph_source hA))).tendsto
      change Tendsto (fun x => (e x).2) (𝓝 a.1) (𝓝 ((e a.1).2)) at h
      have he₀ : (e a.1).2 = (0 : A.ker) :=
        congrArg Prod.snd (hderiv.implicitToOpenPartialHomeomorph_self hA)
      rwa [he₀] at h
    have hne : ∀ᶠ x in 𝓝 a.1, (e x).2 ∈ D ∧
        hderiv.implicitFunction f A hA (f x) (e x).2 = x :=
      (he.eventually hD).and (hderiv.eq_implicitFunction hA)
    obtain ⟨V, hV, hVopen, haV⟩ := mem_nhds_iff.mp hne
    refine ⟨V, hVopen, haV, ?_⟩
    have hlocal : V ∩ S ⊆ φ '' D := by
      rintro x ⟨hxV, -, hfx⟩
      obtain ⟨hxd, hxe⟩ := hV hxV
      have hfa : f a.1 = c := a.2.2
      refine ⟨(e x).2, hxd, ?_⟩
      change hderiv.implicitFunction f A hA (f a.1) (e x).2 = x
      rw [hfa, ← show f x = c from hfx]
      exact hxe
    have hdim : finrank ℝ A.ker = d := by
      have h := A.toLinearMap.finrank_range_add_finrank_ker
      change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ E at h
      rw [hA, finrank_top] at h
      exact Nat.eq_sub_of_add_eq (add_comm (finrank ℝ F) (finrank ℝ A.ker) ▸ h)
    calc
      _ ≤ dimH (L '' (φ '' D)) := dimH_mono (image_mono hlocal)
      _ ≤ dimH (φ '' D) := L.lipschitz.dimH_image_le _
      _ ≤ dimH D := hLip.dimH_image_le
      _ ≤ (d : ℝ≥0∞) := by
        rw [← hdim, ← Real.dimH_univ_eq_finrank]
        exact dimH_mono (subset_univ _)
  choose V hopen hmem hbound using hloc
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hopen
  have hsubset : L '' S ⊆ ⋃ a ∈ s, L '' (V a ∩ S) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxV : x ∈ ⋃ a, V a := mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
    rw [← hcover] at hxV
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxV
    exact mem_iUnion₂.mpr ⟨a, ha, mem_image_of_mem _ ⟨hxa, hx⟩⟩
  refine (dimH_mono hsubset).trans ?_
  rw [dimH_bUnion hs]
  exact iSup_le fun a => iSup_le fun _ => hbound a

/-- If a system of equations has more scalar equations than auxiliary
variables and is regular on its zero set, its bad parameters have empty
interior. Countably many systems can be avoided simultaneously. -/
theorem q53
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P]
    {ι : Type*} [Countable ι] (U : ι → Set (P × E)) (hU : ∀ i, IsOpen (U i))
    (f : ι → P × E → F) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i))
    (hreg : ∀ i x, x ∈ U i → f i x = 0 → Surjective (fderiv ℝ (f i) x))
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    Dense {p : P | ∀ i y, (p, y) ∈ U i → f i (p, y) ≠ 0} := by
  let B := ⋃ i, Prod.fst '' (U i ∩ f i ⁻¹' {0})
  have hbound : dimH B ≤ ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) := by
    rw [show B = _ by rfl, dimH_iUnion]
    refine iSup_le fun i => ?_
    have h := q52 (hU i) (hf i) (hreg i)
      (ContinuousLinearMap.fst ℝ P E)
    have hrank : finrank ℝ (P × E) - finrank ℝ F = finrank ℝ P - 1 := by
      rw [Module.finrank_prod, hdim]
      omega
    change dimH ((ContinuousLinearMap.fst ℝ P E) '' (U i ∩ f i ⁻¹' {0})) ≤ _
    rwa [hrank] at h
  have hlt : dimH B < finrank ℝ P := hbound.trans_lt (by exact_mod_cast
    (show finrank ℝ P - 1 < finrank ℝ P from Nat.sub_lt Module.finrank_pos zero_lt_one))
  have heq : {p : P | ∀ i y, (p, y) ∈ U i → f i (p, y) ≠ 0} = Bᶜ := by
    ext p
    constructor
    · rintro h₁ h₂
      obtain ⟨i, ⟨⟨p', x⟩, hx, rfl⟩⟩ := mem_iUnion.mp h₂
      exact h₁ i x hx.1 hx.2
    · intro h i x hx he
      exact h (mem_iUnion.mpr ⟨i, ⟨(p, x), ⟨hx, he⟩, rfl⟩⟩)
  rw [heq]
  exact dense_compl_of_dimH_lt_finrank hlt

end ControlledExhaustion

end

section

open Set Function MeasureTheory
open scoped ContDiff BigOperators Topology

namespace ControlledExhaustion

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

private noncomputable def q54 (v : F) (A : E →L[ℝ] F) :
    (F →L[ℝ] ℝ) →L[ℝ] (ℝ × (E →L[ℝ] ℝ)) :=
  (ContinuousLinearMap.apply ℝ ℝ v).prod ((ContinuousLinearMap.compL ℝ E F ℝ).flip A)

/-- First jet of a scalar function with a finite family of linear perturbations. -/
noncomputable def q55 (g : E → ℝ) (ψ : ι → E → F)
    (z : (ι → F →L[ℝ] ℝ) × E) : ℝ × (E →L[ℝ] ℝ) :=
  (g z.2, fderiv ℝ g z.2) +
    ∑ i, ((z.1 i) (ψ i z.2), (z.1 i).comp (fderiv ℝ (ψ i) z.2))

omit [FiniteDimensional ℝ F] in
theorem q56 {U : Set E} (hU : IsOpen U) {g : E → ℝ} {ψ : ι → E → F}
    (hg : ContDiffOn ℝ 2 g U) (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) U) :
    ContDiffOn ℝ 1 (q55 g ψ) (Prod.snd ⁻¹' U) := by
  have hc (i : ι) : ContDiffOn ℝ 1 (fun z : (ι → F →L[ℝ] ℝ) × E => z.1 i) (Prod.snd ⁻¹' U) := by
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F →L[ℝ] ℝ) i).contDiff.comp
      contDiff_fst |>.contDiffOn
  let P := ι → F →L[ℝ] ℝ
  have hsec : ContDiffOn ℝ 1 (Prod.snd : P × E → E) (Prod.snd ⁻¹' U) := contDiff_snd.contDiffOn
  have hmap : MapsTo (Prod.snd : P × E → E) (Prod.snd ⁻¹' U) U := fun _ hz => hz
  have hle : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hg' : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  have hψ' (i : ι) : ContDiffOn ℝ 1 (fderiv ℝ (ψ i)) U := (hψ i).fderiv_of_isOpen hU (by norm_num)
  exact (((hg.of_le hle).comp hsec hmap).prodMk (hg'.comp hsec hmap)).add
    (ContDiffOn.sum fun i _ => ((hc i).clm_apply (((hψ i).of_le hle).comp hsec hmap)).prodMk
      ((hc i).clm_comp ((hψ' i).comp hsec hmap)))

theorem q57 {g : E → ℝ} {ψ : ι → E → F}
    {z : (ι → F →L[ℝ] ℝ) × E}
    (hz : DifferentiableAt ℝ (q55 g ψ) z) (j : ι)
    (hj : Injective (fun v : ℝ × E => v.1 • ψ j z.2 + fderiv ℝ (ψ j) z.2 v.2)) :
    Surjective (fderiv ℝ (q55 g ψ) z) := by
  classical
  let P := ι → F →L[ℝ] ℝ
  let L : P →L[ℝ] (ℝ × (E →L[ℝ] ℝ)) := ∑ i,
    (q54 (ψ i z.2) (fderiv ℝ (ψ i) z.2)).comp (ContinuousLinearMap.proj i)
  have hL : Surjective L := by
    intro y
    obtain ⟨b, hb⟩ := q50 (ψ j z.2) (fderiv ℝ (ψ j) z.2) hj y
    refine ⟨Pi.single j b, ?_⟩
    change (∑ i, (q54 (ψ i z.2) (fderiv ℝ (ψ i) z.2)).comp
      (ContinuousLinearMap.proj i)) (Pi.single j b) = y
    rw [sum_apply]
    rw [Finset.sum_eq_single j]
    · simpa [q54] using hb
    · intro i hi hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  have hsub : HasFDerivAt (fun b : P => (b, z.2)) (ContinuousLinearMap.inl ℝ P E) z.1 := by
    have hi : HasFDerivAt (id : P → P) (ContinuousLinearMap.id ℝ P) z.1 := hasFDerivAt_id z.1
    have hc : HasFDerivAt (fun _ : P => z.2) (0 : P →L[ℝ] E) z.1 := hasFDerivAt_const z.2 z.1
    have hinl : (ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] E) =
        ContinuousLinearMap.inl ℝ P E := by ext <;> rfl
    rw [← hinl]
    exact hi.prodMk hc
  have hder := hz.hasFDerivAt.comp z.1 hsub
  have hlin : HasFDerivAt (fun b : P => q55 g ψ (b, z.2)) L z.1 := by
    have hrepr (b : P) : q55 g ψ (b, z.2) = (g z.2, fderiv ℝ g z.2) + L b := by
      simp only [q55, L, sum_apply, ContinuousLinearMap.comp_apply]
      rfl
    simpa only [hrepr] using L.hasFDerivAt.const_add (g z.2, fderiv ℝ g z.2)
  have hEq := hder.unique hlin
  intro y
  obtain ⟨b, hb⟩ := hL y
  refine ⟨(b, 0), ?_⟩
  exact (congrArg (fun A : P →L[ℝ] ℝ × (E →L[ℝ] ℝ) => A b) hEq).trans hb

omit [FiniteDimensional ℝ F] in
theorem q58 {g : E → ℝ} {ψ : ι → E → F}
    (b : ι → F →L[ℝ] ℝ) {x : E} (hg : DifferentiableAt ℝ g x)
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) x) :
    let f (y : E) : ℝ := g y + ∑ i, b i (ψ i y)
    q55 g ψ (b, x) = (f x, fderiv ℝ f x) := by
  let f (y : E) : ℝ := g y + ∑ i, b i (ψ i y)
  have hd : HasFDerivAt f (fderiv ℝ g x + ∑ i, (b i).comp (fderiv ℝ (ψ i) x)) x :=
    hg.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ => (b i).hasFDerivAt.comp x (hψ i).hasFDerivAt)
  change q55 g ψ (b, x) = (f x, fderiv ℝ f x)
  rw [hd.fderiv]
  unfold q55 f
  have hsum (s : Finset ι) :
      (∑ i ∈ s, (b i (ψ i x), (b i).comp (fderiv ℝ (ψ i) x))) =
        (∑ i ∈ s, b i (ψ i x), ∑ i ∈ s, (b i).comp (fderiv ℝ (ψ i) x)) := by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert i s hi hs => simp [Finset.sum_insert hi, hs]
  change (g x, fderiv ℝ g x) +
      (∑ i, (b i (ψ i x), (b i).comp (fderiv ℝ (ψ i) x))) = _
  rw [hsum]
  rfl

/-- A single small perturbation can avoid singular zeros of countably many
linear combinations if one parameter can control the first jet at each point. -/
theorem q59 [FiniteDimensional ℝ E]
    [Nontrivial (ι → F →L[ℝ] ℝ)] {κ : Type*} [Countable κ]
    (U : κ → Set E) (hU : ∀ i, IsOpen (U i)) (g : κ → E → ℝ)
    (ψ : κ → ι → E → F) (hg : ∀ i, ContDiffOn ℝ 2 (g i) (U i))
    (hψ : ∀ i j, ContDiffOn ℝ 2 (ψ i j) (U i))
    (hjet : ∀ i x, x ∈ U i → ∃ j, Injective (fun v : ℝ × E =>
      v.1 • ψ i j x + fderiv ℝ (ψ i j) x v.2)) :
    Dense {b : ι → F →L[ℝ] ℝ | ∀ i x, x ∈ U i →
      let f (y : E) := g i y + ∑ j, b j (ψ i j y)
      f x = 0 → fderiv ℝ f x ≠ 0} := by
  let Vs (i : κ) := (Prod.snd : ((ι → F →L[ℝ] ℝ) × E) → E) ⁻¹' U i
  have hVs (i : κ) : IsOpen (Vs i) := (hU i).preimage continuous_snd
  have hdiff (i : κ) : ContDiffOn ℝ 1 (q55 (g i) (ψ i)) (Vs i) :=
    q56 (hU i) (hg i) (hψ i)
  have hD : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).symm.finrank_eq.trans
      (Module.finrank_linearMap_self ℝ ℝ E)
  have hrank : Module.finrank ℝ (ℝ × (E →L[ℝ] ℝ)) = Module.finrank ℝ E + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, hD, add_comm]
  have hdense := q53 Vs hVs
    (fun i => q55 (g i) (ψ i)) hdiff (fun i z hz _ => by
      obtain ⟨j, hj⟩ := hjet i z.2 hz
      exact q57
        (((hdiff i).contDiffAt ((hVs i).mem_nhds hz)).differentiableAt one_ne_zero) j hj) hrank
  apply hdense.mono
  intro b hb i x hx
  dsimp only
  intro hz hcrit
  have hgx : DifferentiableAt ℝ (g i) x :=
    ((hg i).contDiffAt ((hU i).mem_nhds hx)).differentiableAt (by norm_num)
  have hψx (j : ι) : DifferentiableAt ℝ (ψ i j) x :=
    ((hψ i j).contDiffAt ((hU i).mem_nhds hx)).differentiableAt (by norm_num)
  exact hb i x hx ((q58 b hgx hψx).trans (Prod.ext hz hcrit))

end ControlledExhaustion

end

section

open Function Set Filter
open scoped ContDiff Topology BigOperators

namespace ControlledExhaustion

variable {E G ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [Fintype ι] [DecidableEq ι] [Countable κ]
  [Nontrivial (ι → (ℝ × G) →L[ℝ] ℝ)]

def q60 (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 else -1

omit [Fintype ι] in
theorem q61 (A : Finset ι) (i : ι) : q60 A i ≠ 0 := by
  unfold q60
  split <;> norm_num

/-- The same linear perturbation makes the zero sets of all signed
partition sums regular, simultaneously in all coordinate neighborhoods. -/
theorem q62
    (U : κ → Set E) (hU : ∀ k, IsOpen (U k))
    (weight : κ → ι → E → ℝ) (embed : κ → E → G)
    (hw : ∀ k i, ContDiffOn ℝ 2 (weight k i) (U k))
    (he : ∀ k, ContDiffOn ℝ 2 (embed k) (U k))
    (hpos : ∀ k x, x ∈ U k → ∃ i, weight k i x ≠ 0)
    (hinj : ∀ k x, x ∈ U k → Injective (fderiv ℝ (embed k) x)) :
    Dense {b : ι → (ℝ × G) →L[ℝ] ℝ | ∀ k A x, x ∈ U k →
      let f (y : E) := ∑ i, q60 A i * weight k i y * (1 + b i (1, embed k y))
      f x = 0 → fderiv ℝ f x ≠ 0} := by
  let a (k : κ × Finset ι) (i : ι) (x : E) := q60 k.2 i * weight k.1 i x
  let g (k : κ × Finset ι) (x : E) := ∑ i, a k i x
  let ψ (k : κ × Finset ι) (i : ι) (x : E) : ℝ × G := a k i x • (1, embed k.1 x)
  have ha (k : κ × Finset ι) (i : ι) : ContDiffOn ℝ 2 (a k i) (U k.1) :=
    contDiffOn_const.mul (hw k.1 i)
  have hg (k : κ × Finset ι) : ContDiffOn ℝ 2 (g k) (U k.1) :=
    ContDiffOn.sum (fun i _ => ha k i)
  have hψ (k : κ × Finset ι) (i : ι) : ContDiffOn ℝ 2 (ψ k i) (U k.1) :=
    (ha k i).smul (contDiffOn_const.prodMk (he k.1))
  have hj (k : κ × Finset ι) (x : E) (hx : x ∈ U k.1) :
      ∃ j, Injective fun v : ℝ × E => v.1 • ψ k j x + fderiv ℝ (ψ k j) x v.2 := by
    obtain ⟨j, hj⟩ := hpos k.1 x hx
    have hA : DifferentiableAt ℝ (a k j) x :=
      ((ha k j).contDiffAt ((hU k.1).mem_nhds hx)).differentiableAt (by norm_num)
    have hE : DifferentiableAt ℝ (embed k.1) x :=
      ((he k.1).contDiffAt ((hU k.1).mem_nhds hx)).differentiableAt (by norm_num)
    exact ⟨j, q51 hA hE
      (mul_ne_zero (q61 k.2 j) hj) (hinj k.1 x hx)⟩
  have hd := q59
    (fun k : κ × Finset ι => U k.1) (fun k => hU k.1) g ψ hg hψ hj
  apply hd.mono
  intro b hb k A x hx
  have hf : (fun y => g (k, A) y + ∑ i, b i (ψ (k, A) i y)) =
      (fun y => ∑ i, q60 A i * weight k i y * (1 + b i (1, embed k y))) := by
    funext y
    dsimp [g, ψ, a]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change q60 A i * weight k i y +
      b i ((q60 A i * weight k i y) • ((1 : ℝ), embed k y)) =
        q60 A i * weight k i y * (1 + b i (1, embed k y))
    rw [map_smul, smul_eq_mul]
    ring
  have hreg : (fun y => g (k, A) y + ∑ i, b i (ψ (k, A) i y)) x = 0 →
      fderiv ℝ (fun y => g (k, A) y + ∑ i, b i (ψ (k, A) i y)) x ≠ 0 :=
    hb (k, A) x hx
  rw [hf] at hreg
  exact hreg

end ControlledExhaustion

end

section

open Function Set Metric Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators

namespace ControlledExhaustion

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
  [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ ι) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ X] [CompactSpace X]


omit [IsManifold (𝓘(ℝ, (EuclideanSpace ℝ ι))) ∞ X] [CompactSpace X] in
theorem q63 {J : Type*} (s : Finset J) (f : J → X → ℝ)
    (hf : ∀ i ∈ s, ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) ∞ (f i)) :
    ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) ∞ (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (contMDiff_const : ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) ∞ (fun _ : X => (0 : ℝ)))
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem q64 {J : Type*} [Fintype J] [DecidableEq J] (A : Finset J) (w : J → ℝ) :
    ∑ i, q60 A i * w i = 2 * (∑ i ∈ A, w i) - ∑ i, w i := by
  have h (i : J) : q60 A i * w i = (if i ∈ A then 2 * w i else 0) - w i := by
    by_cases hi : i ∈ A
    · simp [q60, hi]
      ring
    · simp [q60, hi]
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.mul_sum]

/-- A finite smooth partition on a compact manifold can be perturbed
without enlarging its supports, so all half-levels of subset sums have
smooth local coordinates. -/
theorem q65 (j : ι)
    (f : SmoothPartitionOfUnity κ (𝓘(ℝ, (EuclideanSpace ℝ ι))) X univ) :
    ∃ g : SmoothPartitionOfUnity κ (𝓘(ℝ, (EuclideanSpace ℝ ι))) X univ,
      (∀ i, tsupport (g i) ⊆ tsupport (f i)) ∧
      ∀ (A : Finset κ) (p : X), (∑ i ∈ A, g i p) = 1 / 2 →
        ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ ι), p ∈ e.source ∧ ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 e e.source ∧
          ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 e.symm e.target ∧ ∀ x ∈ e.source,
            (∑ i ∈ A, g i x) = 1 / 2 ↔ e x j = 0 := by
  classical
  obtain ⟨n, h, hh, _, hinj⟩ := exists_embedding_euclidean_of_compact (I := (𝓘(ℝ, (EuclideanSpace ℝ ι)))) (M := X)
  let G := EuclideanSpace ℝ (Fin n)
  have hf1 (x : X) : ∑ i, f i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)
  have hfpos (x : X) : ∃ i, f i x ≠ 0 := by
    by_contra! hzero
    simpa only [hzero, Finset.sum_const_zero, zero_ne_one] using hf1 x
  let T (x : X) := (chartAt (EuclideanSpace ℝ ι) x).source
  have hT : ∀ x : X, IsOpen (T x) := fun x => (chartAt (EuclideanSpace ℝ ι) x).open_source
  have hcover : (univ : Set X) ⊆ ⋃ x, T x := fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanSpace ℝ ι) x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover T hT hcover
  let e (a : s) := chartAt (EuclideanSpace ℝ ι) (a : X)
  have he (a : s) : ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 (e a) (e a).source := q46 (ι := ι) (a : X)
  have he' (a : s) : ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 (e a).symm (e a).target := q47 (ι := ι) (a : X)
  have hTwo : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hh₂ : ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, G) 2 h := hh.of_le hTwo
  have hdiffE (a : s) (z : (EuclideanSpace ℝ ι)) (hz : z ∈ (e a).target) :
      Injective (fderiv ℝ (h ∘ (e a).symm) z) := by
    have ha := ((he' a z hz).contMDiffAt ((e a).open_target.mem_nhds hz)).mdifferentiableAt
      (by norm_num)
    have hb := hh₂.mdifferentiable (by norm_num) ((e a).symm z)
    rw [← mfderiv_eq_fderiv, mfderiv_comp z hb ha]
    exact (hinj _).comp (q43 (e a)
      ((he a).of_le (by norm_num)) ((he' a).of_le (by norm_num)) hz)
  let β := κ → (ℝ × G) →L[ℝ] ℝ
  have : Nontrivial β := by
    let b : β := fun _ => ContinuousLinearMap.fst ℝ ℝ G
    refine nontrivial_of_ne b 0 (fun heq => ?_)
    have hbad := congrArg (fun a : β => a (Classical.arbitrary κ) (1, 0)) heq
    change (1 : ℝ) = 0 at hbad
    norm_num at hbad
  have hparam := q62 (fun a : s => (e a).target)
    (fun a => (e a).open_target) (fun a i => (f i : X → ℝ) ∘ (e a).symm)
    (fun a => h ∘ (e a).symm)
    (fun a i => (((f i).contMDiff.of_le hTwo).comp_contMDiffOn (he' a)).contDiffOn)
    (fun a => (hh₂.comp_contMDiffOn (he' a)).contDiffOn)
    (fun a z _ => hfpos ((e a).symm z)) hdiffE
  have hcont : Continuous (fun x : X => ((1 : ℝ), h x)) := continuous_const.prodMk hh.continuous
  obtain ⟨R, hR, hRb⟩ := (isCompact_range hcont).isBounded.exists_pos_norm_le
  let δ := (2 * R)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨b, hbball, hbreg⟩ := hparam.inter_open_nonempty _ isOpen_ball
    ⟨(0 : β), mem_ball_self hδ⟩
  have hb : ‖b‖ < δ := by simpa only [mem_ball, dist_zero_right] using hbball
  have hpositive (i : κ) (x : X) : 0 < 1 + b i (1, h x) := by
    have hv : ‖((1 : ℝ), h x)‖ ≤ R := hRb _ (mem_range_self x)
    have hbn := (norm_le_pi_norm b i).trans_lt hb
    have hlt : |b i (1, h x)| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      calc
        ‖b i (1, h x)‖ ≤ ‖b i‖ * ‖((1 : ℝ), h x)‖ := (b i).le_opNorm _
        _ ≤ ‖b i‖ * R := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ < δ * R := mul_lt_mul_of_pos_right hbn hR
        _ = 1 / 2 := by unfold δ; field_simp
    linarith only [neg_lt_of_abs_lt hlt]
  let w (i : κ) (x : X) := f i x * (1 + b i (1, h x))
  let Rsum (x : X) := ∑ i, w i x
  have hw (i : κ) : ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) ∞ (w i) :=
    (f i).contMDiff.mul (contMDiff_const.add ((b i).contDiff.contMDiff.comp
      (contMDiff_const.prodMk_space hh)))
  have hRs : ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) ∞ Rsum := q63 _ w (fun i _ => hw i)
  have hwn (i : κ) (x : X) : 0 ≤ w i x := mul_nonneg (f.nonneg i x) (hpositive i x).le
  have hRp (x : X) : 0 < Rsum x := by
    obtain ⟨i, hi⟩ := hfpos x
    exact Finset.sum_pos' (fun k _ => hwn k x) ⟨i, Finset.mem_univ i,
      mul_pos ((f.nonneg i x).lt_of_ne' hi) (hpositive i x)⟩
  let g₀ (i : κ) (x : X) := w i x / Rsum x
  have hgOne (x : X) : ∑ᶠ i, g₀ i x = 1 := by
    rw [finsum_eq_sum_of_fintype]
    change (∑ i, w i x / Rsum x) = 1
    rw [← Finset.sum_div, div_self (hRp x).ne']
  let g : SmoothPartitionOfUnity κ (𝓘(ℝ, (EuclideanSpace ℝ ι))) X univ :=
    { toFun := fun i => ⟨g₀ i, (hw i).div₀ hRs (fun x => (hRp x).ne')⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i x => div_nonneg (hwn i x) (hRp x).le
      sum_eq_one' := fun x _ => hgOne x
      sum_le_one' := fun x => (hgOne x).le }
  refine ⟨g, fun i => closure_mono ?_, ?_⟩
  · intro x hx
    change f i x ≠ 0
    contrapose! hx
    change ¬ g₀ i x ≠ 0
    simp [g₀, w, hx]
  intro A p hp
  let S (x : X) := ∑ i, q60 A i * w i x
  have hS : ContMDiff (𝓘(ℝ, (EuclideanSpace ℝ ι))) 𝓘(ℝ, ℝ) 2 S :=
    (q63 _ _ (fun i _ => contMDiff_const.mul (hw i))).of_le hTwo
  have hlevel (x : X) : (∑ i ∈ A, g i x) = 1 / 2 ↔ S x = 0 := by
    change (∑ i ∈ A, w i x / Rsum x) = 1 / 2 ↔ S x = 0
    rw [← Finset.sum_div, div_eq_iff (hRp x).ne']
    rw [show S x = 2 * (∑ i ∈ A, w i x) - Rsum x from q64 A (fun i => w i x)]
    constructor <;> intro h₀ <;> linarith only [h₀]
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hs (mem_univ p))
  obtain ⟨has, hap⟩ := mem_iUnion.mp ha
  let a' : s := ⟨a, has⟩
  have hp' : p ∈ (e a').source := hap
  have hz := (hlevel p).mp hp
  have hreg : fderiv ℝ (S ∘ (e a').symm) (e a' p) ≠ 0 := by
    let F (y : (EuclideanSpace ℝ ι)) := ∑ i, q60 A i * f i ((e a').symm y) *
      (1 + b i (1, h ((e a').symm y)))
    have hEq : F = S ∘ (e a').symm := by
      funext y
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    rw [← hEq]
    have hregF : F (e a' p) = 0 → fderiv ℝ F (e a' p) ≠ 0 :=
      hbreg a' A (e a' p) ((e a').map_source hp')
    apply hregF
    rw [hEq, Function.comp_apply, (e a').left_inv hp']
    exact hz
  obtain ⟨E, hpE, hE, hE', hEj⟩ := q48 j a S hS hp' hreg
  exact ⟨E, hpE, hE, hE', fun x hx => (hlevel x).trans (by rw [hEj x hx])⟩

end ControlledExhaustion

end

section

open Function Set Metric Manifold Bundle
open scoped NNReal ENNReal ContDiff Manifold Bundle

namespace ControlledExhaustion

variable {E F H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [MetricSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X => TangentSpace I x)] [IsRiemannianManifold I X]

/-- A neighborhood of centers shares a positive radius cap, and at any
fixed radius below it the ball charts share two Lipschitz bounds. -/
theorem q66
    (e : OpenPartialHomeomorph X E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target)
    (hconv : Convex ℝ e.target) {q : X} (hq : q ∈ e.source) {l L : ℝ≥0}
    (hl : 0 < l) (hL : 0 < L)
    (hcomp : ∀ z ∈ e.target, ∀ v : E,
      (l : ℝ≥0∞) * ‖v‖ₑ ≤ q1 (I := I) e.symm z v ∧
        q1 (I := I) e.symm z v ≤ (L : ℝ≥0∞) * ‖v‖ₑ)
    (hscale : ∀ c ∈ e.target, ∀ z ∈ e.target, ∀ a : ℝ≥0, a ≤ 1 → ∀ v : E,
      q1 (I := I) e.symm (c + (a : ℝ) • (z - c)) v ≤
        (q20 a : ℝ≥0∞) * q1 (I := I) e.symm z v) :
    ∃ (W : Set X) (s : ℝ≥0), IsOpen W ∧ q ∈ W ∧ 0 < s ∧
      ∀ r : ℝ≥0, 0 < r → r ≤ s → ∃ C D : ℝ≥0, ∀ p ∈ W,
        ball p r ⊆ e.source ∧ ∃ chart : ball p r ≃ ball (0 : E) 1,
          LipschitzWith C chart ∧ LipschitzWith D chart.symm ∧
          ∀ (S : Submodule ℝ E) (y : ball p r), (chart y : E) ∈ S ↔ e y - e p ∈ S := by
  obtain ⟨δ₀, hδ₀, hδ₀ball⟩ := Metric.isOpen_iff.mp e.open_source q hq
  let R : ℝ≥0 := ⟨δ₀ / 4, by positivity⟩
  have hRpos : (0 : ℝ) < R := by change 0 < δ₀ / 4; positivity
  have hR : eball q ((R : ℝ≥0∞) + R + R) ⊆ e.source := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, Metric.eball_coe]
    refine (ball_subset_ball ?_).trans hδ₀ball
    simp only [NNReal.coe_add]
    change δ₀ / 4 + δ₀ / 4 + δ₀ / 4 ≤ δ₀
    linarith
  let T := e.target ∩ e.symm ⁻¹' ball q (R : ℝ)
  have hTopen : IsOpen T :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_ball
  have heqT : e q ∈ T :=
    ⟨e.map_source hq, by simpa only [mem_preimage, e.left_inv hq] using mem_ball_self hRpos⟩
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hTopen (e q) heqT
  let ρ : ℝ≥0 := ⟨δ / 4, by positivity⟩
  have hρ : (0 : ℝ) < ρ := by change 0 < δ / 4; positivity
  let W := (e.source ∩ e ⁻¹' ball (e q) (ρ : ℝ)) ∩ ball q ((R : ℝ) / 2)
  let s : ℝ≥0 := min (R / 2) ((l / 2) * ρ / 2)
  refine ⟨W, s, (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).inter isOpen_ball,
    ⟨⟨hq, mem_ball_self hρ⟩, mem_ball_self (by positivity)⟩, ?_, ?_⟩
  · have hRn : 0 < R := by exact_mod_cast hRpos
    have hρn : 0 < ρ := by exact_mod_cast hρ
    exact lt_min (by positivity) (by positivity)
  intro r hr hrs
  let b := r / L
  let K := L * ρ / (l / 2)
  refine ⟨(2 * (K / b ^ 2) + b⁻¹) * l⁻¹, L * (2 * K + ρ), ?_⟩
  intro p hp
  have hpq : dist p q < (R : ℝ) / 2 := hp.2
  have hpeq : dist (e p) (e q) < (ρ : ℝ) := hp.1.2
  have hpr : p ∈ eball q (R : ℝ≥0∞) := by
    rw [Metric.eball_coe, mem_ball]
    linarith
  have hrR : (r : ℝ) ≤ (R : ℝ) / 2 := by
    exact_mod_cast (hrs.trans (min_le_left _ _))
  have hb : ball p r ⊆ eball q (R : ℝ≥0∞) := by
    rw [Metric.eball_coe]
    intro x hx
    rw [mem_ball] at hx ⊢
    linarith only [dist_triangle x p q, hx, hpq, hrR]
  have htriple : eball q (R : ℝ≥0∞) ⊆ eball q ((R : ℝ≥0∞) + R + R) := by
    intro x hx
    rw [mem_eball] at hx ⊢
    exact hx.trans_le (le_self_add.trans le_self_add)
  have hzball (z : E) (hz : z ∈ closedBall (0 : E) ρ) : e p + z ∈ T := by
    apply hδball
    have hz' : ‖z‖ ≤ (ρ : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hdist : dist (e p + z) (e p) = ‖z‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    rw [mem_ball]
    have ht := dist_triangle (e p + z) (e p) (e q)
    rw [hdist] at ht
    change ‖z‖ ≤ δ / 4 at hz'
    change dist (e p) (e q) < δ / 4 at hpeq
    linarith
  have hrρ : (r : ℝ) < (↑(l / 2) : ℝ) * ρ := by
    have hle : (r : ℝ) ≤ ((↑(l / 2) : ℝ) * ρ) / 2 := by
      exact_mod_cast (hrs.trans (min_le_right _ _))
    have hn : 0 < (↑(l / 2) : ℝ) * ρ := by
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      simp only [NNReal.coe_div, NNReal.coe_ofNat]
      positivity
    linarith
  refine ⟨hb.trans (htriple.trans hR), ?_⟩
  exact q42 e he he' hconv q p hR hpr hb
    (fun z hz => (hzball z hz).1)
    (fun z hz => by rw [Metric.eball_coe]; exact (hzball z hz).2)
    hl hL hr hrρ (fun z hz v => (hcomp z hz v).1) (fun z hz v => (hcomp z hz v).2) hscale

end ControlledExhaustion

end

section

open Set Filter Metric Manifold Bundle
open scoped NNReal ContDiff Manifold Bundle

namespace ControlledExhaustion

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ ι) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ X]


variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ι) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ ι) 1 (EuclideanSpace ℝ ι)
    (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ι) x)]
  [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ ι) X]

/-- At any fixed sufficiently small radius, a compact regular level has
uniform metric ball charts sending the level to the same equator. -/
theorem q67 (j : ι) (f : X → ℝ) (t : ℝ)
    (hK : IsCompact {x | f x = t})
    (hreg : ∀ p, f p = t → ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ ι), p ∈ e.source ∧
      ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 e e.source ∧ ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ ι))) (𝓘(ℝ, (EuclideanSpace ℝ ι))) 2 e.symm e.target ∧
      ∀ x ∈ e.source, f x = t ↔ e x j = 0) :
    ∃ s : ℝ≥0, 0 < s ∧ ∀ r : ℝ≥0, 0 < r → r ≤ s → ∃ C D : ℝ≥0,
      ∀ p : X, f p = t → ∃ e : ball p r ≃ ball (0 : (EuclideanSpace ℝ ι)) 1,
        LipschitzWith C e ∧ LipschitzWith D e.symm ∧
        ∀ x : ball p r, f x = t ↔ (e x : (EuclideanSpace ℝ ι)) j = 0 := by
  classical
  let K := {p : X | f p = t}
  let S := (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.ker
  have hloc (q : K) : ∃ (W : Set X) (s : ℝ≥0), IsOpen W ∧ q.val ∈ W ∧ 0 < s ∧
      ∀ r : ℝ≥0, 0 < r → r ≤ s → ∃ C D : ℝ≥0,
        ∀ p ∈ W, f p = t → ∃ e : ball p r ≃ ball (0 : (EuclideanSpace ℝ ι)) 1,
          LipschitzWith C e ∧ LipschitzWith D e.symm ∧
          ∀ x : ball p r, f x = t ↔ (e x : (EuclideanSpace ℝ ι)) j = 0 := by
    obtain ⟨e₀, hq, he₀, he₀', heq⟩ := hreg q q.property
    obtain ⟨e, l, L, hl, hL, hqe, hesub, hei, hconv, he, he', hcomp, hscale⟩ :=
      q44 e₀ (he₀.of_le (by norm_num)) he₀' hq
    obtain ⟨W, s, hW, hqW, hs, hw⟩ :=
      q66 e he he' hconv hqe hl hL hcomp hscale
    refine ⟨W, s, hW, hqW, hs, fun r hr hr' => ?_⟩
    obtain ⟨C, D, hCD⟩ := hw r hr hr'
    refine ⟨C, D, fun p hp hfp => ?_⟩
    obtain ⟨hpsub, e', hC, hD, hS⟩ := hCD p hp
    have hp₀ := hesub (hpsub (mem_ball_self (by exact_mod_cast hr)))
    have hzero := (heq p hp₀).mp hfp
    refine ⟨e', hC, hD, fun x => ?_⟩
    have h := hS S x
    change (e' x : (EuclideanSpace ℝ ι)) j = 0 ↔ (e x - e p) j = 0 at h
    rw [hei] at h
    change _ ↔ e₀ x j - e₀ p j = 0 at h
    rw [hzero, sub_zero] at h
    exact (heq x (hesub (hpsub x.property))).trans h.symm
  choose W s hWo hWm hsp hballs using hloc
  have hcov : K ⊆ ⋃ q : K, W q := fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hWm ⟨q, hq⟩⟩
  obtain ⟨u, hu⟩ := hK.elim_finite_subcover W hWo hcov
  obtain ⟨δ, hδ, hδu⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : u => (0 : ℝ))
    (fun i : u => show (0 : ℝ) < s i by exact_mod_cast hsp i)
  let v : ℝ≥0 := ⟨δ, hδ.le⟩
  have hv : 0 < v := by exact_mod_cast hδ
  have hvs (i : u) : v ≤ s i := by
    have h : δ < (s i : ℝ) := by simpa only [zero_add] using hδu i
    exact_mod_cast h.le
  refine ⟨v, hv, fun r hr hrs => ?_⟩
  choose C D hCD using fun i : u => hballs i r hr (hrs.trans (hvs i))
  let Cmax := Finset.univ.sup C
  let Dmax := Finset.univ.sup D
  refine ⟨Cmax, Dmax, fun p hp => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hu hp)
  obtain ⟨hqu, hpW⟩ := mem_iUnion.mp hq
  let i : u := ⟨q, hqu⟩
  obtain ⟨e, hC, hD, he⟩ := hCD i p hpW hp
  exact ⟨e, hC.weaken (Finset.le_sup (Finset.mem_univ i)),
    hD.weaken (Finset.le_sup (Finset.mem_univ i)), he⟩

end ControlledExhaustion

end

section

open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace ControlledExhaustion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

/-- Comparison along a smooth Riemannian path with a second path whose
distances are locally bounded by those of the first path. -/
theorem q68 {Y : Type*} [PseudoEMetricSpace Y]
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (η : Icc a b → Y)
    (hlocal : ∀ t : Icc a b, ∃ U : Set (Icc a b), IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, ∀ u ∈ U, edist (η s) (η u) ≤ edist (γ s) (γ u)) :
    edist (η ⟨a, le_rfl, hab⟩) (η ⟨b, hab, le_rfl⟩) ≤ pathELength I γ a b := by
  choose U hOpen hCover hDist using hlocal
  have hcover : univ ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr ⟨t, hCover t⟩
  obtain ⟨t, h₀, hmono, ⟨n, hn⟩, hnear⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hOpen hcover
  have hstep (i : ℕ) : edist (η (t i)) (η (t (i + 1))) ≤
      pathELength I γ (t i) (t (i + 1)) := by
    have hinc : t i ≤ t (i + 1) := hmono (Nat.le_succ i)
    obtain ⟨j, hj⟩ := hnear i
    refine (hDist j (t i) (hj ⟨le_rfl, hinc⟩)
      (t (i + 1)) (hj ⟨hinc, le_rfl⟩)).trans ?_
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc (t i).2.1 (t (i + 1)).2.2)) rfl rfl hinc
  have hsum (m : ℕ) :
      (∑ i ∈ Finset.range m, pathELength I γ (t i) (t (i + 1))) =
        pathELength I γ a (t m) := by
    induction m with
    | zero => simp [h₀]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pathELength_add (t m).2.1 (hmono (Nat.le_succ m))]
  have hstart : t 0 = ⟨a, le_rfl, hab⟩ := Subtype.ext h₀
  have hend : t n = ⟨b, hab, le_rfl⟩ := Subtype.ext (hn n le_rfl)
  have h := edist_le_range_sum_of_edist_le (f := η ∘ t)
    (d := fun i => pathELength I γ (t i) (t (i + 1))) n (fun {i} _ => hstep i)
  rw [hsum] at h
  simpa only [Function.comp_apply, hstart, hend] using h

include I in
/-- A map from a Riemannian manifold that is locally distance-nonincreasing
is globally distance-nonincreasing. This uses only the length definition of
the Riemannian distance. -/
theorem q69 {Y : Type*} [PseudoEMetricSpace Y] (f : M → Y)
    (hf : ∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, edist (f y) (f z) ≤ edist y z) :
    LipschitzWith 1 f := by
  intro x y
  simp only [ENNReal.coe_one, one_mul]
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hr' : riemannianEDist I x y < r := by
    rwa [← IsRiemannianManifold.out (I := I)]
  obtain ⟨γ, hx, hy, hs, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
  let η (t : Icc (0 : ℝ) 1) := f (γ t)
  have hlocal (t : Icc (0 : ℝ) 1) :
      ∃ U : Set (Icc (0 : ℝ) 1), IsOpen U ∧ t ∈ U ∧
        ∀ s ∈ U, ∀ u ∈ U, edist (η s) (η u) ≤ edist (γ s) (γ u) := by
    obtain ⟨U, hU, ht, hdist⟩ := hf (γ t)
    exact ⟨(γ ∘ Subtype.val) ⁻¹' U, hU.preimage (hs.continuous.comp continuous_subtype_val),
      ht, fun s hs u hu => hdist (γ s) hs (γ u) hu⟩
  have h := q68 (I := I) zero_le_one γ hs.contMDiffOn η hlocal
  have hh : edist (f x) (f y) ≤ pathELength I γ 0 1 := by simpa [η, hx, hy] using h
  exact hh.trans hlen.le

include I in
/-- A continuous section of a locally distance-preserving map is
distance-nonincreasing on a ball when the section is defined on the
concentric ball of triple radius. -/
theorem q70 {Y : Type*} [PseudoEMetricSpace Y]
    (p : Y → M) (hp : ∀ x, ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ z ∈ V, edist (p y) (p z) = edist y z)
    (U : Set M) (σ : U → Y) (hσ : Continuous σ) (hpσ : ∀ x : U, p (σ x) = x.1)
    (x₀ : M) (r : ℝ≥0∞) (hU : Metric.eball x₀ (r + r + r) ⊆ U)
    (x y : M) (hx : edist x x₀ < r) (hy : edist y x₀ < r) :
    edist (σ ⟨x, hU (hx.trans_le (le_self_add.trans le_self_add))⟩)
        (σ ⟨y, hU (hy.trans_le (le_self_add.trans le_self_add))⟩) ≤ edist x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have hxy : edist x y < r + r := (edist_triangle x x₀ y).trans_lt
    (ENNReal.add_lt_add hx ((edist_comm x₀ y).symm ▸ hy))
  have hr' : riemannianEDist I x y < min c (r + r) := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact lt_min hc hxy
  obtain ⟨γ, hγx, hγy, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
  have hγU (t : Icc (0 : ℝ) 1) : γ t ∈ U := by
    have h : edist (γ t) x < r + r := by
      rw [edist_comm, IsRiemannianManifold.out (I := I)]
      refine (riemannianEDist_le_pathELength
        (hγ.contMDiffOn.mono (Icc_subset_Icc le_rfl t.2.2)) hγx rfl t.2.1).trans_lt ?_
      exact (pathELength_mono le_rfl t.2.2).trans_lt (hlen.trans_le (min_le_right _ _))
    apply hU
    exact (edist_triangle _ x _).trans_lt (ENNReal.add_lt_add h hx)
  let η (t : Icc (0 : ℝ) 1) := σ ⟨γ t, hγU t⟩
  have hcη : Continuous η :=
    hσ.comp ((hγ.continuous.comp continuous_subtype_val).subtype_mk hγU)
  have hlocal (t : Icc (0 : ℝ) 1) :
      ∃ V : Set (Icc (0 : ℝ) 1), IsOpen V ∧ t ∈ V ∧
        ∀ s ∈ V, ∀ u ∈ V, edist (η s) (η u) ≤ edist (γ s) (γ u) := by
    obtain ⟨V, Vopen, hV, hdist⟩ := hp (η t)
    refine ⟨η ⁻¹' V, Vopen.preimage hcη, hV, fun s hs u hu => ?_⟩
    rw [← hdist (η s) hs (η u) hu]
    change edist (p (σ ⟨γ s, hγU s⟩)) (p (σ ⟨γ u, hγU u⟩)) ≤ edist (γ s) (γ u)
    rw [hpσ, hpσ]
  have h := q68 zero_le_one γ hγ.contMDiffOn η hlocal
  refine le_trans ?_ (hlen.le.trans (min_le_left _ _))
  have hleft : (⟨γ 0, hγU ⟨0, le_rfl, zero_le_one⟩⟩ : U) =
      ⟨x, hU (hx.trans_le (le_self_add.trans le_self_add))⟩ := Subtype.ext hγx
  have hright : (⟨γ 1, hγU ⟨1, zero_le_one, le_rfl⟩⟩ : U) =
      ⟨y, hU (hy.trans_le (le_self_add.trans le_self_add))⟩ := Subtype.ext hγy
  simpa only [η, hleft, hright] using h

end ControlledExhaustion

end

section

open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace ControlledExhaustion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- An open ball for the Riemannian length distance contains a path from its
center to each of its points. -/
theorem q71 {x y : M} {r : ℝ≥0∞} (hy : y ∈ Metric.eball x r) :
    ∃ γ : Icc (0 : ℝ) 1 → Metric.eball x r,
      Continuous γ ∧ (γ ⟨0, le_rfl, zero_le_one⟩).1 = x ∧
        (γ ⟨1, zero_le_one, le_rfl⟩).1 = y := by
  have h : riemannianEDist I x y < r := by
    rw [← IsRiemannianManifold.out (I := I), edist_comm]
    exact hy
  obtain ⟨γ, hγx, hγy, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
  have hγmem (t : Icc (0 : ℝ) 1) : γ t ∈ Metric.eball x r := by
    change edist (γ t) x < r
    rw [edist_comm, IsRiemannianManifold.out (I := I)]
    refine (riemannianEDist_le_pathELength
      (hγ.contMDiffOn.mono (Icc_subset_Icc le_rfl t.2.2)) hγx rfl t.2.1).trans_lt ?_
    exact (pathELength_mono le_rfl t.2.2).trans_lt hlen
  refine ⟨fun t => ⟨γ t, hγmem t⟩, ?_, hγx, hγy⟩
  exact (hγ.continuous.comp continuous_subtype_val).subtype_mk hγmem

include I in
theorem q72 (x : M) {r : ℝ≥0∞} (hr : 0 < r) :
    IsPreconnected (Metric.eball x r) := by
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  refine ⟨x, Metric.mem_eball_self hr, fun y hy => ?_⟩
  obtain ⟨γ, hγ, hγx, hγy⟩ := q71 (I := I) hy
  let path : Path x y :=
    { toFun := fun t => (γ t).1
      continuous_toFun := continuous_subtype_val.comp hγ
      source' := hγx
      target' := hγy }
  exact ⟨path, fun t => (γ t).2⟩

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [EMetricSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : N => TangentSpace J x)] [IsRiemannianManifold J N]

include I J in
/-- Projection on a Riemannian covering is an isometric bijection on a ball
if a continuous section through its center is defined on the base ball of
triple radius. -/
theorem q73 (p : N → M) (hcov : IsCoveringMap p)
    (hp : ∀ x, ∃ V : Set N, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ z ∈ V, edist (p y) (p z) = edist y z)
    (x : N) {r : ℝ≥0∞} (hr : 0 < r) (U : Set M)
    (hU : Metric.eball (p x) (r + r + r) ⊆ U)
    (σ : U → N) (hσ : Continuous σ) (hpσ : ∀ w : U, p (σ w) = w.1)
    (hxσ : σ ⟨p x, hU ((edist_self _).trans_lt (hr.trans_le (le_self_add.trans le_self_add)))⟩ = x) :
    ∃ e : Metric.eball x r ≃ᵢ Metric.eball (p x) r,
      ∀ y : Metric.eball x r, (e y).1 = p y.1 := by
  have hLip := q69 (I := J) p fun y => by
    obtain ⟨V, hV, hy, hd⟩ := hp y
    exact ⟨V, hV, hy, fun a ha b hb => (hd a ha b hb).le⟩
  have hdist (a b : N) : edist (p a) (p b) ≤ edist a b := by
    simpa using hLip a b
  have hbot : r ≤ r + r + r := le_self_add.trans le_self_add
  have hU' : Metric.eball (p x) r ⊆ U := fun _ hw => hU (hw.trans_le hbot)
  let forward (y : Metric.eball x r) : Metric.eball (p x) r :=
    ⟨p y.1, (hdist y.1 x).trans_lt y.2⟩
  let backward (w : Metric.eball (p x) r) : Metric.eball x r := by
    refine ⟨σ ⟨w.1, hU' w.2⟩, ?_⟩
    have h := q70 (I := I) p hp U σ hσ hpσ (p x) r hU
      w.1 (p x) w.2 ((edist_self _).trans_lt hr)
    rw [hxσ] at h
    exact h.trans_lt w.2
  have hleft (y : Metric.eball x r) : backward (forward y) = y := by
    obtain ⟨γ, hcγ, hγx, hγy⟩ := q71 (I := J) y.2
    let g₁ : Icc (0 : ℝ) 1 → N := fun t => (γ t).1
    let g₂ : Icc (0 : ℝ) 1 → N := fun t => σ ⟨p (γ t).1, hU' (forward (γ t)).2⟩
    have hg₁ : Continuous g₁ := continuous_subtype_val.comp hcγ
    have hg₂ : Continuous g₂ := hσ.comp ((hLip.continuous.comp hg₁).subtype_mk _)
    have hcomp : p ∘ g₁ = p ∘ g₂ := by
      funext t
      exact (hpσ ⟨p (γ t).1, hU' (forward (γ t)).2⟩).symm
    let : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hfirst : g₁ ⟨0, le_rfl, zero_le_one⟩ = g₂ ⟨0, le_rfl, zero_le_one⟩ := by
      change (γ ⟨0, le_rfl, zero_le_one⟩).1 = σ ⟨_, _⟩
      have hsub : (⟨p (γ ⟨0, le_rfl, zero_le_one⟩).1, hU' (forward (γ ⟨0, le_rfl, zero_le_one⟩)).2⟩ : U)
          = ⟨p x, hU ((edist_self _).trans_lt (hr.trans_le hbot))⟩ := Subtype.ext (congrArg p hγx)
      rw [hsub, hxσ, hγx]
    have hlast := congrFun (hcov.eq_of_comp_eq hg₁ hg₂ hcomp _ hfirst) ⟨1, zero_le_one, le_rfl⟩
    apply Subtype.ext
    have hsub : (⟨p (γ ⟨1, zero_le_one, le_rfl⟩).1, hU' (forward (γ ⟨1, zero_le_one, le_rfl⟩)).2⟩ : U)
        = ⟨p y.1, hU' (forward y).2⟩ := Subtype.ext (congrArg p hγy)
    change (γ ⟨1, zero_le_one, le_rfl⟩).1 = σ ⟨_, _⟩ at hlast
    rw [hsub, hγy] at hlast
    exact hlast.symm
  have hright (w : Metric.eball (p x) r) : forward (backward w) = w := Subtype.ext (hpσ _)
  refine ⟨⟨⟨forward, backward, hleft, hright⟩, ?_⟩, fun _ => rfl⟩
  intro a b
  change edist (p a.1) (p b.1) = edist a.1 b.1
  apply le_antisymm (hdist a.1 b.1)
  have ha := congrArg Subtype.val (hleft a)
  have hb := congrArg Subtype.val (hleft b)
  change σ ⟨p a.1, hU' (forward a).2⟩ = a.1 at ha
  change σ ⟨p b.1, hU' (forward b).2⟩ = b.1 at hb
  simpa only [ha, hb] using q70 (I := I) p hp U σ hσ hpσ (p x) r hU
    (p a.1) (p b.1) (forward a).2 (forward b).2

include I J in
/-- There is a common radius below which projection identifies every ball of
a Riemannian covering of a compact base with its image ball. -/
theorem q74 [CompactSpace M]
    (p : N → M) (hcov : IsCoveringMap p)
    (hp : ∀ x, ∃ V : Set N, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ z ∈ V, edist (p y) (p z) = edist y z) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ r : ℝ≥0, 0 < r → r ≤ ρ → ∀ x : N,
      ∃ e : Metric.eball x (r : ℝ≥0∞) ≃ᵢ Metric.eball (p x) (r : ℝ≥0∞),
        ∀ y : Metric.eball x (r : ℝ≥0∞), (e y).1 = p y.1 := by
  choose U hmem hOpen _ hHomeo hH using fun x => (hcov x).2
  have hcover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_emetric isCompact_univ hOpen hcover
  let q : ℝ≥0 := (min δ 1).toNNReal
  have hq : (q : ℝ≥0∞) = min δ 1 :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hqpos : 0 < q := by exact_mod_cast (show (0 : ℝ≥0∞) < q by rw [hq]; exact lt_min hδ zero_lt_one)
  refine ⟨q / 3, div_pos hqpos (by norm_num), fun r hr hrq x => ?_⟩
  obtain ⟨z, hz⟩ := hLeb (p x) (mem_univ _)
  have hsum : r + r + r ≤ q := by
    rw [le_div_iff₀ (show (0 : ℝ≥0) < 3 by norm_num)] at hrq
    convert hrq using 1
    ring
  have hsum' : (r : ℝ≥0∞) + r + r ≤ δ := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    exact (ENNReal.coe_le_coe.mpr hsum).trans (hq ▸ min_le_left _ _)
  have hU : Metric.eball (p x) ((r : ℝ≥0∞) + r + r) ⊆ U z :=
    fun _ hw => hz (hw.trans_le hsum')
  have hr' : (0 : ℝ≥0∞) < r := by exact_mod_cast hr
  let x₀ : p ⁻¹' U z := ⟨x, hz ((edist_self _).trans_lt hδ)⟩
  let σ (w : U z) : N := (hHomeo z).symm (w, (hHomeo z x₀).2)
  have hσ : Continuous σ := by dsimp [σ]; fun_prop
  have hpσ (w : U z) : p (σ w) = w.1 := by
    change p ((hHomeo z).symm (w, (hHomeo z x₀).2)) = w.1
    exact (hH z _).symm.trans (congrArg (fun w => w.1.1) ((hHomeo z).apply_symm_apply _))
  let w₀ : U z := ⟨p x, hU ((edist_self _).trans_lt (hr'.trans_le (le_self_add.trans le_self_add)))⟩
  have hx₀ : (hHomeo z x₀).1 = w₀ := Subtype.ext (hH z x₀)
  have hσx : σ w₀ = x := by
    change ((hHomeo z).symm (w₀, (hHomeo z x₀).2)).1 = x
    rw [← hx₀, Prod.mk.eta, (hHomeo z).symm_apply_apply]
  exact q73 (I := I) (J := J) p hcov hp x hr' (U z) hU σ hσ hpσ hσx

end ControlledExhaustion

end

section

open Set Filter
open scoped Topology

namespace ControlledExhaustion

section Sheets

variable {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  (p : Y → X) {U : Set X} (e : (p ⁻¹' U) ≃ₜ U × F)

/-- The sheet of an evenly covered set with the given index. -/
def q75 (i : F) : Set Y :=
  Subtype.val '' (Prod.snd ∘ e) ⁻¹' {i}

theorem q76 {i : F} {y : Y} :
    y ∈ q75 p e i ↔ ∃ hy : p y ∈ U, (e ⟨y, hy⟩).2 = i := by
  constructor
  · rintro ⟨⟨y, hy⟩, hi, rfl⟩
    exact ⟨hy, hi⟩
  · rintro ⟨hy, hi⟩
    exact ⟨⟨y, hy⟩, hi, rfl⟩

theorem q77 [DiscreteTopology F] (hU : IsOpen (p ⁻¹' U)) (i : F) :
    IsOpen (q75 p e i) :=
  hU.isOpenMap_subtype_val _ ((continuous_snd.comp e.continuous).isOpen_preimage _ (isOpen_discrete _))

/-- Pull back a function to one sheet and extend it by zero. -/
noncomputable def q78 (i : F) (g : X → ℝ) : Y → ℝ := by
  classical
  exact (q75 p e i).piecewise (g ∘ p) 0

theorem q79 {i : F} {g : X → ℝ} {y : Y} (hy : y ∈ q75 p e i) :
    q78 p e i g y = g (p y) := by
  classical
  exact piecewise_eq_of_mem _ _ _ hy

theorem q80 {i : F} {g : X → ℝ} {y : Y} (hy : y ∉ q75 p e i) :
    q78 p e i g y = 0 := by
  classical
  exact piecewise_eq_of_notMem _ _ _ hy

theorem q81 {i : F} {g : X → ℝ} :
    Function.support (q78 p e i g) = q75 p e i ∩ p ⁻¹' Function.support g := by
  classical
  ext y
  by_cases hy : y ∈ q75 p e i
  · simp [hy, Function.mem_support, q79 p e hy]
  · simp [hy, Function.mem_support, q80 p e hy]

variable [T2Space Y]

theorem q82 [DiscreteTopology F]
    (hp : Continuous p) (hU : IsOpen (p ⁻¹' U))
    (he : ∀ y : p ⁻¹' U, (e y).1.1 = p y.1) (i : F) (g : X → ℝ)
    (hg : Continuous g) (hgC : HasCompactSupport g) (hsub : tsupport g ⊆ U) :
    Continuous (q78 p e i g) ∧ HasCompactSupport (q78 p e i g) := by
  let σ (x : U) : Y := (e.symm (x, i)).1
  let K : Set Y := σ '' ((Subtype.val : U → X) ⁻¹' tsupport g)
  have hσ : Continuous σ := by dsimp [σ]; fun_prop
  have hKs : IsCompact K := by
    have h : tsupport g ⊆ Set.range (Subtype.val : U → X) := fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩
    exact (Topology.IsInducing.subtypeVal.isCompact_preimage' hgC h).image hσ
  have hKsheet : K ⊆ q75 p e i := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨e.symm (x, i), by simp, rfl⟩
  have hKsupport : Function.support (q78 p e i g) ⊆ K := by
    rw [q81]
    rintro y ⟨hs, hgy⟩
    obtain ⟨hy, hi⟩ := (q76 p e).mp hs
    let y₀ : p ⁻¹' U := ⟨y, hy⟩
    refine ⟨(e y₀).1, ?_, ?_⟩
    · change (e y₀).1.1 ∈ tsupport g
      rw [he]
      exact subset_tsupport g hgy
    · change (e.symm ((e y₀).1, i)).1 = y
      rw [← show (e y₀).2 = i from hi, Prod.mk.eta, e.symm_apply_apply]
  have hKclosed := hKs.isClosed
  constructor
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ q75 p e i
    · have hnear : ∀ᶠ z in 𝓝 y, z ∈ q75 p e i :=
        (q77 p e hU i).mem_nhds hy
      exact (hg.comp hp).continuousAt.congr (hnear.mono fun _ hz =>
        (q79 p e hz).symm)
    · have hKy : y ∈ Kᶜ := fun h => hy (hKsheet h)
      have hnear : ∀ᶠ z in 𝓝 y, z ∈ Kᶜ := hKclosed.isOpen_compl.mem_nhds hKy
      exact (continuousAt_const (y := (0 : ℝ))).congr (hnear.mono fun z hz => by
        by_contra h
        exact hz (hKsupport (Ne.symm h)))
  · exact hKs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hKsupport hKclosed)

omit [T2Space Y] in
theorem q83 [DiscreteTopology F] {S : Set Y}
    (hS : IsPreconnected S) (hmap : S ⊆ p ⁻¹' U) (y : Y) (hy : y ∈ S) :
    S ⊆ q75 p e (e ⟨y, hmap hy⟩).2 := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let idx (z : S) : F := (e ⟨z.1, hmap z.2⟩).2
  have hcidx : Continuous idx := (continuous_snd.comp e.continuous).comp
    (continuous_subtype_val.subtype_mk _)
  intro z hz
  exact (q76 p e).mpr
    ⟨hmap hz, TotallyDisconnectedSpace.eq_of_continuous idx hcidx ⟨z, hz⟩ ⟨y, hy⟩⟩

end Sheets

end ControlledExhaustion

end

section

open Set Filter Function Metric
open scoped Topology BigOperators

namespace ControlledExhaustion

variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [Fintype ι]
  {F : ι → Type*} [∀ i, TopologicalSpace (F i)] [∀ i, DiscreteTopology (F i)]

/-- On a sufficiently small ball, the lift of each base function is supported
on at most one sheet. The radius depends only on the compact base supports. -/
theorem q84 (p : Y → X)
    (hp : ∀ a b, dist (p a) (p b) ≤ dist a b)
    (hconn : ∀ (y : Y) (r : ℝ), 0 < r → IsPreconnected (ball y r))
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (e : ∀ i, (p ⁻¹' U i) ≃ₜ U i × F i) (g : ι → X → ℝ)
    (hC : ∀ i, HasCompactSupport (g i)) (hsub : ∀ i, tsupport (g i) ⊆ U i) :
    ∃ r > 0, ∀ (y : Y) (i : ι), (∀ z ∈ ball y r, g i (p z) = 0) ∨
      ∃ j : F i, ball y r ⊆ q75 p (e i) j := by
  choose ε hε hεU using fun i => (hC i).exists_cthickening_subset_open (hU i) (hsub i)
  obtain ⟨δ, hδ, hδε⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hε
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  refine ⟨r, hr, fun y i => ?_⟩
  by_cases h : ∀ z ∈ ball y r, g i (p z) = 0
  · exact Or.inl h
  · push Not at h
    obtain ⟨w, hw, hwg⟩ := h
    have hmaps : ball y r ⊆ p ⁻¹' U i := by
      intro z hz
      apply hεU i
      apply mem_cthickening_of_dist_le (p z) (p w) (ε i) _ (subset_tsupport (g i) hwg)
      have hzw : dist (p z) (p w) < r + r :=
        ((hp z w).trans (dist_triangle z y w)).trans_lt
          (add_lt_add hz ((dist_comm y w).trans_lt hw))
      have hi : δ < ε i := by simpa using hδε i
      exact hzw.le.trans (show r + r ≤ ε i by dsimp [r]; linarith)
    refine Or.inr ⟨(e i ⟨y, hmaps (mem_ball_self hr)⟩).2, ?_⟩
    exact q83 p (e i) (hconn y r hr) hmaps y (mem_ball_self hr)

/-- A finite subordinate partition on the base of a covering lifts to a
locally finite compactly supported partition. Locally its finite sums agree
with base subset sums on balls of one radius. -/
theorem q85 (p : Y → X) (hp : Continuous p)
    (hd : ∀ a b, dist (p a) (p b) ≤ dist a b)
    (hconn : ∀ (y : Y) (r : ℝ), 0 < r → IsPreconnected (ball y r))
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (e : ∀ i, (p ⁻¹' U i) ≃ₜ U i × F i)
    (he : ∀ i (y : p ⁻¹' U i), (e i y).1.1 = p y.1)
    (g : PartitionOfUnity ι X univ) (hC : ∀ i, HasCompactSupport (g i))
    (hsub : ∀ i, tsupport (g i) ⊆ U i) :
    ∃ (ρ : PartitionOfUnity (Σ i, F i) Y univ) (r : ℝ), 0 < r ∧
      (∀ a, HasCompactSupport (ρ a)) ∧
      ∀ (s : Finset (Σ i, F i)) (y : Y), ∃ t : Finset ι,
        ∀ z ∈ ball y r, ∑ a ∈ s, ρ a z = ∑ i ∈ t, g i (p z) := by
  classical
  let f (a : Σ i, F i) : Y → ℝ := q78 p (e a.1) a.2 (g a.1)
  have hcf (a : Σ i, F i) : Continuous (f a) ∧ HasCompactSupport (f a) :=
    q82 p (e a.1) hp ((hU a.1).preimage hp)
      (he a.1) a.2 (g a.1) (g a.1).continuous (hC a.1) (hsub a.1)
  obtain ⟨r, hr, hlocal⟩ := q84 p hd hconn U hU e
    (fun i => g i) hC hsub
  let active (y : Y) : Set (Σ i, F i) := {a | (support (f a) ∩ ball y r).Nonempty}
  have hsheet (y : Y) (a : Σ i, F i) (ha : a ∈ active y) : ball y r ⊆ q75 p (e a.1) a.2 := by
    obtain ⟨z, hzF, hz⟩ := ha
    have ⟨hzS, hzG⟩ := (Set.ext_iff.mp (q81 p (e a.1)) z).mp hzF
    rcases hlocal y a.1 with hzero | ⟨j, hj⟩
    · exact (hzG (hzero z hz)).elim
    · obtain ⟨hzU, ha'⟩ := (q76 p (e a.1)).mp hzS
      obtain ⟨_, hj'⟩ := (q76 p (e a.1)).mp (hj hz)
      exact (hj'.symm.trans ha') ▸ hj
  have hinj (y : Y) : (active y).InjOn (Sigma.fst : (Σ i, F i) → ι) := by
    rintro ⟨i, a⟩ ha ⟨j, b⟩ hb h
    change i = j at h
    subst j
    obtain ⟨hy, hya⟩ := (q76 p (e i)).mp (hsheet y ⟨i, a⟩ ha (mem_ball_self hr))
    obtain ⟨_, hyb⟩ := (q76 p (e i)).mp (hsheet y ⟨i, b⟩ hb (mem_ball_self hr))
    exact congrArg (Sigma.mk i) (hya.symm.trans hyb)
  have hfin : LocallyFinite (fun a => support (f a)) := fun y =>
    ⟨ball y r, ball_mem_nhds y hr, (Set.toFinite _).of_finite_image (hinj y)⟩
  have hsum (s : Finset (Σ i, F i)) (y : Y) : ∃ t : Finset ι,
      (∀ i, i ∈ t ↔ ∃ a ∈ s, a ∈ active y ∧ a.1 = i) ∧
      ∀ z ∈ ball y r, ∑ a ∈ s, f a z = ∑ i ∈ t, g i (p z) := by
    let s' := s.filter (fun a => a ∈ active y)
    refine ⟨s'.image Sigma.fst, fun i => ?_, fun z hz => ?_⟩
    · simp [s', Finset.mem_image, and_assoc]
    calc
      _ = ∑ a ∈ s', f a z := by
        rw [show s' = _ by rfl, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases h : a ∈ active y
        · simp [h]
        · have hz' : f a z = 0 := by
            by_contra hfz
            exact h ⟨z, hfz, hz⟩
          simp [h, hz']
      _ = ∑ a ∈ s', g a.1 (p z) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        exact q79 p (e a.1) (hsheet y a (Finset.mem_filter.mp ha).2 hz)
      _ = _ := (Finset.sum_image (s := s') (f := fun i => g i (p z))
        (fun a ha b hb hab => hinj y (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab)).symm
  have hone (y : Y) : ∑ᶠ a, f a y = 1 := by
    let s := (hfin.point_finite y).toFinset
    have hs : Function.support (fun a => f a y) ⊆ s := fun a ha => Finite.mem_toFinset _ |>.mpr ha
    rw [finsum_eq_sum_of_support_subset _ hs]
    obtain ⟨t, ht, hf⟩ := hsum s y
    rw [hf y (mem_ball_self hr)]
    apply g.sum_finsupport' (mem_univ _)
    intro i hi
    have hgi := (g.mem_finsupport _).mp hi
    have hyU : p y ∈ U i := hsub i (subset_tsupport (g i) hgi)
    let a : Σ i, F i := ⟨i, (e i ⟨y, hyU⟩).2⟩
    have hyS : y ∈ q75 p (e i) a.2 := (q76 p (e i)).mpr ⟨hyU, rfl⟩
    have hfy : y ∈ support (f a) := by
      change f a y ≠ 0
      exact (q79 p (e i) hyS).trans_ne hgi
    exact (ht i).mpr ⟨a, hs hfy, ⟨y, hfy, mem_ball_self hr⟩, rfl⟩
  have hnonneg (a : Σ i, F i) (y : Y) : 0 ≤ f a y := by
    change 0 ≤ q78 p (e a.1) a.2 (g a.1) y
    by_cases hy : y ∈ q75 p (e a.1) a.2
    · rw [q79 p (e a.1) hy]
      exact g.nonneg a.1 (p y)
    · rw [q80 p (e a.1) hy]
  let ρ : PartitionOfUnity (Σ i, F i) Y univ :=
    { toFun := fun a => ⟨f a, (hcf a).1⟩
      locallyFinite' := hfin
      nonneg' := hnonneg
      sum_eq_one' := fun y _ => hone y
      sum_le_one' := fun y => (hone y).le }
  refine ⟨ρ, r, hr, fun a => (hcf a).2, fun s y => ?_⟩
  obtain ⟨t, _, ht⟩ := hsum s y
  exact ⟨t, ht⟩

end ControlledExhaustion

end

section

open Set Function Manifold
open scoped ContDiff Manifold

namespace ControlledExhaustion

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- A continuous cutoff can be made smooth while preserving its zero set, its
one set, and a designated intermediate level. -/
theorem q86 (u : X → ℝ) (hu : Continuous u)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ g : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      (∀ x, g x = 0 ↔ u x = 0) ∧
      (∀ x, g x = 1 ↔ u x = 1) ∧
      ∀ x, g x = τ ↔ u x = τ := by
  obtain ⟨a, ha, hArange, hAsupp, hAone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I
      (s := u ⁻¹' Iio τ) (t := u ⁻¹' {0})
      (isOpen_Iio.preimage hu) (isClosed_singleton.preimage hu)
      (fun x hx => by
        change u x = 0 at hx
        change u x < τ
        simpa [hx] using hτ₀)
  obtain ⟨b, hb, hBrange, hBsupp, hBone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I
      (s := u ⁻¹' Ioi τ) (t := u ⁻¹' {1})
      (isOpen_Ioi.preimage hu) (isClosed_singleton.preimage hu)
      (fun x hx => by
        change u x = 1 at hx
        change τ < u x
        simpa [hx] using hτ₁)
  let g (x : X) := τ * (1 - a x) + (1 - τ) * b x
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_const.mul (contMDiff_const.sub ha)).add (contMDiff_const.mul hb)
  have haI (x : X) : a x ∈ Icc 0 1 := hArange (mem_range_self x)
  have hbI (x : X) : b x ∈ Icc 0 1 := hBrange (mem_range_self x)
  have hτ' : 0 < 1 - τ := sub_pos.mpr hτ₁
  have hrange (x : X) : g x ∈ Icc 0 1 := by
    constructor
    · exact add_nonneg (mul_nonneg hτ₀.le (sub_nonneg.mpr (haI x).2))
        (mul_nonneg hτ'.le (hbI x).1)
    · calc
        g x ≤ τ * 1 + (1 - τ) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (by linarith [(haI x).1]) hτ₀.le)
          (mul_le_mul_of_nonneg_left (hbI x).2 hτ'.le)
        _ = 1 := by ring
  have ha0 (x : X) : a x = 0 ↔ ¬ u x < τ := by
    rw [← notMem_support, hAsupp]
    rfl
  have hb0 (x : X) : b x = 0 ↔ ¬ τ < u x := by
    rw [← notMem_support, hBsupp]
    rfl
  have hlow (x : X) (hx : u x < τ) : g x = τ * (1 - a x) := by
    simp [g, (hb0 x).2 (not_lt_of_ge hx.le)]
  have hhigh (x : X) (hx : τ < u x) : g x = τ + (1 - τ) * b x := by
    simp [g, (ha0 x).2 (not_lt_of_ge hx.le)]
  have hmid (x : X) (hx : u x = τ) : g x = τ := by
    simp [g, (ha0 x).2 (by simp [hx]), (hb0 x).2 (by simp [hx])]
  have hlt (x : X) (hx : u x < τ) : g x < τ := by
    rw [hlow x hx]
    have haP : 0 < a x := lt_of_le_of_ne (haI x).1 (Ne.symm (fun hz => (ha0 x).1 hz hx))
    nlinarith [mul_pos hτ₀ haP]
  have hgt (x : X) (hx : τ < u x) : τ < g x := by
    rw [hhigh x hx]
    have hbP : 0 < b x := lt_of_le_of_ne (hbI x).1 (Ne.symm (fun hz => (hb0 x).1 hz hx))
    linarith [mul_pos hτ' hbP]
  refine ⟨g, hg, hrange, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have h : u x < τ := by
        rcases lt_trichotomy (u x) τ with h | h | h
        · exact h
        · linarith [hmid x h]
        · linarith [hgt x h]
      rw [hlow x h, mul_eq_zero] at hx
      exact (hAone x).2 (by linarith [hx.resolve_left hτ₀.ne'])
    · intro hx
      rw [hlow x (hx.symm ▸ hτ₀), (hAone x).1 hx]
      ring
  · intro x
    constructor
    · intro hx
      have h : τ < u x := by
        rcases lt_trichotomy (u x) τ with h | h | h
        · linarith [hlt x h]
        · linarith [hmid x h]
        · exact h
      rw [hhigh x h] at hx
      have heq : (1 - τ) * (1 - b x) = 0 := by linarith
      exact (hBone x).2 (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hτ'.ne')).symm
    · intro hx
      rw [hhigh x (hx.symm ▸ hτ₁), (hBone x).1 hx]
      ring
  · intro x
    constructor
    · intro hx
      rcases lt_trichotomy (u x) τ with h | h | h
      · linarith [hlt x h]
      · exact h
      · linarith [hgt x h]
    · exact hmid x

end ControlledExhaustion

end

section

open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace ControlledExhaustion

noncomputable def q87 {X : Type*} (u : ℕ → X → ℝ) (x : X) : ℝ :=
  ∑' i, (1 - u i x)

private theorem q88 {X : Type*} {u : ℕ → X → ℝ}
    (hstep : ∀ i x, u i x ≠ 0 → u (i + 1) x = 1)
    {x : X} {i : ℕ} (hi : u i x ≠ 0) :
    ∀ j, i < j → u j x = 1 := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = i
    · subst j
      exact hstep i x hi
    · have hp := ih (by omega)
      exact hstep j x (hp ▸ one_ne_zero)

private theorem q89 {X : Type*} (u : ℕ → X → ℝ)
    (hstep : ∀ i x, u i x ≠ 0 → u (i + 1) x = 1)
    {x : X} (hex : ∃ i, u i x = 1) :
    ∃ i, u i x ≠ 0 ∧ (∀ j < i, u j x = 0) ∧ (∀ j > i, u j x = 1) := by
  classical
  have ex : ∃ i, u i x ≠ 0 := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi ▸ one_ne_zero⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_, q88 hstep (Nat.find_spec ex)⟩
  intro j hj
  by_contra hn
  exact Nat.not_lt_of_ge (Nat.find_min' ex hn) hj

private theorem q90 {X : Type*} (u : ℕ → X → ℝ) (x : X) (i : ℕ)
    (hbefore : ∀ j < i, u j x = 0) (hafter : ∀ j > i, u j x = 1) :
    q87 u x = (i : ℝ) + 1 - u i x := by
  unfold q87
  rw [tsum_eq_sum (s := Finset.range (i + 1))]
  · rw [Finset.sum_range_succ]
    have hs : (∑ j ∈ Finset.range i, (1 - u j x)) = (i : ℝ) := by
      calc
        _ = ∑ _j ∈ Finset.range i, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          simp [hbefore j (Finset.mem_range.mp hj)]
        _ = _ := by simp
    rw [hs]
    ring
  · intro j hj
    have h : i < j := by simpa using Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj))
    simp [hafter j h]

/-- The noninteger levels of the assembled q87 are exactly the levels of the
corresponding cutoff. -/
theorem q91 {X : Type*} (u : ℕ → X → ℝ)
    (h01 : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hstep : ∀ i x, u i x ≠ 0 → u (i + 1) x = 1)
    (hex : ∀ x, ∃ i, u i x = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (i : ℕ) (x : X) :
    q87 u x = (i : ℝ) + 1 - τ ↔ u i x = τ := by
  obtain ⟨j, hj, hbefore, hafter⟩ := q89 u hstep (hex x)
  rw [q90 u x j hbefore hafter]
  rcases lt_trichotomy j i with hj' | rfl | hj'
  · have hi : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hj'
    rw [hafter i hj']
    constructor <;> intro h <;> linarith [(h01 j x).1]
  · constructor <;> intro h <;> linarith
  · have hi : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hj'
    rw [hbefore i hj']
    constructor <;> intro h <;> linarith [(h01 j x).2]

theorem q92 {X : Type*} (u : ℕ → X → ℝ)
    (h01 : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hstep : ∀ i x, u i x ≠ 0 → u (i + 1) x = 1)
    (hex : ∀ x, ∃ i, u i x = 1) (x : X) : 0 ≤ q87 u x := by
  obtain ⟨i, _, hbefore, hafter⟩ := q89 u hstep (hex x)
  rw [q90 u x i hbefore hafter]
  linarith [(h01 i x).2, Nat.cast_nonneg (α := ℝ) i]

theorem q93 {X : Type*} (u : ℕ → X → ℝ)
    (h01 : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hstep : ∀ i x, u i x ≠ 0 → u (i + 1) x = 1)
    (hex : ∀ x, ∃ i, u i x = 1) {x : X} {j : ℕ} (hz : u j x = 0) :
    (j : ℝ) + 1 ≤ q87 u x := by
  obtain ⟨i, hi, hbefore, hafter⟩ := q89 u hstep (hex x)
  have hj : j < i := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · exact hi (h ▸ hz)
    · rw [hafter j h] at hz
      exact one_ne_zero hz
  have hn : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hj
  rw [q90 u x i hbefore hafter]
  linarith [(h01 i x).2]

section Smooth

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]

theorem q94 (u : ℕ → X → ℝ)
    (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i))
    (hLocal : ∀ x, ∃ m, ∀ᶠ y in 𝓝 x, ∀ i ≥ m, u i y = 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (q87 u) := by
  intro x
  obtain ⟨m, hm⟩ := hLocal x
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ Finset.range m, (1 - u i y)) :=
    contMDiff_finsetSum (fun i _ => contMDiff_const.sub (hu i))
  apply hs.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hm] with y hy
  unfold q87
  exact tsum_eq_sum (fun i hi => by simp [hy i (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi))])

theorem q95 (u : ℕ → X → ℝ)
    (h01 : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hstep : ∀ i x, u i x ≠ 0 → u (i + 1) x = 1)
    (hex : ∀ x, ∃ i, u i x = 1)
    (hC : ∀ i, HasCompactSupport (u i))
    (hheight : Continuous (q87 u)) (t : ℝ) :
    IsCompact (q87 u ⁻¹' Icc 0 t) := by
  obtain ⟨j, hj⟩ := exists_nat_gt t
  apply (hC j).of_isClosed_subset (isClosed_Icc.preimage hheight)
  intro x hx
  by_contra hn
  have hz : u j x = 0 := by
    by_contra h
    exact hn (subset_tsupport (u j) h)
  have hb := q93 u h01 hstep hex hz
  exact (not_lt_of_ge (show q87 u x ≤ t from hx.2)) (by linarith)

variable {ι : Type*}

private noncomputable def q96 (ρ : PartitionOfUnity ι X univ)
    (K : Set X) (hK : IsCompact K) : Finset ι :=
  (ρ.locallyFinite.closure.finite_nonempty_inter_compact hK).toFinset

private theorem q97 (ρ : PartitionOfUnity ι X univ)
    (K : Set X) (hK : IsCompact K) {x : X} (hx : x ∈ K) :
    ∑ i ∈ q96 ρ K hK, ρ i x = 1 := by
  apply ρ.sum_finsupport' (mem_univ x)
  intro i hi
  apply (Set.Finite.mem_toFinset _).mpr
  exact ⟨x, subset_tsupport (ρ i) ((ρ.mem_finsupport x).mp hi), hx⟩

private theorem q98 (ρ : PartitionOfUnity ι X univ)
    (s : Finset ι) :
    tsupport (fun x => ∑ i ∈ s, ρ i x) ⊆ ⋃ i ∈ s, tsupport (ρ i) := by
  apply closure_minimal ?_ (s.finite_toSet.isClosed_biUnion fun i _ => isClosed_tsupport (ρ i))
  intro x hx
  by_contra hn
  apply hx
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hp
  exact hn (mem_iUnion₂.mpr ⟨i, hi, subset_tsupport (ρ i) hp⟩)

/-- A locally finite continuous compactly supported partition yields a smooth
exhaustion whose selected levels match those of finite subsums. -/
theorem q99 [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    [T2Space X] [SigmaCompactSpace X] (ρ : PartitionOfUnity ι X univ)
    (hρ : ∀ i, HasCompactSupport (ρ i)) (K : CompactExhaustion X)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ (s : ℕ → Finset ι) (f : X → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ t : ℝ, IsCompact (f ⁻¹' Icc 0 t)) ∧
      ∀ (i : ℕ) (x : X), f x = (i : ℝ) + 1 - τ ↔ ∑ j ∈ s i, ρ j x = τ := by
  classical
  let s : ℕ → Finset ι := fun n => Nat.recOn n (q96 ρ (K 0) (K.isCompact 0))
    (fun i prev =>
      q96 ρ (K (i + 1) ∪ ⋃ j ∈ prev, tsupport (ρ j))
        ((K.isCompact (i + 1)).union (prev.isCompact_biUnion fun j _ => hρ j)))
  let u (i : ℕ) (x : X) := ∑ j ∈ s i, ρ j x
  have hK (i : ℕ) {x : X} (hx : x ∈ K i) : u i x = 1 := by
    cases i with
    | zero => exact q97 ρ (K 0) (K.isCompact 0) hx
    | succ i =>
      exact q97 ρ (K (i + 1) ∪ ⋃ j ∈ s i, tsupport (ρ j)) _
        (Or.inl hx)
  have hstep (i : ℕ) (x : X) (hx : u i x ≠ 0) : u (i + 1) x = 1 := by
    have hs : x ∈ ⋃ j ∈ s i, tsupport (ρ j) :=
      q98 ρ (s i) (subset_tsupport (u i) hx)
    exact q97 ρ (K (i + 1) ∪ ⋃ j ∈ s i, tsupport (ρ j)) _
      (Or.inr hs)
  have hC (i : ℕ) : HasCompactSupport (u i) := by
    exact ((s i).isCompact_biUnion fun j _ => hρ j).of_isClosed_subset
      (isClosed_tsupport (u i)) (q98 ρ (s i))
  have hcont (i : ℕ) : Continuous (u i) :=
    continuous_finsetSum (s i) (fun j _ => (ρ j).continuous)
  choose v hv h01 hzero hone hlevel using fun i =>
    q86 (I := I) (u i) (hcont i) hτ₀ hτ₁
  have hstep' (i : ℕ) (x : X) (hx : v i x ≠ 0) : v (i + 1) x = 1 :=
    (hone (i + 1) x).2 (hstep i x (fun h => hx ((hzero i x).2 h)))
  have hC' (i : ℕ) : HasCompactSupport (v i) := by
    have heq : Function.support (v i) = Function.support (u i) := by
      ext x
      exact not_congr (hzero i x)
    unfold HasCompactSupport tsupport at *
    simpa only [heq] using hC i
  have hLocal (x : X) : ∃ m, ∀ᶠ y in 𝓝 x, ∀ i ≥ m, v i y = 1 := by
    obtain ⟨m, hm⟩ := K.exists_mem_nhds x
    change ∀ᶠ y in 𝓝 x, y ∈ K m at hm
    exact ⟨m, hm.mono fun y hy i hi => (hone i y).2 (hK i (K.subset hi hy))⟩
  have hex (x : X) : ∃ i, v i x = 1 := by
    obtain ⟨i, hi⟩ := K.exists_mem x
    exact ⟨i, (hone i x).2 (hK i hi)⟩
  have hSmooth := q94 v hv hLocal
  refine ⟨s, q87 v, hSmooth, q92 v h01 hstep' hex,
    q95 v h01 hstep' hex hC' hSmooth.continuous, ?_⟩
  exact fun i x => (q91 v h01 hstep' hex hτ₀ hτ₁ i x).trans (hlevel i x)

end Smooth
end ControlledExhaustion

end

section

open Set Filter Metric Function Bundle Manifold
open scoped Topology ENNReal NNReal ContDiff Manifold

namespace ControlledExhaustion

variable {E H M N ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [SecondCountableTopology N] [Fintype ι]
  {F : ι → Type*} [∀ i, TopologicalSpace (F i)] [∀ i, DiscreteTopology (F i)]

include I in
/-- Starting from a finite partition on evenly covered sets, the selected
levels of a smooth proper q87 are locally pulled back from base subsets. -/
theorem q100 (p : N → M) (hc : Continuous p)
    (hd : ∀ x, ∃ V : Set N, IsOpen V ∧ x ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, dist (p a) (p b) = dist a b)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (e : ∀ i, (p ⁻¹' U i) ≃ₜ U i × F i)
    (he : ∀ i (x : p ⁻¹' U i), (e i x).1.1 = p x.1)
    (g : PartitionOfUnity ι M univ) (hC : ∀ i, HasCompactSupport (g i))
    (hsub : ∀ i, tsupport (g i) ⊆ U i)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ (f : N → ℝ) (r : ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ 0 < r ∧
      (∀ x, 0 ≤ f x) ∧ (∀ t : ℝ, IsCompact (f ⁻¹' Icc 0 t)) ∧
      ∀ (j : ℕ) (x : N), ∃ s : Finset ι, ∀ y ∈ ball x r,
        f y = (j : ℝ) + 1 - τ ↔ ∑ i ∈ s, g i (p y) = τ := by
  have hLip := q69 (I := I) p (fun x => by
    obtain ⟨V, hV, hmem, hdist⟩ := hd x
    refine ⟨V, hV, hmem, fun a ha b hb => ?_⟩
    rw [edist_dist, edist_dist, hdist a ha b hb])
  have hdist (a b : N) : dist (p a) (p b) ≤ dist a b := by simpa using hLip.dist_le_mul a b
  have hconn (x : N) (r : ℝ) (hr : 0 < r) : IsPreconnected (ball x r) := by
    rw [← Metric.eball_ofReal]
    exact q72 (I := I) x (ENNReal.ofReal_pos.mpr hr)
  obtain ⟨ρ, r, hr, hρ, hlocal⟩ := q85 p hc hdist hconn U hU e he g hC hsub
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨s, f, hf, hnonneg, hcomp, hlevels⟩ := q99 (I := I)
    ρ hρ (CompactExhaustion.choice N) hτ₀ hτ₁
  refine ⟨f, r, hf, hr, hnonneg, hcomp, fun j x => ?_⟩
  obtain ⟨t, ht⟩ := hlocal (s j) x
  exact ⟨t, fun y hy => (hlevels j y).trans (by rw [ht y hy])⟩

end ControlledExhaustion

end

section

open Set
open scoped NNReal Topology

namespace ControlledExhaustion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A Lipschitz map between metric spaces attains its optimal constant. -/
theorem q101 (f : X → Y) {K : ℝ≥0} (hK : LipschitzWith K f) :
    ∃ C : ℝ≥0, IsLeast {L : ℝ≥0 | LipschitzWith L f} C := by
  let S := {L : ℝ≥0 | LipschitzWith L f}
  have hS : IsClosed S := by
    have heq : S = ⋂ x : X, ⋂ y : X, {L : ℝ≥0 | dist (f x) (f y) ≤ (L : ℝ) * dist x y} := by
      ext L
      simp [S, lipschitzWith_iff_dist_le_mul]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (continuous_subtype_val.mul continuous_const)
  exact ⟨sInf S, hS.isLeast_csInf ⟨K, hK⟩ (OrderBot.bddBelow S)⟩

/-- For mutually inverse maps the two optimal constants both belong to
`[B⁻¹, B]` when both maps are `B`-Lipschitz. -/
theorem q102 [Nontrivial Y] (e : X ≃ Y)
    {B : ℝ≥0} (hB : 0 < B) (he : LipschitzWith B e) (hei : LipschitzWith B e.symm) :
    ∃ C D : ℝ≥0, IsLeast {L : ℝ≥0 | LipschitzWith L e} C ∧
      IsLeast {L : ℝ≥0 | LipschitzWith L e.symm} D ∧
      B⁻¹ ≤ C ∧ C ≤ B ∧ B⁻¹ ≤ D ∧ D ≤ B := by
  obtain ⟨C, hC⟩ := q101 _ he
  obtain ⟨D, hD⟩ := q101 _ hei
  have hCB : C ≤ B := hC.2 he
  have hDB : D ≤ B := hD.2 hei
  have hCl : LipschitzWith C e := hC.1
  have hDl : LipschitzWith D e.symm := hD.1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  have hd := dist_pos.mpr hxy
  have hprod : 1 ≤ C * D := by
    have h : dist x y ≤ ((C : ℝ) * D) * dist x y := calc
      dist x y = dist (e (e.symm x)) (e (e.symm y)) := by simp
      _ ≤ (C : ℝ) * dist (e.symm x) (e.symm y) := hCl.dist_le_mul _ _
      _ ≤ (C : ℝ) * ((D : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hDl.dist_le_mul _ _) C.coe_nonneg
      _ = _ := (mul_assoc _ _ _).symm
    have hr : (1 : ℝ) ≤ (C : ℝ) * (D : ℝ) :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using h) hd
    exact_mod_cast hr
  refine ⟨C, D, hC, hD, ?_, hCB, ?_, hDB⟩
  · rw [← one_div, div_le_iff₀ hB]
    exact hprod.trans (mul_le_mul_of_nonneg_left hDB zero_le)
  · rw [← one_div, div_le_iff₀ hB, mul_comm D B]
    exact hprod.trans (mul_le_mul_of_nonneg_right hCB zero_le)

end ControlledExhaustion

end

section

open Function Filter Set Metric Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal ENNReal BigOperators
open ControlledExhaustion

namespace OMA.S_mo_473998

private def q103 {X : Type*} [MetricSpace X] {s t : Set X} (h : s = t) :
    s ≃ᵢ t where
  toEquiv := Equiv.subtypeEquivProp h
  isometry_toFun := fun _ _ => rfl

/-- The full construction for the exhaustion and its uniformly charted levels. -/
theorem q104 : type_of% @OMA.S_mo_473998.main := by
  classical
  intro n hn M N _ _ _ _ _ _ _ _ hM _ _ _ _ _ _ _ cover hncomp hcover hsurj hloc
  let V := Model (n + 1)
  let I := 𝓘(ℝ, V)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Model (n + 1)) 1 (Model (n + 1))
      (fun x : M => TangentSpace 𝓘(ℝ, Model (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (h := hM) (WithTop.coe_le_coe.mpr le_top)
  have hN : Nonempty N := by
    by_contra hnN
    have := not_nonempty_iff.mp hnN
    exact hncomp isCompact_univ
  let x₀ : N := Classical.choice hN
  obtain ⟨s, U, hU, hdisc, ⟨e, he⟩, g₀, hg₀⟩ :=
    q0 (E := V) cover hcover
  have hs : Nonempty s := by
    by_contra hs
    have := not_nonempty_iff.mp hs
    have hz := g₀.sum_eq_one (mem_univ (cover x₀))
    simp [finsum_eq_sum_of_fintype, Finset.univ_eq_empty] at hz
  let j := Fin.last n
  obtain ⟨g, hgsub, hgreg⟩ := q65 j g₀
  let u (A : Finset s) (p : M) := ∑ i ∈ A, g i p
  have hu (A : Finset s) : Continuous (u A) :=
    (q63 A (fun i => (g i : M → ℝ)) (fun i _ => (g i).contMDiff)).continuous
  have hlevels (A : Finset s) : ∃ s₀ : ℝ≥0, 0 < s₀ ∧ ∀ r : ℝ≥0, 0 < r → r ≤ s₀ →
      ∃ C D : ℝ≥0, ∀ p, u A p = 1 / 2 → ∃ e : ball p r ≃ ball (0 : V) 1,
        LipschitzWith C e ∧ LipschitzWith D e.symm ∧
        ∀ x : ball p r, u A x = 1 / 2 ↔ (e x : V) j = 0 :=
    q67 j (u A) (1 / 2)
      (isClosed_eq (hu A) continuous_const).isCompact (hgreg A)
  choose sr hsr hchart using hlevels
  obtain ⟨δ, hδ, hδs⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : Finset s => (0 : ℝ))
    (fun A => show (0 : ℝ) < sr A by exact_mod_cast hsr A)
  have hl'edist (x : N) : ∃ V₀ : Set N, IsOpen V₀ ∧ x ∈ V₀ ∧
      ∀ y ∈ V₀, ∀ z ∈ V₀, edist (cover y) (cover z) = edist y z := by
    obtain ⟨V₀, hV, hx, hdist⟩ := hloc x
    exact ⟨V₀, hV, hx, fun y hy z hz => by rw [edist_dist, edist_dist, hdist y hy z hz]⟩
  obtain ⟨ρ, hρ, hIso⟩ := q74
    (I := I) (J := I) cover hcover hl'edist
  have hgc (i : s) : HasCompactSupport (g i) := (isClosed_tsupport _).isCompact
  have hgu (i : s) : tsupport (g i) ⊆ U i := (hgsub i).trans (hg₀ i)
  obtain ⟨f, r₀, hf, hr₀, hnonneg, hcomp, hforms⟩ :=
    q100 (I := I) cover hcover.continuous
      hloc U hU e he g.toPartitionOfUnity hgc hgu (τ := 1 / 2) (by norm_num) (by norm_num)
  let R₀ : ℝ≥0 := ⟨r₀, hr₀.le⟩
  let Δ : ℝ≥0 := ⟨δ, hδ.le⟩
  let r := min ρ (min R₀ Δ)
  have hr : 0 < r := lt_min hρ (lt_min (by exact_mod_cast hr₀) (by exact_mod_cast hδ))
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrr₀ : (r : ℝ) ≤ r₀ := by
    exact_mod_cast ((min_le_right ρ (min R₀ Δ)).trans (min_le_left R₀ Δ))
  have hrs (A : Finset s) : r ≤ sr A := by
    have haux : Δ ≤ sr A := by
      have h : δ < (sr A : ℝ) := by simpa only [zero_add] using hδs A
      exact_mod_cast h.le
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans haux
  choose C D hCD using fun A => hchart A r hr (hrs A)
  let B : ℝ≥0 := max 1 (max (Finset.univ.sup C) (Finset.univ.sup D))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hCB (A : Finset s) : C A ≤ B :=
    (Finset.le_sup (f := C) (Finset.mem_univ A)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDB (A : Finset s) : D A ≤ B :=
    (Finset.le_sup (f := D) (Finset.mem_univ A)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let t (k : ℕ) : ℝ := (k : ℝ) + 1 - 1 / 2
  refine ⟨f, hf, hnonneg, fun a _ => hcomp a, r, B⁻¹, t, by exact_mod_cast hr,
    inv_pos.mpr hB, fun k => ?_, ?_, ?_⟩
  · have hk : (0 : ℝ) ≤ k := by positivity
    dsimp [t]
    linarith
  · exact tendsto_atTop_mono (fun k => by dsimp [t]; linarith : ∀ k : ℕ, (k : ℝ) ≤ t k)
      tendsto_natCast_atTop_atTop
  intro k p hp
  obtain ⟨A, hA⟩ := hforms k p
  have hpr₀ := mem_ball_self hr₀ (x := p)
  have hpA : u A (cover p) = 1 / 2 := (hA p hpr₀).mp hp
  obtain ⟨a, ha⟩ : ∃ a : ball p r ≃ᵢ ball (cover p) r,
      ∀ y : ball p r, (a y).1 = cover y.1 := by
    obtain ⟨a₀, ha₀⟩ := hIso r hr hrρ p
    let left := q103 (Metric.eball_coe (x := p) (ε := r))
    let right := q103 (Metric.eball_coe (x := cover p) (ε := r))
    refine ⟨(left.symm.trans a₀).trans right, fun y => ?_⟩
    exact ha₀ (left.symm y)
  obtain ⟨b, hb, hb', heb⟩ := hCD A (cover p) hpA
  let chart := a.toEquiv.trans b
  have hchartLip : LipschitzWith B chart := by
    change LipschitzWith B (fun x => b (a x))
    simpa only [mul_one, Function.comp_def] using (hb.weaken (hCB A)).comp a.isometry.lipschitz
  have hchartInvLip : LipschitzWith B chart.symm := by
    change LipschitzWith B (fun x => a.symm (b.symm x))
    simpa only [one_mul, Function.comp_def] using a.symm.isometry.lipschitz.comp (hb'.weaken (hDB A))
  let z : V := EuclideanSpace.single j (1 / 2 : ℝ)
  have hz : z ∈ ball (0 : V) 1 := by
    rw [mem_ball, dist_zero_right]
    change ‖PiLp.single 2 (β := fun _ : Fin (n + 1) => ℝ) j (1 / 2 : ℝ)‖ < 1
    rw [PiLp.norm_single]
    norm_num
  have : Nontrivial (ball (0 : V) 1) := by
    refine nontrivial_of_ne (⟨z, hz⟩ : ball (0 : V) 1)
      ⟨0, mem_ball_self zero_lt_one⟩ (fun h => ?_)
    have h₀ := congrArg (fun x : ball (0 : V) 1 => (x : V) j) h
    change z j = 0 at h₀
    norm_num [z] at h₀
  obtain ⟨C₀, D₀, hC₀, hD₀, hC₁, hC₂, hD₁, hD₂⟩ :=
    q102 chart hB hchartLip hchartInvLip
  refine ⟨chart, ⟨C₀, hC₀, hC₁, by simpa only [inv_inv] using hC₂⟩,
    ⟨D₀, hD₀, hD₁, by simpa only [inv_inv] using hD₂⟩, fun x => ?_⟩
  have hlocal := hA x (ball_subset_ball hrr₀ x.property)
  have hbEquator := heb (a x)
  rw [ha] at hbEquator
  exact hlocal.trans hbEquator

end OMA.S_mo_473998

theorem OMA.solution : type_of% @OMA.S_mo_473998.main :=
  OMA.S_mo_473998.q104

end
