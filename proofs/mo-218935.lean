import OMAStatements.S_mo_218935

namespace MO218935Proof

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Convex differentiability and derivative convergence -/

/-- If `h : E → ℝ` is convex on `univ` and Fréchet differentiable at `x₀` with derivative `ℓ`,
then `h` lies above its tangent hyperplane at `x₀`: `h x₀ + ℓ (x - x₀) ≤ h x`. -/
lemma convex_subgradient_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {ℓ : E →L[ℝ] ℝ} {x₀ : E}
    (hh : ConvexOn ℝ Set.univ h) (hderiv : HasFDerivAt h ℓ x₀) (x : E) :
    h x₀ + ℓ (x - x₀) ≤ h x := by
  have hline : HasDerivAt (fun t : ℝ => h (x₀ + t • (x - x₀))) (ℓ (x - x₀)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x₀ + t • (x - x₀)) (x - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
    have h2 : HasFDerivAt h ℓ (x₀ + (0 : ℝ) • (x - x₀)) := by simpa using hderiv
    exact h2.comp_hasDerivAt 0 h1
  have htend : Tendsto (fun t : ℝ => t⁻¹ * (h (x₀ + t • (x - x₀)) - h x₀)) (𝓝[>] 0)
      (𝓝 (ℓ (x - x₀))) := by
    have := hline.tendsto_slope_zero_right
    simpa [slope_def_field, smul_eq_mul, zero_smul, add_zero, div_eq_inv_mul] using this
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (h (x₀ + t • (x - x₀)) - h x₀) ≤ h x - h x₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hh.2 (mem_univ x₀) (mem_univ x) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have heq : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq] at hconv
    rw [← div_eq_inv_mul, div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hconv
    linarith
  have hlim := le_of_tendsto htend hle
  linarith

/-- For a convex function `h` differentiable at `x₀` with derivative `ℓ`, the remainder
`x ↦ h x - h x₀ - ℓ (x - x₀)` is locally `ε`-Lipschitz on a ball around `x₀`. -/
lemma convex_lipschitz_error_near_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {ℓ : E →L[ℝ] ℝ} {x₀ : E}
    (hh : ConvexOn ℝ Set.univ h) (hderiv : HasFDerivAt h ℓ x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ,
      |h x - h y - ℓ (x - y)| ≤ ε * ‖x - y‖ := by
  let g : E → ℝ := fun z => h z - h x₀ - ℓ (z - x₀)
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => by
    have := convex_subgradient_of_hasFDerivAt hh hderiv z
    dsimp [g]; linarith
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hconv := hh.2 (mem_univ x) (mem_univ y) ha hb hab
    have hlin : ℓ (a • x + b • y - x₀) = a * ℓ (x - x₀) + b * ℓ (y - x₀) := by
      have hx : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hconst : (a + b) * h x₀ = h x₀ := by rw [hab, one_mul]
    simp only [g, smul_eq_mul] at hconv ⊢
    rw [hlin]
    linarith
  have hg_o : (fun z => g z) =o[𝓝 x₀] (fun z => z - x₀) := by
    simpa [g, sub_sub] using hderiv.isLittleO
  have hsmall := hg_o.bound (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hsmall
  obtain ⟨r, hr_pos, hr⟩ := hsmall
  refine ⟨r / 2, half_pos hr_pos, fun x hx y hy => ?_⟩
  have hg_le : ∀ z ∈ ball x₀ r, g z ≤ ε * (r / 2) := by
    intro z hz
    have h1 := hr hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg z)] at h1
    have h2 : ‖z - x₀‖ < r := by simpa [dist_eq_norm] using hz
    nlinarith
  have hstep : ∀ u ∈ ball x₀ (r / 2), ∀ v ∈ ball x₀ (r / 2), g v - g u ≤ ε * ‖v - u‖ := by
    intro u hu v hv
    by_cases huv : v = u
    · subst huv; simp
    set d : ℝ := ‖v - u‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    set δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr_pos
    set z : E := v + (δ / d) • (v - u)
    have hz_ball : z ∈ ball x₀ r := by
      rw [mem_ball, dist_eq_norm] at hv ⊢
      calc ‖z - x₀‖ = ‖(v - x₀) + (δ / d) • (v - u)‖ := by
            congr 1; simp only [z]; abel
        _ ≤ ‖v - x₀‖ + ‖(δ / d) • (v - u)‖ := norm_add_le _ _
        _ = ‖v - x₀‖ + (δ / d) * d := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hd)]
        _ = ‖v - x₀‖ + δ := by rw [div_mul_cancel₀ _ hd.ne']
        _ < δ + δ := by linarith
        _ = r := add_halves r
    have hgz : g z ≤ ε * δ := hg_le z hz_ball
    set t : ℝ := d / (δ + d)
    have hdenom : 0 < δ + d := add_pos hδ hd
    have ht_nonneg : 0 ≤ t := (div_pos hd hdenom).le
    have h1mt : 1 - t = δ / (δ + d) := by
      simp only [t]; field_simp [hdenom.ne']; ring
    have h1mt_nonneg : 0 ≤ 1 - t := by rw [h1mt]; exact (div_pos hδ hdenom).le
    have hcomb : (1 - t) • u + t • z = v := by
      rw [h1mt]
      have hz_eq : t • z = (d / (δ + d)) • v + (δ / (δ + d)) • (v - u) := by
        simp only [t, z, smul_add, smul_smul]
        congr 2
        field_simp [hdenom.ne', hd.ne']
      rw [hz_eq, smul_sub]
      have hsum : (δ / (δ + d)) • u + ((d / (δ + d)) • v + ((δ / (δ + d)) • v - (δ / (δ + d)) • u))
          = (d / (δ + d) + δ / (δ + d)) • v := by
        rw [add_smul]; abel
      rw [hsum]
      have h1 : d / (δ + d) + δ / (δ + d) = 1 := by field_simp [hdenom.ne']; ring
      rw [h1, one_smul]
    have hconv := hg_conv.2 (mem_univ u) (mem_univ z) h1mt_nonneg ht_nonneg (sub_add_cancel 1 t)
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hgu : 0 ≤ g u := hg_nonneg u
    have hmul : t * (ε * δ) ≤ ε * d := by
      simp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
      have h1 : 0 ≤ ε * d * d := by positivity
      linarith
    nlinarith
  have h1 := hstep y hy x hx
  have h2 := hstep x hx y hy
  have hgx : g x - g y = h x - h y - ℓ (x - y) := by
    simp only [g, map_sub]; ring
  rw [← hgx, abs_le]
  constructor
  · rw [norm_sub_rev] at h2; linarith
  · linarith

/-- Pointwise convergence of uniformly Lipschitz convex functions implies convergence of their
Fréchet derivatives at any point where all functions are differentiable. -/
lemma tendsto_fderiv_of_convex_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {h_seq : ℕ → E → ℝ} {h : E → ℝ} {M : ℝ≥0} {x₀ : E}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h_seq i))
    (hlip : ∀ i, LipschitzWith M (h_seq i))
    (htend : ∀ x, Tendsto (fun i => h_seq i x) atTop (𝓝 (h x)))
    (hdiff : DifferentiableAt ℝ h x₀)
    (hdiff_seq : ∀ i, DifferentiableAt ℝ (h_seq i) x₀) :
    Tendsto (fun i => fderiv ℝ (h_seq i) x₀) atTop (𝓝 (fderiv ℝ h x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ℓ : E →L[ℝ] ℝ := fderiv ℝ h x₀
  have hderiv : HasFDerivAt h ℓ x₀ := hdiff.hasFDerivAt
  have ho := hderiv.isLittleO.bound (by positivity : 0 < ε / 5)
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := ho
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have h_err : ∀ u : E, ‖u‖ = r → |h (x₀ + u) - h x₀ - ℓ u| ≤ (ε / 5) * r := by
    intro u hu
    have hmem : x₀ + u ∈ ball x₀ r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hu]
      dsimp [r]; linarith
    have h1 := hr₀ hmem
    simpa [Real.norm_eq_abs, add_sub_cancel_left, hu] using h1
  -- Compactness of sphere of radius r
  have hcomp : IsCompact (sphere (0 : E) r) := isCompact_sphere 0 r
  set η : ℝ := (ε / 5) * r / (2 * (M : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨S, hS_cov⟩ := hcomp.elim_nhds_subcover (fun u => ball u η)
    (fun u _ => ball_mem_nhds u hη_pos)
  -- Uniform convergence on the finite set {0} ∪ S
  have h_fin : ∀ᶠ i in atTop,
      |h_seq i x₀ - h x₀| < (ε / 5) * r ∧
      ∀ u ∈ S, |h_seq i (x₀ + u) - h (x₀ + u)| < (ε / 5) * r := by
    have h0 : ∀ᶠ i in atTop, |h_seq i x₀ - h x₀| < (ε / 5) * r := by
      have := Metric.tendsto_atTop.mp (htend x₀) ((ε / 5) * r) (by positivity)
      obtain ⟨N, hN⟩ := this
      exact eventually_atTop.mpr ⟨N, fun i hi => by simpa [Real.dist_eq] using hN i hi⟩
    have hS : ∀ᶠ i in atTop, ∀ u ∈ S, |h_seq i (x₀ + u) - h (x₀ + u)| < (ε / 5) * r := by
      rw [eventually_all_finset]
      intro u _
      have := Metric.tendsto_atTop.mp (htend (x₀ + u)) ((ε / 5) * r) (by positivity)
      obtain ⟨N, hN⟩ := this
      exact eventually_atTop.mpr ⟨N, fun i hi => by simpa [Real.dist_eq] using hN i hi⟩
    exact h0.and hS
  have hh_lip : LipschitzWith M h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : Tendsto (fun i => dist (h_seq i x) (h_seq i y)) atTop (𝓝 (dist (h x) (h y))) :=
      (htend x).dist (htend y)
    exact le_of_tendsto' h1 fun i => (hlip i).dist_le_mul x y
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_fin
  refine ⟨N, fun i hi => ?_⟩
  rw [dist_eq_norm]
  set ℓi : E →L[ℝ] ℝ := fderiv ℝ (h_seq i) x₀
  have hstep : ∀ u : E, ‖u‖ = r → (ℓi - ℓ) u ≤ (4 * ε / 5) * r := by
    intro u hu
    have hu_sph : u ∈ sphere (0 : E) r := by simpa [mem_sphere_zero_iff_norm] using hu
    obtain ⟨v, hvS, huv⟩ := mem_iUnion₂.mp (hS_cov.2 hu_sph)
    have huv_norm : ‖u - v‖ < η := by simpa [mem_ball, dist_eq_norm] using huv
    have hsubg : h_seq i x₀ + ℓi u ≤ h_seq i (x₀ + u) := by
      simpa [add_sub_cancel_left] using
        convex_subgradient_of_hasFDerivAt (hconv i) (hdiff_seq i).hasFDerivAt (x₀ + u)
    have hlip_i : |h_seq i (x₀ + u) - h_seq i (x₀ + v)| ≤ M * η := by
      calc |h_seq i (x₀ + u) - h_seq i (x₀ + v)|
          = dist (h_seq i (x₀ + u)) (h_seq i (x₀ + v)) := (Real.dist_eq _ _).symm
        _ ≤ M * dist (x₀ + u) (x₀ + v) := (hlip i).dist_le_mul _ _
        _ = M * ‖u - v‖ := by rw [dist_eq_norm, add_sub_add_left_eq_sub]
        _ ≤ M * η := mul_le_mul_of_nonneg_left huv_norm.le M.coe_nonneg
    have hlip_h : |h (x₀ + u) - h (x₀ + v)| ≤ M * η := by
      calc |h (x₀ + u) - h (x₀ + v)|
          = dist (h (x₀ + u)) (h (x₀ + v)) := (Real.dist_eq _ _).symm
        _ ≤ M * dist (x₀ + u) (x₀ + v) := hh_lip.dist_le_mul _ _
        _ = M * ‖u - v‖ := by rw [dist_eq_norm, add_sub_add_left_eq_sub]
        _ ≤ M * η := mul_le_mul_of_nonneg_left huv_norm.le M.coe_nonneg
    have h2M : 2 * (M : ℝ) * η ≤ (ε / 5) * r := by
      simp only [η]
      have hpos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
      have hle1 : 2 * (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hpos]; linarith
      calc 2 * (M : ℝ) * ((ε / 5) * r / (2 * (M : ℝ) + 1))
          = (2 * (M : ℝ) / (2 * (M : ℝ) + 1)) * ((ε / 5) * r) := by ring
        _ ≤ 1 * ((ε / 5) * r) := mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = (ε / 5) * r := one_mul _
    have hNi0 := (hN i hi).1
    have hNiv := (hN i hi).2 v hvS
    have herr_u := h_err u hu
    rw [abs_le] at hlip_i hlip_h herr_u
    rw [abs_lt] at hNi0 hNiv
    change ℓi u - ℓ u ≤ (4 * ε / 5) * r
    linarith
  have hnorm_le : ‖ℓi - ℓ‖ ≤ 4 * ε / 5 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set u : E := (r / ‖w‖) • w
    have hu_norm : ‖u‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hw_pos),
        div_mul_cancel₀ _ hw_pos.ne']
    have hpos_u := hstep u hu_norm
    have hneg_u := hstep (-u) (by rw [norm_neg, hu_norm])
    rw [map_neg] at hneg_u
    have habs : |(ℓi - ℓ) u| ≤ (4 * ε / 5) * r := abs_le.mpr ⟨by linarith, hpos_u⟩
    have hscale : (ℓi - ℓ) u = (r / ‖w‖) * (ℓi - ℓ) w := by
      simp [u, map_smul, smul_eq_mul]
    rw [hscale, abs_mul, abs_of_pos (div_pos hr_pos hw_pos)] at habs
    rw [Real.norm_eq_abs]
    have h1 : |(ℓi - ℓ) w| ≤ (4 * ε / 5) * ‖w‖ := by
      have := mul_le_mul_of_nonneg_left habs (div_pos hw_pos hr_pos).le
      calc |(ℓi - ℓ) w|
          = (‖w‖ / r) * (r / ‖w‖ * |(ℓi - ℓ) w|) := by
              field_simp [hr_pos.ne', hw_pos.ne']
        _ ≤ (‖w‖ / r) * ((4 * ε / 5) * r) := this
        _ = (4 * ε / 5) * ‖w‖ := by field_simp [hr_pos.ne']
    exact h1
  linarith

/-! ### Section 2: Area formula for convex Lipschitz graphs -/

section AreaFormula

/-- The linear graph map `y ↦ (y, ℓ y)` into `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
noncomputable def linearGraphMap {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun y := WithLp.toLp 2 (y, ℓ y)
  map_add' x y := by
    apply (WithLp.ofLp_injective 2)
    exact Prod.ext rfl (map_add ℓ x y)
  map_smul' c x := by
    apply (WithLp.ofLp_injective 2)
    exact Prod.ext rfl (map_smul ℓ c x)

/-- Linear map `y ↦ (y, ℓ y)` into the Euclidean product `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`
scales `d`-dimensional Hausdorff measure by `√(1 + ‖ℓ‖^2)`. -/
lemma hausdorffMeasure_linear_graph_image {d : ℕ} (hd : 1 ≤ d)
    (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (linearGraphMap ℓ '' S) =
      ENNReal.ofReal √(1 + ‖ℓ‖ ^ 2) * (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) S := by
  let A := linearGraphMap ℓ
  let v : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ℓ
  have hv_inner : ∀ y : EuclideanSpace ℝ (Fin d), ℓ y = ⟪v, y⟫ := fun y => by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => f y)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply ℓ)
    exact this.symm
  have hv_norm : ‖v‖ = ‖ℓ‖ := by simp [v]
  have hA_norm_sq : ∀ y : EuclideanSpace ℝ (Fin d), ‖A y‖ ^ 2 = ‖y‖ ^ 2 + (ℓ y) ^ 2 := by
    intro y
    change ‖WithLp.toLp 2 (y, ℓ y)‖ ^ 2 = ‖y‖ ^ 2 + (ℓ y) ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  by_cases hv0 : v = 0
  · have hℓ0 : ℓ = 0 := by
      ext y; rw [hv_inner, hv0, inner_zero_left, zero_apply]
    have hA_iso : Isometry A := by
      refine AddMonoidHomClass.isometry_of_norm A fun y => ?_
      have hsq : ‖A y‖ ^ 2 = ‖y‖ ^ 2 := by rw [hA_norm_sq, hℓ0]; simp
      nlinarith [norm_nonneg (A y), norm_nonneg y]
    rw [hA_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d)), hℓ0]
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    let s : ℝ := √(1 + ‖v‖ ^ 2)
    have hs_pos : 0 < s := by positivity
    have hs_sq : s ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
    let B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id + (s - 1) • (innerSL ℝ u).toLinearMap.smulRight u
    let Binv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id + (s⁻¹ - 1) • (innerSL ℝ u).toLinearMap.smulRight u
    have hB_apply : ∀ y, B y = y + ((s - 1) * ⟪u, y⟫) • u := fun y => by
      simp [B, mul_smul]
    have hBinv_apply : ∀ y, Binv y = y + ((s⁻¹ - 1) * ⟪u, y⟫) • u := fun y => by
      simp [Binv, mul_smul]
    have huu : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hB_Binv : ∀ y, B (Binv y) = y := fun y => by
      rw [hB_apply, hBinv_apply, inner_add_right, inner_smul_right, huu, mul_one]
      have hcoef : (s⁻¹ - 1) * ⟪u, y⟫ + (s - 1) * (⟪u, y⟫ + (s⁻¹ - 1) * ⟪u, y⟫) = 0 := by
        have : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
        linear_combination ⟪u, y⟫ * this
      rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
    have hBinv_B : ∀ y, Binv (B y) = y := fun y => by
      rw [hBinv_apply, hB_apply, inner_add_right, inner_smul_right, huu, mul_one]
      have hcoef : (s - 1) * ⟪u, y⟫ + (s⁻¹ - 1) * (⟪u, y⟫ + (s - 1) * ⟪u, y⟫) = 0 := by
        have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
        linear_combination ⟪u, y⟫ * this
      rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
    have hB_norm_sq : ∀ y, ‖B y‖ ^ 2 = ‖A y‖ ^ 2 := fun y => by
      rw [hB_apply, norm_add_sq_real, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right, hA_norm_sq, hv_inner]
      have hcomm : ⟪y, u⟫ = ⟪u, y⟫ := real_inner_comm u y
      have hvy : ⟪v, y⟫ = ‖v‖ * ⟪u, y⟫ := by
        have hv_eq : v = ‖v‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
        conv_lhs => rw [hv_eq]
        rw [inner_smul_left]
        simp
      rw [hcomm, hvy]
      linear_combination ⟪u, y⟫ ^ 2 * hs_sq
    let U : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := A.comp Binv
    have hU_iso : Isometry U := by
      refine AddMonoidHomClass.isometry_of_norm U fun y => ?_
      have h1 : ‖U y‖ ^ 2 = ‖y‖ ^ 2 := by
        change ‖A (Binv y)‖ ^ 2 = ‖y‖ ^ 2
        rw [← hB_norm_sq (Binv y), hB_Binv y]
      nlinarith [norm_nonneg (U y), norm_nonneg y]
    have hA_eq : (A : EuclideanSpace ℝ (Fin d) → WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) = U ∘ B := by
      ext y; simp [U, hBinv_B y]
    have hdetB : B.det = s := by
      have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
      let j0 : Fin d := ⟨0, by omega⟩
      have hu_set : Orthonormal ℝ (({j0} : Set (Fin d)).domRestrict (fun _ : Fin d => u)) := by
        rw [orthonormal_iff_ite]
        intro ⟨i, hi⟩ ⟨j, hj⟩
        have hi' : i = j0 := mem_singleton_iff.mp hi
        have hj' : j = j0 := mem_singleton_iff.mp hj
        have hij : (⟨i, hi⟩ : ({j0} : Set (Fin d))) = ⟨j, hj⟩ :=
          Subtype.ext (hi'.trans hj'.symm)
        rw [hij, if_pos rfl]
        exact huu
      obtain ⟨b, hb_mem⟩ := hu_set.exists_orthonormalBasis_extension_of_card_eq hcard
      have hj0 : b j0 = u := hb_mem j0 (mem_singleton j0)
      rw [← LinearMap.det_toMatrix b.toBasis B]
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis B =
          Matrix.diagonal (fun j : Fin d => if j = j0 then s else 1) := by
        ext i j
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
        simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        rw [hB_apply, inner_add_right, inner_smul_right, ← hj0]
        by_cases hi : i = j
        · subst hi
          rw [if_pos rfl]
          have h1 : ⟪b i, b i⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
          by_cases hj : i = j0
          · subst hj; simp
          · have h2 : ⟪b j0, b i⟫ = 0 := b.orthonormal.2 (Ne.symm hj)
            simp [hj, h2]
        · rw [if_neg hi]
          have h3 : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hi
          by_cases hj : j = j0
          · subst hj
            simp [h3]
          · have h2 : ⟪b j0, b j⟫ = 0 := b.orthonormal.2 (Ne.symm hj)
            simp [h2, h3]
      rw [hmat, Matrix.det_diagonal]
      rw [Finset.prod_ite_eq' Finset.univ j0]
      simp
    have hμ_haar : IsAddHaarMeasure (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) := by
      have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
      rw [← hfr]
      infer_instance
    change (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (A '' S) = _
    rw [hA_eq, Set.image_comp, hU_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d)),
      Measure.addHaar_image_linearMap (μ := (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))) B S,
      hdetB, abs_of_pos hs_pos]
    dsimp only [s]
    rw [hv_norm]

/-- Measure-theoretic area formula for a convex Lipschitz graph `G(x) = (x, h x)` on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), together with a.e. strong measurability of the Jacobian
factor `x ↦ √(1 + ‖fderiv ℝ h x‖ ^ 2)`. -/
theorem convex_graph_area_and_meas {d : ℕ} (hd : 1 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ≥0}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_lip : LipschitzWith M h) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => √(1 + ‖fderiv ℝ h x‖ ^ 2))
        (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) ∧
    ∀ {f : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}, Continuous f →
      ∫ z in Set.range (fun x : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (x, h x)),
        f z ∂(μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          √(1 + ‖fderiv ℝ h x‖ ^ 2) * f (WithLp.toLp 2 (x, h x))
          ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) := by
  let G : EuclideanSpace ℝ (Fin d) → WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
    fun x => WithLp.toLp 2 (x, h x)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μH[(d : ℝ)]
  have hμ_haar : IsAddHaarMeasure μ := by
    have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
    dsimp only [μ]; rw [← hfr]; infer_instance
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun z => (WithLp.ofLp z).1
  have hπ₁_lip : LipschitzWith 1 π₁ := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simp only [NNReal.coe_one, one_mul]
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ‖π₁ z - π₁ w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      have h1 : ‖z - w‖ ^ 2 = ‖(WithLp.ofLp (z - w)).1‖ ^ 2 + ‖(WithLp.ofLp (z - w)).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (z - w)
      have h2 : (WithLp.ofLp (z - w)).1 = π₁ z - π₁ w := rfl
      rw [h1, h2]
      linarith [sq_nonneg ‖(WithLp.ofLp (z - w)).2‖]
    nlinarith [norm_nonneg (π₁ z - π₁ w), norm_nonneg (z - w)]
  have hG_lip_val : ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖G x - G y‖ ≤ √(1 + (M : ℝ) ^ 2) * ‖x - y‖ := by
    intro x y
    have h1 : ‖G x - G y‖ ^ 2 = ‖x - y‖ ^ 2 + (h x - h y) ^ 2 := by
      have h0 := WithLp.prod_norm_sq_eq_of_L2 (G x - G y)
      have hfst : WithLp.fst (G x - G y) = x - y := rfl
      have hsnd : WithLp.snd (G x - G y) = h x - h y := rfl
      rw [hfst, hsnd, Real.norm_eq_abs, sq_abs] at h0
      exact h0
    have h2 : |h x - h y| ≤ M * ‖x - y‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hh_lip.dist_le_mul x y
    have h3 : (h x - h y) ^ 2 ≤ (M : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
      have : |h x - h y| ^ 2 ≤ (M * ‖x - y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs, mul_pow] at this; exact this
    have hsq : ‖G x - G y‖ ^ 2 ≤ (√(1 + (M : ℝ) ^ 2) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hrhs_nn : 0 ≤ √(1 + (M : ℝ) ^ 2) * ‖x - y‖ := by positivity
    nlinarith [norm_nonneg (G x - G y), hrhs_nn]
  let C_G : ℝ≥0 := ⟨√(1 + (M : ℝ) ^ 2), Real.sqrt_nonneg _⟩
  have hG_lip : LipschitzWith C_G G :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hG_lip_val x y
  have hG_meas : Measurable G := hG_lip.continuous.measurable
  have hπ₁_meas : Measurable π₁ := hπ₁_lip.continuous.measurable
  have hπ₁G : ∀ x, π₁ (G x) = x := fun _ => rfl
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    Measure.map π₁
      ((μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))).restrict (Set.range G))
  have hν_apply : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      ν S = (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (G '' S) := by
    intro S hS
    rw [Measure.map_apply hπ₁_meas hS, Measure.restrict_apply (hπ₁_meas hS)]
    congr 1
    ext z
    constructor
    · rintro ⟨hzS, x, rfl⟩
      exact ⟨x, hzS, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨hxS, x, rfl⟩
  have hν_le : ν ≤ ((C_G : ℝ≥0∞) ^ (d : ℝ)) • μ := by
    intro S
    rw [Measure.smul_apply, smul_eq_mul]
    calc ν S ≤ ν (toMeasurable μ S) := measure_mono (subset_toMeasurable μ S)
      _ = (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
            (G '' toMeasurable μ S) :=
          hν_apply _ (measurableSet_toMeasurable μ S)
      _ ≤ (C_G : ℝ≥0∞) ^ (d : ℝ) * μ (toMeasurable μ S) :=
          hG_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) _
      _ = (C_G : ℝ≥0∞) ^ (d : ℝ) * μ S := by rw [measure_toMeasurable]
  have hν_ac : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
    have h := hν_le S
    rw [Measure.smul_apply, smul_eq_mul, hS, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  have hν_locfin : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hxU, hU_open, hμU⟩ := Measure.exists_isOpen_measure_lt_top μ x
    refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
    calc ν U ≤ ((C_G : ℝ≥0∞) ^ (d : ℝ) • μ) U := hν_le U
      _ = (C_G : ℝ≥0∞) ^ (d : ℝ) * μ U := by simp
      _ < ⊤ := ENNReal.mul_lt_top (by simp) hμU
  have hmap_G : Measure.map G ν =
      (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))).restrict (Set.range G) := by
    ext T hT
    rw [Measure.map_apply hG_meas hT, hν_apply _ (hG_meas hT), Measure.restrict_apply hT]
    congr 1
    exact Set.image_preimage_eq_inter_range
  have hball_tendsto : ∀ x₀ : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ h x₀ →
      Tendsto (fun r => ν (closedBall x₀ r) / μ (closedBall x₀ r)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal √(1 + ‖fderiv ℝ h x₀‖ ^ 2))) := by
    intro x₀ hdiff
    set ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ h x₀
    have hderiv : HasFDerivAt h ℓ x₀ := hdiff.hasFDerivAt
    let A := linearGraphMap ℓ
    let T : EuclideanSpace ℝ (Fin d) → WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
      fun x => G x₀ + A (x - x₀)
    have hT_eq : ∀ x, T x = WithLp.toLp 2 (x, h x₀ + ℓ (x - x₀)) := fun x => by
      apply (WithLp.ofLp_injective 2)
      exact Prod.ext (by change x₀ + (x - x₀) = x; abel) rfl
    have hT_meas : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (T '' S) =
          ENNReal.ofReal √(1 + ‖ℓ‖ ^ 2) * μ S := by
      intro S
      have hT_comp : T '' S = (IsometryEquiv.addLeft (G x₀ - A x₀)) '' (A '' S) := by
        rw [← Set.image_comp]
        congr 1; ext x
        change G x₀ + A (x - x₀) = (G x₀ - A x₀) + A x
        rw [map_sub]
        abel
      rw [hT_comp, (IsometryEquiv.addLeft (G x₀ - A x₀)).hausdorffMeasure_image]
      exact hausdorffMeasure_linear_graph_image hd ℓ S
    set L : ℝ := √(1 + ‖ℓ‖ ^ 2)
    have hL_pos : 0 < L := by positivity
    have hsqueeze : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
        ENNReal.ofReal ((1 + ε) ^ (- (d : ℤ)) * L) ≤ ν (closedBall x₀ r) / μ (closedBall x₀ r) ∧
        ν (closedBall x₀ r) / μ (closedBall x₀ r) ≤ ENNReal.ofReal ((1 + ε) ^ d * L) := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := convex_lipschitz_error_near_diff hh_conv hderiv hε
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
      have hr_pos : 0 < r := hr.1
      have hcb_sub : closedBall x₀ r ⊆ ball x₀ δ := closedBall_subset_ball hr.2
      have hμ_pos : 0 < μ (closedBall x₀ r) :=
        IsOpen.measure_pos μ isOpen_ball ⟨x₀, mem_ball_self hr_pos⟩ |>.trans_le
          (measure_mono ball_subset_closedBall)
      have hμ_lt_top : μ (closedBall x₀ r) < ⊤ :=
        (isCompact_closedBall x₀ r).measure_lt_top
      have hμ_ne_zero : μ (closedBall x₀ r) ≠ 0 := hμ_pos.ne'
      have hμ_ne_top : μ (closedBall x₀ r) ≠ ⊤ := hμ_lt_top.ne
      have hdiff_bound : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
          ‖(G x - G y) - (T x - T y)‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        have h1 : (G x - G y) - (T x - T y) = WithLp.toLp 2 (0, h x - h y - ℓ (x - y)) := by
          rw [hT_eq x, hT_eq y]
          apply (WithLp.ofLp_injective 2)
          refine Prod.ext ?_ ?_
          · change (x - y) - (x - y) = 0; abel
          · change (h x - h y) - ((h x₀ + ℓ (x - x₀)) - (h x₀ + ℓ (y - x₀))) =
              h x - h y - ℓ (x - y)
            have hlin : ℓ (x - x₀) - ℓ (y - x₀) = ℓ (x - y) := by
              rw [← map_sub]; congr 1; abel
            linarith
        rw [h1]
        have hnorm : ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)),
            h x - h y - ℓ (x - y)) : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))‖ =
            |h x - h y - ℓ (x - y)| := by
          have hsq : ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)),
              h x - h y - ℓ (x - y)) : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))‖ ^ 2 =
              ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ‖h x - h y - ℓ (x - y)‖ ^ 2 :=
            WithLp.prod_norm_sq_eq_of_L2 _
          rw [norm_zero, zero_pow (by norm_num), zero_add, Real.norm_eq_abs] at hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)),
              h x - h y - ℓ (x - y)) : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)),
            abs_nonneg (h x - h y - ℓ (x - y))]
        rw [hnorm]
        exact hδ x (hcb_sub hx) y (hcb_sub hy)
      have hnorm_G_le_T : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
          ‖G x - G y‖ ≤ (1 + ε) * ‖T x - T y‖ := by
        intro x hx y hy
        have hxy : ‖x - y‖ ≤ ‖T x - T y‖ := by
          have := hπ₁_lip.dist_le_mul (T x) (T y)
          simpa [dist_eq_norm, π₁, hT_eq] using this
        calc ‖G x - G y‖ = ‖(T x - T y) + ((G x - G y) - (T x - T y))‖ := by congr 1; abel
          _ ≤ ‖T x - T y‖ + ‖(G x - G y) - (T x - T y)‖ := norm_add_le _ _
          _ ≤ ‖T x - T y‖ + ε * ‖x - y‖ := by linarith [hdiff_bound x hx y hy]
          _ ≤ ‖T x - T y‖ + ε * ‖T x - T y‖ := by nlinarith
          _ = (1 + ε) * ‖T x - T y‖ := by ring
      have hnorm_T_le_G : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
          ‖T x - T y‖ ≤ (1 + ε) * ‖G x - G y‖ := by
        intro x hx y hy
        have hxy : ‖x - y‖ ≤ ‖G x - G y‖ := by
          have := hπ₁_lip.dist_le_mul (G x) (G y)
          simpa [dist_eq_norm, π₁, G] using this
        calc ‖T x - T y‖ = ‖(G x - G y) - ((G x - G y) - (T x - T y))‖ := by congr 1; abel
          _ ≤ ‖G x - G y‖ + ‖(G x - G y) - (T x - T y)‖ := norm_sub_le _ _
          _ ≤ ‖G x - G y‖ + ε * ‖x - y‖ := by linarith [hdiff_bound x hx y hy]
          _ ≤ ‖G x - G y‖ + ε * ‖G x - G y‖ := by nlinarith
          _ = (1 + ε) * ‖G x - G y‖ := by ring
      let K_eps : ℝ≥0 := ⟨1 + ε, by positivity⟩
      have hGT_lip : LipschitzOnWith K_eps (G ∘ π₁) (T '' closedBall x₀ r) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [edist_dist, edist_dist]
        have hπx : π₁ (T x) = x := by simp [π₁, hT_eq]
        have hπy : π₁ (T y) = y := by simp [π₁, hT_eq]
        simp only [Function.comp_apply, hπx, hπy]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [dist_eq_norm, dist_eq_norm]
          exact hnorm_G_le_T x hx y hy)
      have hTG_lip : LipschitzOnWith K_eps (T ∘ π₁) (G '' closedBall x₀ r) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [edist_dist, edist_dist]
        simp only [Function.comp_apply, hπ₁G]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [dist_eq_norm, dist_eq_norm]
          exact hnorm_T_le_G x hx y hy)
      have hG_img : (G ∘ π₁) '' (T '' closedBall x₀ r) = G '' closedBall x₀ r := by
        rw [← Set.image_comp]; congr 1; ext x; simp [π₁, hT_eq]
      have hT_img : (T ∘ π₁) '' (G '' closedBall x₀ r) = T '' closedBall x₀ r := by
        rw [← Set.image_comp]; congr 1
      have hupper : ν (closedBall x₀ r) ≤
          (K_eps : ℝ≥0∞) ^ d * (ENNReal.ofReal L * μ (closedBall x₀ r)) := by
        rw [hν_apply _ isClosed_closedBall.measurableSet, ← hG_img]
        calc (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
              ((G ∘ π₁) '' (T '' closedBall x₀ r))
            ≤ (K_eps : ℝ≥0∞) ^ (d : ℝ) *
              (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
                (T '' closedBall x₀ r) :=
              hGT_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d)
          _ = (K_eps : ℝ≥0∞) ^ d * (ENNReal.ofReal L * μ (closedBall x₀ r)) := by
              rw [ENNReal.rpow_natCast, hT_meas]
      have hlower : ENNReal.ofReal L * μ (closedBall x₀ r) ≤
          (K_eps : ℝ≥0∞) ^ d * ν (closedBall x₀ r) := by
        rw [hν_apply _ isClosed_closedBall.measurableSet, ← hT_meas, ← hT_img]
        simpa [ENNReal.rpow_natCast] using hTG_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d)
      have hK_pow : (K_eps : ℝ≥0∞) ^ d = ENNReal.ofReal ((1 + ε) ^ d) := by
        rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal]
        rfl
      constructor
      · rw [ENNReal.le_div_iff_mul_le (Or.inl hμ_ne_zero) (Or.inl hμ_ne_top)]
        rw [hK_pow] at hlower
        have h1pe_pos : (0 : ℝ) < (1 + ε) ^ d := by positivity
        have h_eq : ENNReal.ofReal ((1 + ε) ^ (-(d : ℤ)) * L) * μ (closedBall x₀ r) =
            (ENNReal.ofReal ((1 + ε) ^ d))⁻¹ * (ENNReal.ofReal L * μ (closedBall x₀ r)) := by
          rw [zpow_neg, zpow_natCast, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos h1pe_pos, mul_assoc]
        rw [h_eq]
        calc (ENNReal.ofReal ((1 + ε) ^ d))⁻¹ * (ENNReal.ofReal L * μ (closedBall x₀ r))
            ≤ (ENNReal.ofReal ((1 + ε) ^ d))⁻¹ *
                (ENNReal.ofReal ((1 + ε) ^ d) * ν (closedBall x₀ r)) := by gcongr
          _ = ν (closedBall x₀ r) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1pe_pos).ne'
                ENNReal.ofReal_ne_top, one_mul]
      · rw [ENNReal.div_le_iff_le_mul (Or.inl hμ_ne_zero) (Or.inl hμ_ne_top)]
        rw [hK_pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hupper
        exact hupper
    rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
    intro η hη
    by_cases hη_top : η = ⊤
    · subst hη_top
      exact Eventually.of_forall fun r => ⟨by simp, by simp⟩
    have hη_real : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have ht1 : Tendsto (fun ε : ℝ => (1 + ε) ^ d * L) (𝓝[>] 0) (𝓝 L) := by
      have hcont : Continuous (fun ε : ℝ => (1 + ε) ^ d * L) := by fun_prop
      have := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have ht2 : Tendsto (fun ε : ℝ => (1 + ε) ^ (-(d : ℤ)) * L) (𝓝[>] 0) (𝓝 L) := by
      have hne : (1 + (0 : ℝ)) ≠ 0 := by norm_num
      have : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (-(d : ℤ)) * L) 0 :=
        ((continuousAt_const.add continuousAt_id).zpow₀ _ (Or.inl hne)).mul continuousAt_const
      simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + ε) ^ d * L < L + η.toReal :=
      (tendsto_order.mp ht1).2 _ (by linarith)
    have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L - η.toReal < (1 + ε) ^ (-(d : ℤ)) * L :=
      (tendsto_order.mp ht2).1 _ (by linarith)
    have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε_pos, hε1, hε2⟩ := (hpos_ev.and (hev1.and hev2)).exists
    filter_upwards [hsqueeze ε hε_pos] with r ⟨hlo, hhi⟩
    constructor
    · calc ENNReal.ofReal L - η
          = ENNReal.ofReal (L - η.toReal) := by
              rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hη_top]
        _ ≤ ENNReal.ofReal ((1 + ε) ^ (-(d : ℤ)) * L) := ENNReal.ofReal_le_ofReal hε2.le
        _ ≤ ν (closedBall x₀ r) / μ (closedBall x₀ r) := hlo
    · calc ν (closedBall x₀ r) / μ (closedBall x₀ r)
          ≤ ENNReal.ofReal ((1 + ε) ^ d * L) := hhi
        _ ≤ ENNReal.ofReal (L + η.toReal) := ENNReal.ofReal_le_ofReal hε1.le
        _ = ENNReal.ofReal L + η := by
            rw [ENNReal.ofReal_add hL_pos.le ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hη_top]
  have hrn : ∀ᵐ x ∂μ, ν.rnDeriv μ x = ENNReal.ofReal √(1 + ‖fderiv ℝ h x‖ ^ 2) := by
    filter_upwards [hh_lip.ae_differentiableAt (μ := μ),
      Besicovitch.ae_tendsto_rnDeriv ν μ] with x hdiff hbes
    exact tendsto_nhds_unique hbes (hball_tendsto x hdiff)
  have hrn_lt_top : ∀ᵐ x ∂μ, ν.rnDeriv μ x < ⊤ := by
    filter_upwards [hrn] with x hx
    rw [hx]; exact ENNReal.ofReal_lt_top
  refine ⟨?_, fun {f} hf_cont => ?_⟩
  · have hm : AEStronglyMeasurable (fun x => (ν.rnDeriv μ x).toReal) μ :=
      (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aestronglyMeasurable
    refine hm.congr ?_
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  · calc ∫ z in Set.range G, f z
            ∂(μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
        = ∫ z, f z ∂(Measure.map G ν) := by rw [hmap_G]
      _ = ∫ x, f (G x) ∂ν :=
          integral_map hG_meas.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ x, f (G x) ∂(μ.withDensity (ν.rnDeriv μ)) := by
          rw [Measure.withDensity_rnDeriv_eq ν μ hν_ac]
      _ = ∫ x, (ν.rnDeriv μ x).toReal • f (G x) ∂μ :=
          integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν μ) hrn_lt_top _
      _ = ∫ x, √(1 + ‖fderiv ℝ h x‖ ^ 2) * f (G x) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hrn] with x hx
          rw [hx, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

end AreaFormula

/-! ### Section 3: Polyhedral cones, separation, and coordinate isometries -/

/-- The polyhedral convex cone cut out by finitely many homogeneous linear inequalities
`0 ≤ ⟪a, x⟫` for `a ∈ S`. -/
def polyhedralCone {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) :
    ConvexCone ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ a ∈ S, 0 ≤ ⟪a, x⟫}
  smul_mem' c hc x hx a ha := by
    rw [inner_smul_right]; exact mul_nonneg hc.le (hx a ha)
  add_mem' x hx y hy a ha := by
    rw [inner_add_right]; exact add_nonneg (hx a ha) (hy a ha)

lemma isPolyhedralCone_polyhedralCone {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) :
    OMA.S_mo_218935.IsPolyhedralCone (polyhedralCone S) :=
  ⟨S, rfl⟩

lemma isClosed_polyhedralCone {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) :
    IsClosed (polyhedralCone S : Set (EuclideanSpace ℝ (Fin n))) := by
  have heq : (polyhedralCone S : Set (EuclideanSpace ℝ (Fin n))) =
      ⋂ a ∈ S, {x | 0 ≤ ⟪a, x⟫} := by
    ext x; simp [polyhedralCone]
  rw [heq]
  exact isClosed_biInter fun a _ =>
    isClosed_le continuous_const ((innerSL ℝ a).continuous)

/-- Any closed convex cone `C` (containing `0`) in a finite-dimensional real inner product space
with nonempty complement is cut out by countably many closed homogeneous half-spaces
`{x | 0 ≤ ⟪w m, x⟫}` where every `w m ≠ 0`. -/
lemma exists_countable_separating_of_closed_convex_cone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_zero : (0 : E) ∈ C)
    (hC_cone : ∀ r : ℝ, 0 < r → ∀ y ∈ C, r • y ∈ C) (hC_compl : Cᶜ.Nonempty) :
    ∃ w : ℕ → E,
      (∀ m, w m ≠ 0) ∧
      (∀ m, ∀ y ∈ C, 0 ≤ ⟪w m, y⟫) ∧
      (∀ x ∉ C, ∃ m, ⟪w m, x⟫ < 0) := by
  have hsep : ∀ x : E, x ∉ C → ∃ a : E, a ≠ 0 ∧ (∀ y ∈ C, 0 ≤ ⟪a, y⟫) ∧ ⟪a, x⟫ < 0 := by
    intro x hx
    obtain ⟨ℓ, c, hℓx, hℓC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hx
    let a : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have ha_eq : ∀ z : E, ℓ z = ⟪a, z⟫ := fun z => by
      have := congrArg (fun f : E →L[ℝ] ℝ => f z)
        ((InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ)
      exact this.symm
    have hc_neg : c < 0 := by
      have h0 := hℓC 0 hC_zero
      rw [ha_eq, inner_zero_right] at h0
      exact h0
    have hax : ⟪a, x⟫ < 0 := by rw [← ha_eq]; linarith
    have ha_ne : a ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hax; linarith
    have ha_nonneg : ∀ y ∈ C, 0 ≤ ⟪a, y⟫ := by
      intro y hy
      by_contra hlt
      push Not at hlt
      let r : ℝ := (-c + 1) / (-⟪a, y⟫)
      have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
      have hry := hℓC (r • y) (hC_cone r hr_pos y hy)
      rw [ha_eq, inner_smul_right] at hry
      have hmul : r * ⟪a, y⟫ = c - 1 := by
        simp only [r]
        have hne : ⟪a, y⟫ ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    exact ⟨a, ha_ne, ha_nonneg, hax⟩
  choose a ha_ne ha_nonneg ha_neg using fun x : ↥(Cᶜ) => hsep x.1 x.2
  let V : ↥(Cᶜ) → Set E := fun x => {z | ⟪a x, z⟫ < 0}
  have hV_open : ∀ x : ↥(Cᶜ), IsOpen (V x) := fun x =>
    isOpen_lt (innerSL ℝ (a x)).continuous continuous_const
  have hcover : (⋃ x : ↥(Cᶜ), V x) = Cᶜ := by
    ext z
    simp only [mem_iUnion, V, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro ⟨x, hzx⟩ hzC
      have := ha_nonneg x z hzC
      linarith
    · intro hz
      exact ⟨⟨z, hz⟩, ha_neg ⟨z, hz⟩⟩
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hT_ne : T.Nonempty := by
    obtain ⟨z, hz⟩ := hC_compl
    rw [← hcover, ← hT_eq] at hz
    obtain ⟨x, hxT, _⟩ := mem_iUnion₂.mp hz
    exact ⟨x, hxT⟩
  obtain ⟨φ, hφ_range⟩ := hT_count.exists_eq_range hT_ne
  refine ⟨fun m => a (φ m), fun m => ha_ne (φ m), fun m y hy => ha_nonneg (φ m) y hy, ?_⟩
  intro x hx
  have hx' : x ∈ ⋃ y ∈ T, V y := by rw [hT_eq, hcover]; exact hx
  obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.mp hx'
  rw [hφ_range] at hyT
  obtain ⟨m, rfl⟩ := hyT
  exact ⟨m, hxy⟩

/-- A convex cone in `ℝ^n` (`1 ≤ n`) with empty interior is orthogonal to some nonzero
vector. -/
lemma exists_nonzero_ortho_of_interior_empty {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hK_int : interior (K : Set (EuclideanSpace ℝ (Fin n))) = ∅) :
    ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ ∀ x ∈ (K : Set (EuclideanSpace ℝ (Fin n))), ⟪u, x⟫ = 0 := by
  have hspan_ne : Submodule.span ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := by
    intro htop
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ
      (K : Set (EuclideanSpace ℝ (Fin n)))
    rw [htop] at hs_span
    let b₀ : Module.Basis s ℝ (EuclideanSpace ℝ (Fin n)) :=
      Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
    have : Finite s := Module.Finite.finite_basis b₀
    let _ : Fintype s := Fintype.ofFinite s
    have hcard : Fintype.card s = n := by
      have h1 := Module.finrank_eq_card_basis b₀
      simp only [finrank_euclideanSpace_fin] at h1
      exact h1.symm
    let e : s ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b₀.reindex e
    have hb_mem : ∀ j : Fin n, b j ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := fun j => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact hs_sub (e.symm j).2
    let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ j : Fin n, 0 < b.equivFun x j}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ j : Fin n, {x | 0 < b.equivFun x j} := by ext x; simp [U]
      rw [heq]
      refine isOpen_iInter_of_finite fun j => ?_
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => b.equivFun x j) :=
        ((LinearMap.proj j).comp b.equivFun.toLinearMap).continuous_of_finiteDimensional
      exact isOpen_lt continuous_const hcont
    have hU_sub : U ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      intro x hx
      rw [← b.sum_equivFun x]
      have hsum : ∀ t : Finset (Fin n), t.Nonempty →
          (∑ j ∈ t, b.equivFun x j • b j) ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
        intro t ht
        refine Finset.Nonempty.cons_induction (s := t) ?_ ?_ ht
        · intro j
          rw [Finset.sum_singleton]
          exact K.smul_mem (hx j) (hb_mem j)
        · intro j t' hjt' _ ih
          rw [Finset.sum_cons]
          exact K.add_mem (K.smul_mem (hx j) (hb_mem j)) ih
      exact hsum Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let x₀ : EuclideanSpace ℝ (Fin n) := ∑ j : Fin n, b j
    have hx₀_U : x₀ ∈ U := by
      intro j
      have h1 : b.equivFun x₀ j = 1 := by
        simp [x₀, _root_.map_sum]
      rw [h1]
      exact zero_lt_one
    have hx₀_int : x₀ ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
      interior_mono hU_sub (hU_open.interior_eq.symm ▸ hx₀_U)
    rw [hK_int] at hx₀_int
    exact hx₀_int
  have horth_ne : (Submodule.span ℝ (K : Set (EuclideanSpace ℝ (Fin n))))ᗮ ≠ ⊥ := by
    intro hbot
    exact hspan_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  refine ⟨u, hu_ne, fun x hx => ?_⟩
  rw [real_inner_comm]
  exact hu_mem x (Submodule.subset_span hx)

/-- Linear isometry equivalence between `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)` and
`EuclideanSpace ℝ (Fin (d + 1))` appending the real coordinate at `Fin.last d`. -/
noncomputable def prodToFinSucc (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2)
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init (WithLp.ofLp y)), WithLp.ofLp y (Fin.last d))
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp (p + q)).1) (WithLp.ofLp (p + q)).2
          (Fin.last d) =
        Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2 (Fin.last d) +
        Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp q).1) (WithLp.ofLp q).2 (Fin.last d)
      simp
    · change Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp (p + q)).1) (WithLp.ofLp (p + q)).2
          j.castSucc =
        Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2 j.castSucc +
        Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp q).1) (WithLp.ofLp q).2 j.castSucc
      simp
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp (c • p)).1) (WithLp.ofLp (c • p)).2
          (Fin.last d) =
        c * Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2 (Fin.last d)
      simp
    · change Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp (c • p)).1) (WithLp.ofLp (c • p)).2
          j.castSucc =
        c * Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2 j.castSucc
      simp
  left_inv p := by
    apply (WithLp.ofLp_injective 2)
    refine Prod.ext ?_ ?_
    · apply (WithLp.ofLp_injective 2)
      ext j
      change Fin.init (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2) j = _
      simp
    · change Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2 (Fin.last d) = _
      simp
  right_inv y := by
    ext i
    change Fin.snoc (α := fun _ => ℝ) (Fin.init (WithLp.ofLp y)) (WithLp.ofLp y (Fin.last d)) i =
      WithLp.ofLp y i
    rw [Fin.snoc_init_self]
  norm_map' p := by
    have hsq : ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1)
        (WithLp.ofLp p).2) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        change ‖Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2
          j.castSucc‖ ^ 2 = _
        simp
      · change ‖Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2
          (Fin.last d)‖ ^ 2 = _
        simp
    change ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1)
        (WithLp.ofLp p).2) : EuclideanSpace ℝ (Fin (d + 1)))‖ = ‖p‖
    nlinarith [norm_nonneg p,
      norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (WithLp.ofLp p).1)
        (WithLp.ofLp p).2) : EuclideanSpace ℝ (Fin (d + 1)))]

/-- Given a unit vector `e` in `EuclideanSpace ℝ (Fin (d + 1))`, construct a linear isometry
equivalence `Φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`
mapping `(0, 1)` to `e`. -/
lemma exists_linearIsometryEquiv_snd_eq {d : ℕ}
    {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1) :
    ∃ Φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      Φ (WithLp.toLp 2 (0, 1)) = e := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Fintype.card (Fin (d + 1)) := by
    simp
  let j0 : Fin (d + 1) := Fin.last d
  have he_set : Orthonormal ℝ (({j0} : Set (Fin (d + 1))).domRestrict (fun _ : Fin (d + 1) => e)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = j0 := mem_singleton_iff.mp hi
    have hj' : j = j0 := mem_singleton_iff.mp hj
    have hij : (⟨i, hi⟩ : ({j0} : Set (Fin (d + 1)))) = ⟨j, hj⟩ :=
      Subtype.ext (hi'.trans hj'.symm)
    rw [hij, if_pos rfl]
    change ⟪e, e⟫ = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  obtain ⟨b, hb_mem⟩ := he_set.exists_orthonormalBasis_extension_of_card_eq hcard
  have hj0 : b j0 = e := hb_mem j0 (mem_singleton j0)
  refine ⟨(prodToFinSucc d).trans b.repr.symm, ?_⟩
  have hsingle : prodToFinSucc d (WithLp.toLp 2 (0, 1)) = EuclideanSpace.single j0 (1 : ℝ) := by
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) (1 : ℝ) (Fin.last d) = _
      simp [j0]
    · change Fin.snoc (α := fun _ => ℝ) (0 : Fin d → ℝ) (1 : ℝ) k.castSucc = _
      simp [j0, Fin.castSucc_ne_last]
  change b.repr.symm (prodToFinSucc d (WithLp.toLp 2 (0, 1))) = e
  rw [hsingle, b.repr_symm_single, hj0]

/-- For any continuous function `g : D → ℝ`, the frontier of its closed epigraph
`{z | g z.1 ≤ z.2}` is precisely its graph `range (fun x => (x, g x))`. -/
lemma frontier_epigraph_eq_range {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    frontier {z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) |
        g (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2} =
      Set.range (fun x : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (x, g x)) := by
  let S : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    {z | g (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2}
  have hπ₁ : Continuous (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) => (WithLp.ofLp z).1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hπ₂ : Continuous (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) => (WithLp.ofLp z).2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hS_closed : IsClosed S := isClosed_le (hg.comp hπ₁) hπ₂
  rw [hS_closed.frontier_eq]
  ext z
  simp only [Set.mem_sdiff, mem_range]
  constructor
  · rintro ⟨hzS, hz_not_int⟩
    refine ⟨(WithLp.ofLp z).1, ?_⟩
    apply (WithLp.ofLp_injective 2)
    refine Prod.ext rfl ?_
    change g (WithLp.ofLp z).1 = (WithLp.ofLp z).2
    have hle : g (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2 := hzS
    by_contra hne
    have hlt : g (WithLp.ofLp z).1 < (WithLp.ofLp z).2 := lt_of_le_of_ne hle hne
    let U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      {w | g (WithLp.ofLp w).1 < (WithLp.ofLp w).2}
    have hU_open : IsOpen U := isOpen_lt (hg.comp hπ₁) hπ₂
    have hU_sub : U ⊆ S := fun w hw => by exact le_of_lt (show g (WithLp.ofLp w).1 < (WithLp.ofLp w).2 from hw)
    exact hz_not_int (interior_mono hU_sub (hU_open.interior_eq.symm ▸ hlt))
  · rintro ⟨x, rfl⟩
    refine ⟨show g x ≤ g x from le_rfl, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨r, hr_pos, hr⟩ := hint
    let w : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (x, g x - r / 2)
    have hw_ball : w ∈ ball (WithLp.toLp 2 (x, g x)) r := by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖w - WithLp.toLp 2 (x, g x)‖ ^ 2 = (r / 2) ^ 2 := by
        have h0 := WithLp.prod_norm_sq_eq_of_L2 (w - WithLp.toLp 2 (x, g x))
        have h1 : (WithLp.ofLp (w - WithLp.toLp 2 (x, g x))).1 = 0 := by
          change x - x = 0; abel
        have h2 : (WithLp.ofLp (w - WithLp.toLp 2 (x, g x))).2 = -(r / 2) := by
          change (g x - r / 2) - g x = -(r / 2); ring
        change ‖w - WithLp.toLp 2 (x, g x)‖ ^ 2 =
          ‖(WithLp.ofLp (w - WithLp.toLp 2 (x, g x))).1‖ ^ 2 +
          ‖(WithLp.ofLp (w - WithLp.toLp 2 (x, g x))).2‖ ^ 2 at h0
        rw [h1, h2, norm_zero, zero_pow (by norm_num), zero_add, norm_neg, Real.norm_eq_abs,
          sq_abs] at h0
        exact h0
      have hnorm : ‖w - WithLp.toLp 2 (x, g x)‖ = r / 2 := by
        nlinarith [norm_nonneg (w - WithLp.toLp 2 (x, g x)), half_pos hr_pos]
      rw [hnorm]; linarith
    have hwS : g x ≤ g x - r / 2 := hr hw_ball
    linarith

/-! ### Section 4: Proof of the main theorem across all cases -/

/-- Case where `interior K = ∅` and `K` is nonempty: approximate `closure K` from the outside by
decreasing polyhedral cones inside a containing hyperplane `H`. -/
lemma approx_of_interior_empty {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hK_ne : (K : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK_int : interior (K : Set (EuclideanSpace ℝ (Fin n))) = ∅) :
    ∃ K_seq : ℕ → ConvexCone ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, OMA.S_mo_218935.IsPolyhedralCone (K_seq i)) ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Continuous f → HasCompactSupport f →
        Tendsto
          (fun i => ∫ x in frontier (K_seq i : Set (EuclideanSpace ℝ (Fin n))), f x
            ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))))
          atTop
          (𝓝 (∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))), f x
            ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))))) := by
  obtain ⟨u, hu_ne, hu_ortho⟩ := exists_nonzero_ortho_of_interior_empty hn K hK_int
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ u)ᗮ
  have hH_closed : IsClosed (H : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.closed_of_finiteDimensional H
  have hK_sub_H : (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (H : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [real_inner_comm]
    exact hu_ortho x hx
  have hclK_sub_H : closure (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (H : Set _) :=
    closure_minimal hK_sub_H hH_closed
  have hu_not_H : u ∉ (H : Set (EuclideanSpace ℝ (Fin n))) := by
    intro huH
    have h0 : ⟪u, u⟫ = 0 := by
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left] at huH
      exact huH
    rw [real_inner_self_eq_norm_sq] at h0
    exact hu_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hH_int_empty : interior (H : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr_pos, hr⟩ := hx
    have hxH : x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) := hr (mem_ball_self hr_pos)
    let t : ℝ := r / (2 * ‖u‖)
    have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hu_ne))
    have hxt_ball : x + t • u ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      simp only [t]
      have hne : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu_ne).ne'
      have heq : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hne]
      linarith
    have hxtH : x + t • u ∈ (H : Set (EuclideanSpace ℝ (Fin n))) := hr hxt_ball
    have htuH : t • u ∈ H := by
      have := H.sub_mem hxtH hxH
      simpa using this
    have huH : u ∈ (H : Set (EuclideanSpace ℝ (Fin n))) := by
      have := H.smul_mem t⁻¹ htuH
      simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using this
    exact hu_not_H huH
  have h0_clK : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure (K : Set (EuclideanSpace ℝ (Fin n))) := by
    obtain ⟨y, hy⟩ := hK_ne
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := ε / (2 * (‖y‖ + 1))
    have ht_pos : 0 < t := div_pos hε (by positivity)
    refine ⟨t • y, K.smul_mem ht_pos hy, ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 : ‖y‖ < ‖y‖ + 1 := lt_add_one _
    have h2 : t * ‖y‖ ≤ t * (‖y‖ + 1) := mul_le_mul_of_nonneg_left h1.le ht_pos.le
    have h3 : t * (‖y‖ + 1) = ε / 2 := by
      simp only [t]; field_simp [(by positivity : ‖y‖ + 1 ≠ 0)]
    linarith
  have hclK_cone : ∀ r : ℝ, 0 < r → ∀ y ∈ closure (K : Set (EuclideanSpace ℝ (Fin n))),
      r • y ∈ closure (K : Set (EuclideanSpace ℝ (Fin n))) := by
    intro r hr y hy
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) => r • z) :=
      continuous_const_smul r
    have hsub : (fun z => r • z) '' (K : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (K : Set (EuclideanSpace ℝ (Fin n))) := by
      rintro _ ⟨z, hz, rfl⟩; exact K.smul_mem hr hz
    exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨y, hy, rfl⟩)
  have hclK_compl : (closure (K : Set (EuclideanSpace ℝ (Fin n))))ᶜ.Nonempty :=
    ⟨u, fun hu => hu_not_H (hclK_sub_H hu)⟩
  obtain ⟨w, _, hw_nonneg, hw_sep⟩ := exists_countable_separating_of_closed_convex_cone
    isClosed_closure K.convex.closure h0_clK hclK_cone hclK_compl
  let K_seq : ℕ → ConvexCone ℝ (EuclideanSpace ℝ (Fin n)) := fun i =>
    polyhedralCone ({u, -u} ∪ (Finset.range i).image w)
  refine ⟨K_seq, fun i => isPolyhedralCone_polyhedralCone _, fun f hf_cont hf_supp => ?_⟩
  have hKi_sub_H : ∀ i, (K_seq i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (H : Set _) := by
    intro i x hx
    have h1 : 0 ≤ ⟪u, x⟫ := hx u (by simp)
    have h2 : 0 ≤ ⟪-u, x⟫ := hx (-u) (by simp)
    rw [inner_neg_left] at h2
    have h0 : ⟪u, x⟫ = 0 := by linarith
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact h0
  have hKi_frontier : ∀ i,
      frontier (K_seq i : Set (EuclideanSpace ℝ (Fin n))) = (K_seq i : Set _) := by
    intro i
    rw [(isClosed_polyhedralCone _).frontier_eq]
    have hint : interior (K_seq i : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
      subset_eq_empty (interior_mono (hKi_sub_H i)) hH_int_empty
    rw [hint, sdiff_empty]
  have hK_frontier : frontier (K : Set (EuclideanSpace ℝ (Fin n))) = closure (K : Set _) := by
    rw [frontier, hK_int, sdiff_empty]
  have h_inter : ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i, x ∈ (K_seq i : Set (EuclideanSpace ℝ (Fin n)))) ↔
        x ∈ closure (K : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x
    constructor
    · intro hx
      by_contra hx_not
      obtain ⟨m, hm⟩ := hw_sep x hx_not
      have hmem := hx (m + 1) (w m)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_range.mpr (Nat.lt_succ_self m))))
      linarith
    · intro hx i a ha
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range] at ha
      rcases ha with (rfl | rfl) | ⟨m, _, rfl⟩
      · have hxH := hclK_sub_H hx
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hxH
        linarith
      · have hxH := hclK_sub_H hx
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hxH
        rw [inner_neg_left]; linarith
      · exact hw_nonneg m x hx
  -- Push the integral onto the subspace H where μH[n - 1] is an AddHaar measure
  let ιH : H → EuclideanSpace ℝ (Fin n) := Subtype.val
  have hιH_iso : Isometry ιH := isometry_subtype_coe
  have hd_eq : ((n : ℝ) - 1) = (Module.finrank ℝ H : ℝ) := by
    have hfr : Module.finrank ℝ H = n - 1 := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
        ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
      exact Submodule.finrank_orthogonal_span_singleton hu_ne
    rw [hfr, Nat.cast_sub hn, Nat.cast_one]
  have hd_nonneg : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hμH_haar : IsAddHaarMeasure (μH[(n : ℝ) - 1] : Measure H) := by
    rw [hd_eq]; infer_instance
  have hmap_H : Measure.map ιH (μH[(n : ℝ) - 1] : Measure H) =
      (μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (H : Set _) := by
    have hrange : Set.range ιH = (H : Set (EuclideanSpace ℝ (Fin n))) := Subtype.range_coe
    rw [← hrange]
    exact hιH_iso.map_hausdorffMeasure (Or.inl hd_nonneg)
  have hint_eq : ∀ S : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet S → S ⊆ (H : Set _) →
      ∫ x in S, f x ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))) =
        ∫ y : H, (ιH ⁻¹' S).indicator (f ∘ ιH) y ∂(μH[(n : ℝ) - 1] : Measure H) := by
    intro S hS hSH
    have h1 : ∫ x in S, f x ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))) =
        ∫ x, S.indicator f x
          ∂((μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (H : Set _)) := by
      rw [← integral_indicator hS, ← integral_indicator hH_closed.measurableSet,
        Set.indicator_indicator, Set.inter_eq_right.mpr hSH]
    rw [h1, ← hmap_H, integral_map hιH_iso.continuous.measurable.aemeasurable
      (hf_cont.aestronglyMeasurable.indicator hS)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : ιH y ∈ S
    · simp [Set.indicator_of_mem, hy]
    · simp [Set.indicator_of_notMem, hy]
  have h_rewrite_i : ∀ i,
      ∫ x in frontier (K_seq i : Set (EuclideanSpace ℝ (Fin n))), f x
        ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))) =
      ∫ y : H, (ιH ⁻¹' (K_seq i : Set (EuclideanSpace ℝ (Fin n)))).indicator (f ∘ ιH) y
        ∂(μH[(n : ℝ) - 1] : Measure H) := fun i => by
    rw [hKi_frontier i]
    exact hint_eq _ (isClosed_polyhedralCone _).measurableSet (hKi_sub_H i)
  have h_rewrite_K :
      ∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))), f x
        ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))) =
      ∫ y : H, (ιH ⁻¹' closure (K : Set (EuclideanSpace ℝ (Fin n)))).indicator (f ∘ ιH) y
        ∂(μH[(n : ℝ) - 1] : Measure H) := by
    rw [hK_frontier]
    exact hint_eq _ isClosed_closure.measurableSet hclK_sub_H
  simp_rw [h_rewrite_i, h_rewrite_K]
  have hfH_cont : Continuous (f ∘ ιH) := hf_cont.comp hιH_iso.continuous
  have hfH_supp : HasCompactSupport (f ∘ ιH) :=
    hf_supp.comp_isClosedEmbedding hιH_iso.isClosedEmbedding
  have hbound_int : Integrable (fun y : H => ‖(f ∘ ιH) y‖) (μH[(n : ℝ) - 1] : Measure H) :=
    hfH_cont.norm.integrable_of_hasCompactSupport hfH_supp.norm
  refine tendsto_integral_of_dominated_convergence (fun y : H => ‖(f ∘ ιH) y‖) ?_ hbound_int ?_ ?_
  · intro i
    exact hfH_cont.aestronglyMeasurable.indicator
      ((isClosed_polyhedralCone _).measurableSet.preimage hιH_iso.continuous.measurable)
  · intro i
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ ιH ⁻¹' (K_seq i : Set (EuclideanSpace ℝ (Fin n)))
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
  · refine Eventually.of_forall fun y => ?_
    by_cases hy : ιH y ∈ closure (K : Set (EuclideanSpace ℝ (Fin n)))
    · have hconst : ∀ i, (ιH ⁻¹' (K_seq i : Set _)).indicator (f ∘ ιH) y =
          (ιH ⁻¹' closure (K : Set _)).indicator (f ∘ ιH) y := fun i => by
        have hyi : ιH y ∈ (K_seq i : Set _) := (h_inter (ιH y)).mpr hy i
        simp [Set.indicator_of_mem, hy, hyi]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀, ιH y ∉ (K_seq i₀ : Set _) := by
        by_contra hall; push Not at hall
        exact hy ((h_inter (ιH y)).mp hall)
      have hev : ∀ᶠ i in atTop,
          (ιH ⁻¹' (K_seq i : Set _)).indicator (f ∘ ιH) y =
          (ιH ⁻¹' closure (K : Set _)).indicator (f ∘ ιH) y := by
        refine eventually_atTop.mpr ⟨i₀, fun i hi => ?_⟩
        have hyi : ιH y ∉ (K_seq i : Set _) := by
          intro hmem
          refine hi₀ fun a ha => hmem a ?_
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_range] at ha ⊢
          rcases ha with h | ⟨m, hm, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨m, lt_of_lt_of_le hm hi, rfl⟩
        simp [Set.indicator_of_notMem, hy, hyi]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- Case `n = 1` with nonempty interior and `K ≠ univ`: `closure K` is already a closed ray
(a polyhedral cone with one defining inequality) having the same frontier as `K`. -/
lemma approx_dim_one_of_nonempty_interior
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty)
    (hK_ne_univ : (K : Set (EuclideanSpace ℝ (Fin 1))) ≠ Set.univ) :
    ∃ K_seq : ℕ → ConvexCone ℝ (EuclideanSpace ℝ (Fin 1)),
      (∀ i, OMA.S_mo_218935.IsPolyhedralCone (K_seq i)) ∧
      ∀ (f : EuclideanSpace ℝ (Fin 1) → ℝ), Continuous f → HasCompactSupport f →
        Tendsto
          (fun i => ∫ x in frontier (K_seq i : Set (EuclideanSpace ℝ (Fin 1))), f x
            ∂(μH[((1 : ℕ) : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin 1))))
          atTop
          (𝓝 (∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin 1))), f x
            ∂(μH[((1 : ℕ) : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin 1))))) := by
  have hint_eq : interior (closure (K : Set (EuclideanSpace ℝ (Fin 1)))) =
      interior (K : Set (EuclideanSpace ℝ (Fin 1))) :=
    K.convex.interior_closure_eq_interior_of_nonempty_interior hK_int
  have hfr_eq : frontier (closure (K : Set (EuclideanSpace ℝ (Fin 1)))) =
      frontier (K : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [frontier, frontier, closure_closure, hint_eq]
  have h0_not_int : (0 : EuclideanSpace ℝ (Fin 1)) ∉ interior (K : Set _) := by
    intro h0
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨r, hr_pos, hr⟩ := h0
    apply hK_ne_univ
    ext x
    simp only [mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx; exact hr (mem_ball_self hr_pos)
    · let t : ℝ := r / (2 * ‖x‖)
      have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hx))
      have htx : t • x ∈ ball 0 r := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        simp only [t]
        have hne : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
        have : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [hne]
        linarith
      have hmem : t • x ∈ (K : Set _) := hr htx
      have := K.smul_mem (inv_pos.mpr ht_pos) hmem
      simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using this
  obtain ⟨v, hv_int⟩ := hK_int
  have hv_ne : v ≠ 0 := fun h0 => h0_not_int (h0 ▸ hv_int)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hv0_ne : WithLp.ofLp v 0 ≠ 0 := by
    intro h0
    apply hv_ne
    ext i; fin_cases i; exact h0
  let u : EuclideanSpace ℝ (Fin 1) := if 0 < WithLp.ofLp v 0 then e₀ else -e₀
  have hu_int : u ∈ interior (K : Set _) := by
    have hsmul : ∀ c : ℝ, 0 < c → c • v ∈ interior (K : Set _) := fun c hc => by
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) => c⁻¹ • z) :=
        continuous_const_smul c⁻¹
      have hpre : (fun z : EuclideanSpace ℝ (Fin 1) => c⁻¹ • z) ⁻¹'
          (K : Set (EuclideanSpace ℝ (Fin 1))) ⊆ (K : Set (EuclideanSpace ℝ (Fin 1))) := by
        intro z hz
        have := K.smul_mem hc hz
        simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using this
      have hmem : c • v ∈ (fun z => c⁻¹ • z) ⁻¹' interior (K : Set _) := by
        change c⁻¹ • (c • v) ∈ interior (K : Set _)
        simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hv_int
      have hopen_pre : IsOpen ((fun z : EuclideanSpace ℝ (Fin 1) => c⁻¹ • z) ⁻¹'
          interior (K : Set (EuclideanSpace ℝ (Fin 1)))) :=
        isOpen_interior.preimage hcont
      have hsub_pre : (fun z : EuclideanSpace ℝ (Fin 1) => c⁻¹ • z) ⁻¹'
          interior (K : Set (EuclideanSpace ℝ (Fin 1))) ⊆ (K : Set (EuclideanSpace ℝ (Fin 1))) :=
        (preimage_mono interior_subset).trans hpre
      exact interior_mono hsub_pre (hopen_pre.interior_eq.symm ▸ hmem)
    by_cases hpos : 0 < WithLp.ofLp v 0
    · have hu_eq : u = (WithLp.ofLp v 0)⁻¹ • v := by
        simp only [u, if_pos hpos, e₀]
        ext i; fin_cases i
        change (1 : ℝ) = (WithLp.ofLp v 0)⁻¹ * WithLp.ofLp v 0
        exact (inv_mul_cancel₀ hpos.ne').symm
      rw [hu_eq]
      exact hsmul _ (inv_pos.mpr hpos)
    · have hneg : WithLp.ofLp v 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv0_ne
      have hu_eq : u = (-(WithLp.ofLp v 0))⁻¹ • v := by
        simp only [u, if_neg hpos, e₀]
        ext i; fin_cases i
        change -(1 : ℝ) = (-(WithLp.ofLp v 0))⁻¹ * WithLp.ofLp v 0
        field_simp [hneg.ne]
      rw [hu_eq]
      exact hsmul _ (inv_pos.mpr (neg_pos.mpr hneg))
  have hnegu_not_cl : -u ∉ closure (K : Set _) := by
    intro hmem
    have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (K : Set _) := by
      have hcomb := K.convex.combo_interior_closure_mem_interior hu_int hmem
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by
        rw [smul_neg, add_neg_cancel]
      rwa [heq] at hcomb
    exact h0_not_int h0_int
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure (K : Set _) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hu_norm : ‖u‖ = 1 := by
      by_cases hpos : 0 < WithLp.ofLp v 0 <;> simp [u, hpos, e₀]
    refine ⟨(ε / 2) • u, K.smul_mem (half_pos hε) (interior_subset hu_int), ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  have hcl_eq : closure (K : Set (EuclideanSpace ℝ (Fin 1))) =
      (polyhedralCone {u} : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hu_norm_sq : ⟪u, u⟫ = 1 := by
      have hu_norm : ‖u‖ = 1 := by
        by_cases hpos : 0 < WithLp.ofLp v 0 <;> simp [u, hpos, e₀]
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hx_eq : ∀ x : EuclideanSpace ℝ (Fin 1), x = ⟪u, x⟫ • u := fun x => by
      have hcoord : ∀ y : EuclideanSpace ℝ (Fin 1), y = (WithLp.ofLp y 0) • e₀ := fun y => by
        ext i; fin_cases i; simp [e₀]
      by_cases hpos : 0 < WithLp.ofLp v 0
      · have hu_e : u = e₀ := by simp [u, hpos]
        rw [hu_e]
        ext i; fin_cases i
        change WithLp.ofLp x 0 = ⟪e₀, x⟫ * WithLp.ofLp e₀ 0
        simp [e₀, EuclideanSpace.inner_single_left]
      · have hu_e : u = -e₀ := by simp [u, hpos]
        rw [hu_e]
        ext i; fin_cases i
        change WithLp.ofLp x 0 = ⟪-e₀, x⟫ * WithLp.ofLp (-e₀) 0
        simp [e₀, inner_neg_left, EuclideanSpace.inner_single_left]
    ext x
    have hpoly_mem : x ∈ (polyhedralCone {u} : Set (EuclideanSpace ℝ (Fin 1))) ↔ 0 ≤ ⟪u, x⟫ := by
      change (∀ a ∈ ({u} : Finset (EuclideanSpace ℝ (Fin 1))), 0 ≤ ⟪a, x⟫) ↔ 0 ≤ ⟪u, x⟫
      simp
    rw [hpoly_mem]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      have hnegu : -u = (-⟪u, x⟫)⁻¹ • x := by
        have h1 : (-⟪u, x⟫)⁻¹ * ⟪u, x⟫ = -1 := by field_simp [hlt.ne]
        calc -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
          _ = ((-⟪u, x⟫)⁻¹ * ⟪u, x⟫) • u := by rw [h1]
          _ = (-⟪u, x⟫)⁻¹ • (⟪u, x⟫ • u) := mul_smul _ _ _
          _ = (-⟪u, x⟫)⁻¹ • x := by rw [← hx_eq x]
      have hcl_smul : (-⟪u, x⟫)⁻¹ • x ∈ closure (K : Set (EuclideanSpace ℝ (Fin 1))) := by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) => (-⟪u, x⟫)⁻¹ • z) :=
          continuous_const_smul _
        have hsub : (fun z : EuclideanSpace ℝ (Fin 1) => (-⟪u, x⟫)⁻¹ • z) ''
            (K : Set (EuclideanSpace ℝ (Fin 1))) ⊆ (K : Set (EuclideanSpace ℝ (Fin 1))) := by
          rintro _ ⟨z, hz, rfl⟩
          exact K.smul_mem (inv_pos.mpr (neg_pos.mpr hlt)) hz
        exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)
      rw [← hnegu] at hcl_smul
      exact hnegu_not_cl hcl_smul
    · intro hle
      rw [hx_eq x]
      rcases eq_or_lt_of_le hle with h0 | hpos
      · rw [← h0, zero_smul]; exact h0_cl
      · exact subset_closure (K.smul_mem hpos (interior_subset hu_int))
  refine ⟨fun _ => polyhedralCone {u}, fun _ => isPolyhedralCone_polyhedralCone _,
    fun f _ _ => ?_⟩
  rw [← hfr_eq, hcl_eq]
  exact tendsto_const_nhds

/-- Main case `2 ≤ n` with nonempty interior and `K ≠ univ`: represent `closure K` in adapted
Euclidean coordinates as the epigraph of a sublinear Lipschitz function `h`, approximate `h` from
below by finite maxima `h_i` of supporting linear functionals, and pass to the limit via the
convex graph area formula, convex derivative convergence, and Dominated Convergence. -/
lemma approx_of_nonempty_interior_ge_two {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hK_ne_univ : (K : Set (EuclideanSpace ℝ (Fin n))) ≠ Set.univ) :
    ∃ K_seq : ℕ → ConvexCone ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, OMA.S_mo_218935.IsPolyhedralCone (K_seq i)) ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Continuous f → HasCompactSupport f →
        Tendsto
          (fun i => ∫ x in frontier (K_seq i : Set (EuclideanSpace ℝ (Fin n))), f x
            ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))))
          atTop
          (𝓝 (∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))), f x
            ∂(μH[(n : ℝ) - 1] : Measure (EuclideanSpace ℝ (Fin n))))) := by
  -- Reduce to `d + 1 = n` with `1 ≤ d`
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  have hd_cast : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
  rw [hd_cast]
  -- Properties of closure K
  have hint_eq : interior (closure (K : Set (EuclideanSpace ℝ (Fin (d + 1))))) =
      interior (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    K.convex.interior_closure_eq_interior_of_nonempty_interior hK_int
  have hfr_eq : frontier (closure (K : Set (EuclideanSpace ℝ (Fin (d + 1))))) =
      frontier (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [frontier, frontier, closure_closure, hint_eq]
  have h0_not_int : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉ interior (K : Set _) := by
    intro h0
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨r, hr_pos, hr⟩ := h0
    apply hK_ne_univ
    ext x
    simp only [mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx; exact hr (mem_ball_self hr_pos)
    · let t : ℝ := r / (2 * ‖x‖)
      have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hx))
      have htx : t • x ∈ ball 0 r := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        simp only [t]
        have hne : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
        have : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [hne]
        linarith
      have hmem : t • x ∈ (K : Set _) := hr htx
      have := K.smul_mem (inv_pos.mpr ht_pos) hmem
      simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using this
  obtain ⟨v₀, hv₀_int⟩ := hK_int
  have hv₀_ne : v₀ ≠ 0 := fun h0 => h0_not_int (h0 ▸ hv₀_int)
  let e : EuclideanSpace ℝ (Fin (d + 1)) := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv₀_ne).ne']
  have he_int : e ∈ interior (closure (K : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    rw [hint_eq]
    have hc : 0 < ‖v₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖v₀‖ • z) :=
      continuous_const_smul ‖v₀‖
    have hpre : (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖v₀‖ • z) ⁻¹'
        (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
        (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      intro z hz
      have := K.smul_mem hc hz
      simpa [smul_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv₀_ne).ne'] using this
    have hmem : e ∈ (fun z => ‖v₀‖ • z) ⁻¹' interior (K : Set _) := by
      change ‖v₀‖ • (‖v₀‖⁻¹ • v₀) ∈ interior (K : Set _)
      simpa [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hv₀_ne).ne'] using hv₀_int
    have hopen_pre : IsOpen ((fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖v₀‖ • z) ⁻¹'
        interior (K : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
      isOpen_interior.preimage hcont
    have hsub_pre : (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖v₀‖ • z) ⁻¹'
        interior (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
        (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      (preimage_mono interior_subset).trans hpre
    exact interior_mono hsub_pre (hopen_pre.interior_eq.symm ▸ hmem)
  have hnege_not_cl : -e ∉ closure (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro hmem
    have h0_int : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ interior (K : Set _) := by
      have hcomb := K.convex.combo_interior_closure_mem_interior (hint_eq ▸ he_int) hmem
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by
        rw [smul_neg, add_neg_cancel]
      rwa [heq] at hcomb
    exact h0_not_int h0_int
  -- Choose adapted Euclidean coordinates Φ sending (0, 1) to e
  obtain ⟨Φ, hΦ_e⟩ := exists_linearIsometryEquiv_snd_eq he_norm
  let C : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) := Φ ⁻¹' closure (K : Set _)
  have hC_closed : IsClosed C := isClosed_closure.preimage Φ.continuous
  have hC_conv : Convex ℝ C := K.convex.closure.linear_preimage Φ.toLinearMap
  have hC_cone : ∀ r : ℝ, 0 < r → ∀ z ∈ C, r • z ∈ C := by
    intro r hr z hz
    change Φ (r • z) ∈ closure (K : Set _)
    rw [map_smul]
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (d + 1)) => r • w) :=
      continuous_const_smul r
    have hsub : (fun w : EuclideanSpace ℝ (Fin (d + 1)) => r • w) ''
        (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
        (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rintro _ ⟨w, hw, rfl⟩; exact K.smul_mem hr hw
    exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨Φ z, hz, rfl⟩)
  have hC_add : ∀ z₁ ∈ C, ∀ z₂ ∈ C, z₁ + z₂ ∈ C := by
    intro z₁ hz₁ z₂ hz₂
    have hmid := hC_conv hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h2 := hC_cone 2 two_pos _ hmid
    have heq : (2 : ℝ) • ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) = z₁ + z₂ := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rwa [heq] at h2
  have hC_zero : (0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) ∈ C := by
    change Φ 0 ∈ closure (K : Set _)
    rw [map_zero, Metric.mem_closure_iff]
    intro ε hε
    have he_mem_K : e ∈ (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      interior_subset (hint_eq ▸ he_int)
    refine ⟨(ε / 2) • e, K.smul_mem (half_pos hε) he_mem_K, ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  have h01_int : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) ∈ interior C := by
    have hpre : Φ ⁻¹' interior (closure (K : Set _)) = interior C :=
      Φ.toHomeomorph.preimage_interior _
    rw [← hpre]
    change Φ (WithLp.toLp 2 (0, 1)) ∈ interior (closure (K : Set _))
    rw [hΦ_e]
    exact he_int
  have h0m1_not : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (-1 : ℝ)) ∉ C := by
    intro hmem
    have hneg : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (-1 : ℝ)) =
        -(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))) := by
      apply (WithLp.ofLp_injective 2)
      exact Prod.ext (by simp) (by simp)
    change Φ (WithLp.toLp 2 (0, -1)) ∈ closure (K : Set _) at hmem
    rw [hneg, map_neg, hΦ_e] at hmem
    exact hnege_not_cl hmem
  -- Extract ball around (0, 1) inside C to get uniform slope bound M
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h01_int
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := h01_int
  let M_real : ℝ := 2 / δ
  have hM_pos : 0 < M_real := div_pos two_pos hδ_pos
  let M : ℝ≥0 := ⟨M_real, hM_pos.le⟩
  have h_upper_mem : ∀ x : EuclideanSpace ℝ (Fin d),
      WithLp.toLp 2 (x, M_real * ‖x‖) ∈ C := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0eq : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), M_real * ‖(0 : EuclideanSpace ℝ (Fin d))‖) = 0 := by
        apply (WithLp.ofLp_injective 2)
        exact Prod.ext rfl (by simp)
      rw [h0eq]; exact hC_zero
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let t : ℝ := M_real * ‖x‖
      have ht_pos : 0 < t := mul_pos hM_pos hx_pos
      let p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (t⁻¹ • x, 1)
      have hp_ball : p ∈ ball (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))) δ := by
        rw [mem_ball, dist_eq_norm]
        have hsq : ‖p - WithLp.toLp 2 (0, 1)‖ ^ 2 = (δ / 2) ^ 2 := by
          have h0 := WithLp.prod_norm_sq_eq_of_L2 (p - WithLp.toLp 2 (0, 1))
          have h1 : (WithLp.ofLp (p - WithLp.toLp 2 (0, 1))).1 = t⁻¹ • x := by
            change t⁻¹ • x - 0 = t⁻¹ • x; simp
          have h2 : (WithLp.ofLp (p - WithLp.toLp 2 (0, 1))).2 = 0 := by
            change (1 : ℝ) - 1 = 0; ring
          change ‖p - WithLp.toLp 2 (0, 1)‖ ^ 2 =
            ‖(WithLp.ofLp (p - WithLp.toLp 2 (0, 1))).1‖ ^ 2 +
            ‖(WithLp.ofLp (p - WithLp.toLp 2 (0, 1))).2‖ ^ 2 at h0
          rw [h1, h2, norm_zero, zero_pow (by norm_num), add_zero, norm_smul, norm_inv,
            Real.norm_eq_abs, abs_of_pos ht_pos] at h0
          have heq : t⁻¹ * ‖x‖ = δ / 2 := by
            simp only [t, M_real]
            field_simp [hδ_pos.ne', hx_pos.ne']
          rw [heq] at h0
          exact h0
        have hnorm : ‖p - WithLp.toLp 2 (0, 1)‖ = δ / 2 := by
          nlinarith [norm_nonneg (p - WithLp.toLp 2 (0, 1)), half_pos hδ_pos]
        rw [hnorm]; linarith
      have hpC : p ∈ C := hδ_ball hp_ball
      have htp := hC_cone t ht_pos p hpC
      have htp_eq : t • p = WithLp.toLp 2 (x, M_real * ‖x‖) := by
        apply (WithLp.ofLp_injective 2)
        refine Prod.ext ?_ ?_
        · change t • (t⁻¹ • x) = x
          rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
        · change t * 1 = M_real * ‖x‖; simp [t]
      rwa [htp_eq] at htp
  -- Countable separating half-spaces for C
  obtain ⟨w, hw_ne, hw_nonneg, hw_sep⟩ := exists_countable_separating_of_closed_convex_cone
    hC_closed hC_conv hC_zero hC_cone ⟨WithLp.toLp 2 (0, -1), h0m1_not⟩
  -- Every separating vector w k has strictly positive second coordinate
  have hw_snd_pos : ∀ k : ℕ, 0 < (WithLp.ofLp (w k)).2 := by
    intro k
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        ⟪w k, WithLp.toLp 2 (x, t)⟫ = ⟪(WithLp.ofLp (w k)).1, x⟫ + (WithLp.ofLp (w k)).2 * t :=
      fun x t => by
        rw [WithLp.prod_inner_apply]
        simp [mul_comm]
    have h01C : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) ∈ C :=
      hδ_ball (mem_ball_self hδ_pos)
    have hnonneg : 0 ≤ (WithLp.ofLp (w k)).2 := by
      have := hw_nonneg k _ h01C
      rw [hinner, inner_zero_right, zero_add, mul_one] at this
      exact this
    rcases eq_or_lt_of_le hnonneg with hzero | hpos
    · exfalso
      have ha_zero : (WithLp.ofLp (w k)).1 = 0 := by
        by_contra hane
        let x : EuclideanSpace ℝ (Fin d) :=
          (-(δ / (2 * ‖(WithLp.ofLp (w k)).1‖))) • (WithLp.ofLp (w k)).1
        have hx_ball : WithLp.toLp 2 (x, (1 : ℝ)) ∈
            ball (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))) δ := by
          rw [mem_ball, dist_eq_norm]
          have hsq : ‖WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1)‖ ^ 2 = (δ / 2) ^ 2 := by
            have h0 := WithLp.prod_norm_sq_eq_of_L2
              (WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1))
            have h1 : (WithLp.ofLp (WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1))).1 = x := by
              change x - 0 = x; simp
            have h2 : (WithLp.ofLp (WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1))).2 = 0 := by
              change (1 : ℝ) - 1 = 0; ring
            change ‖WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1)‖ ^ 2 =
              ‖(WithLp.ofLp (WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1))).1‖ ^ 2 +
              ‖(WithLp.ofLp (WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1))).2‖ ^ 2 at h0
            rw [h1, h2, norm_zero, zero_pow (by norm_num), add_zero] at h0
            have hxnorm : ‖x‖ = δ / 2 := by
              simp only [x, norm_smul, norm_neg, Real.norm_eq_abs]
              have hpos' : 0 < δ / (2 * ‖(WithLp.ofLp (w k)).1‖) :=
                div_pos hδ_pos (mul_pos two_pos (norm_pos_iff.mpr hane))
              rw [abs_of_pos hpos']
              field_simp [(norm_pos_iff.mpr hane).ne']
            rw [hxnorm] at h0
            exact h0
          have hnorm : ‖WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1)‖ = δ / 2 := by
            nlinarith [norm_nonneg (WithLp.toLp 2 (x, (1 : ℝ)) - WithLp.toLp 2 (0, 1)),
              half_pos hδ_pos]
          rw [hnorm]; linarith
        have hmem := hw_nonneg k _ (hδ_ball hx_ball)
        rw [hinner, ← hzero, zero_mul, add_zero] at hmem
        simp only [x, inner_smul_right, real_inner_self_eq_norm_sq] at hmem
        have hneg : -(δ / (2 * ‖(WithLp.ofLp (w k)).1‖)) * ‖(WithLp.ofLp (w k)).1‖ ^ 2 < 0 := by
          have : 0 < ‖(WithLp.ofLp (w k)).1‖ := norm_pos_iff.mpr hane
          have : 0 < δ / (2 * ‖(WithLp.ofLp (w k)).1‖) * ‖(WithLp.ofLp (w k)).1‖ ^ 2 := by
            positivity
          linarith
        linarith
      apply hw_ne k
      apply (WithLp.ofLp_injective 2)
      exact Prod.ext ha_zero hzero.symm
    · exact hpos
  -- Normalized slope vectors b k in D
  let b : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
    -((WithLp.ofLp (w k)).2)⁻¹ • (WithLp.ofLp (w k)).1
  have hb_le_C : ∀ k, ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      WithLp.toLp 2 (x, t) ∈ C → ⟪b k, x⟫ ≤ t := by
    intro k x t hxt
    have hmem := hw_nonneg k _ hxt
    rw [WithLp.prod_inner_apply] at hmem
    have hα : 0 < (WithLp.ofLp (w k)).2 := hw_snd_pos k
    have hmul : 0 ≤ ⟪(WithLp.ofLp (w k)).1, x⟫ + (WithLp.ofLp (w k)).2 * t := by
      simpa [mul_comm] using hmem
    have hbk : ⟪b k, x⟫ = -((WithLp.ofLp (w k)).2)⁻¹ * ⟪(WithLp.ofLp (w k)).1, x⟫ := by
      simp [b, inner_smul_left]
    rw [hbk]
    have h1 : -⟪(WithLp.ofLp (w k)).1, x⟫ ≤ (WithLp.ofLp (w k)).2 * t := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hα).le
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h2
    linarith
  have hb_sep : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      WithLp.toLp 2 (x, t) ∉ C → ∃ k, t < ⟪b k, x⟫ := by
    intro x t hxt
    obtain ⟨k, hk⟩ := hw_sep _ hxt
    rw [WithLp.prod_inner_apply] at hk
    have hα : 0 < (WithLp.ofLp (w k)).2 := hw_snd_pos k
    have hlt : ⟪(WithLp.ofLp (w k)).1, x⟫ + (WithLp.ofLp (w k)).2 * t < 0 := by
      simpa [mul_comm] using hk
    have hbk : ⟪b k, x⟫ = -((WithLp.ofLp (w k)).2)⁻¹ * ⟪(WithLp.ofLp (w k)).1, x⟫ := by
      simp [b, inner_smul_left]
    refine ⟨k, ?_⟩
    rw [hbk]
    have h1 : (WithLp.ofLp (w k)).2 * t < -⟪(WithLp.ofLp (w k)).1, x⟫ := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hα)
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h2
    linarith
  have hb_norm_le : ∀ k, ‖b k‖ ≤ M_real := by
    intro k
    have h1 := hb_le_C k (b k) (M_real * ‖b k‖) (h_upper_mem (b k))
    rw [real_inner_self_eq_norm_sq] at h1
    by_cases h0 : b k = 0
    · rw [h0, norm_zero]; exact hM_pos.le
    · have hpos : 0 < ‖b k‖ := norm_pos_iff.mpr h0
      nlinarith
  -- Define epigraph function h(x) = sInf {t | (x, t) ∈ C}
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => sInf {t : ℝ | WithLp.toLp 2 (x, t) ∈ C}
  have h_bddBelow : ∀ x, BddBelow {t : ℝ | WithLp.toLp 2 (x, t) ∈ C} := fun x =>
    ⟨⟪b 0, x⟫, fun t ht => hb_le_C 0 x t ht⟩
  have h_nonempty : ∀ x, {t : ℝ | WithLp.toLp 2 (x, t) ∈ C}.Nonempty := fun x =>
    ⟨M_real * ‖x‖, h_upper_mem x⟩
  have h_mem_self : ∀ x, WithLp.toLp 2 (x, h x) ∈ C := by
    intro x
    have hcl_set : IsClosed {t : ℝ | WithLp.toLp 2 (x, t) ∈ C} := by
      have hcont : Continuous (fun t : ℝ => WithLp.toLp 2 (x, t)) :=
        (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)
      exact hC_closed.preimage hcont
    exact hcl_set.csInf_mem (h_nonempty x) (h_bddBelow x)
  have h_iff_C : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      WithLp.toLp 2 (x, t) ∈ C ↔ h x ≤ t := by
    intro x t
    constructor
    · intro hxt; exact csInf_le (h_bddBelow x) hxt
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact h_mem_self x
      · have h01C : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) ∈ C :=
          hδ_ball (mem_ball_self hδ_pos)
        have hstep := hC_cone (t - h x) (sub_pos.mpr hlt) _ h01C
        have hadd := hC_add _ (h_mem_self x) _ hstep
        have heq : WithLp.toLp 2 (x, h x) + (t - h x) • WithLp.toLp 2 (0, 1) =
            WithLp.toLp 2 (x, t) := by
          apply (WithLp.ofLp_injective 2)
          exact Prod.ext (by change x + (t - h x) • 0 = x; simp)
            (by change h x + (t - h x) * 1 = t; ring)
        rwa [heq] at hadd
  have hh_upper : ∀ x, h x ≤ M_real * ‖x‖ := fun x => (h_iff_C x _).mp (h_upper_mem x)
  have hh_add : ∀ x y, h (x + y) ≤ h x + h y := fun x y => by
    have hsum := hC_add _ (h_mem_self x) _ (h_mem_self y)
    have heq : WithLp.toLp 2 (x, h x) + WithLp.toLp 2 (y, h y) =
        WithLp.toLp 2 (x + y, h x + h y) := by
      apply (WithLp.ofLp_injective 2)
      exact Prod.ext rfl rfl
    rw [heq] at hsum
    exact (h_iff_C (x + y) (h x + h y)).mp hsum
  have hh_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, h (r • x) ≤ r * h x := by
    intro r hr x
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [zero_smul, zero_mul]
      exact (h_iff_C 0 0).mp (by
        have h0eq : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) = 0 := by
          apply (WithLp.ofLp_injective 2); exact Prod.ext rfl rfl
        rw [h0eq]; exact hC_zero)
    · have hsc := hC_cone r hr_pos _ (h_mem_self x)
      have heq : r • WithLp.toLp 2 (x, h x) = WithLp.toLp 2 (r • x, r * h x) := by
        apply (WithLp.ofLp_injective 2); exact Prod.ext rfl rfl
      rw [heq] at hsc
      exact (h_iff_C (r • x) (r * h x)).mp hsc
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    calc h (a • x + b • y) ≤ h (a • x) + h (b • y) := hh_add _ _
      _ ≤ a * h x + b * h y := add_le_add (hh_smul a ha x) (hh_smul b hb y)
  have hh_lip : LipschitzWith M h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change |h x - h y| ≤ M_real * ‖x - y‖
    rw [abs_le]
    have h1 : h x - h y ≤ M_real * ‖x - y‖ := by
      have := hh_add y (x - y)
      rw [add_sub_cancel] at this
      linarith [hh_upper (x - y)]
    have h2 : h y - h x ≤ M_real * ‖x - y‖ := by
      have := hh_add x (y - x)
      rw [add_sub_cancel] at this
      have hup := hh_upper (y - x)
      rw [norm_sub_rev y x] at hup
      linarith
    exact ⟨by linarith, h1⟩
  -- Define polyhedral approximations h_seq i and K_seq i
  let h_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun i x =>
    (Finset.range (i + 1)).sup' Finset.nonempty_range_add_one (fun k => ⟪b k, x⟫)
  let C_seq : ℕ → Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) := fun i =>
    {z | h_seq i (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2}
  let S_seq : ℕ → Finset (EuclideanSpace ℝ (Fin (d + 1))) := fun i =>
    (Finset.range (i + 1)).image (fun k => Φ (WithLp.toLp 2 (-b k, 1)))
  let K_seq : ℕ → ConvexCone ℝ (EuclideanSpace ℝ (Fin (d + 1))) := fun i =>
    polyhedralCone (S_seq i)
  have hK_seq_eq : ∀ i, (K_seq i : Set (EuclideanSpace ℝ (Fin (d + 1)))) = Φ '' C_seq i := by
    intro i
    ext y
    constructor
    · intro hy
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      simp only [C_seq, mem_ofPred_eq, h_seq, Finset.sup'_le_iff]
      intro k hk
      have hmem := hy (Φ (WithLp.toLp 2 (-b k, 1))) (Finset.mem_image_of_mem _ hk)
      have hinner : ⟪WithLp.toLp 2 (-b k, (1 : ℝ)), Φ.symm y⟫ =
          -⟪b k, (WithLp.ofLp (Φ.symm y)).1⟫ + (WithLp.ofLp (Φ.symm y)).2 := by
        rw [WithLp.prod_inner_apply]
        simp [inner_neg_left]
      have hmem' : 0 ≤ ⟪WithLp.toLp 2 (-b k, (1 : ℝ)), Φ.symm y⟫ := by
        have := Φ.inner_map_map (WithLp.toLp 2 (-b k, 1)) (Φ.symm y)
        rw [Φ.apply_symm_apply] at this
        linarith
      rw [hinner] at hmem'
      linarith
    · rintro ⟨z, hz, rfl⟩ a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      rw [Φ.inner_map_map, WithLp.prod_inner_apply]
      have hle : ⟪b k, (WithLp.ofLp z).1⟫ ≤ (WithLp.ofLp z).2 :=
        (Finset.le_sup' (fun j => ⟪b j, (WithLp.ofLp z).1⟫) hk).trans hz
      simp only [inner_neg_left, RCLike.inner_apply, conj_trivial, mul_one]
      linarith
  have h_seq_conv : ∀ i, ConvexOn ℝ Set.univ (h_seq i) := by
    intro i
    refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ _ => ?_⟩
    simp only [h_seq, smul_eq_mul, Finset.sup'_le_iff]
    intro k hk
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := Finset.le_sup' (fun j => ⟪b j, x⟫) hk
    have h2 := Finset.le_sup' (fun j => ⟪b j, y⟫) hk
    nlinarith
  have h_seq_lip : ∀ i, LipschitzWith M (h_seq i) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change |h_seq i x - h_seq i y| ≤ M_real * ‖x - y‖
    rw [abs_le]
    have hstep : ∀ u v : EuclideanSpace ℝ (Fin d), h_seq i u - h_seq i v ≤ M_real * ‖u - v‖ := by
      intro u v
      have : h_seq i u ≤ h_seq i v + M_real * ‖u - v‖ := by
        simp only [h_seq, Finset.sup'_le_iff]
        intro k hk
        have hkv := Finset.le_sup' (fun j => ⟪b j, v⟫) hk
        have hdiff : ⟪b k, u⟫ - ⟪b k, v⟫ ≤ M_real * ‖u - v‖ := by
          rw [← inner_sub_right]
          calc ⟪b k, u - v⟫ ≤ |⟪b k, u - v⟫| := le_abs_self _
            _ ≤ ‖b k‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
            _ ≤ M_real * ‖u - v‖ := mul_le_mul_of_nonneg_right (hb_norm_le k) (norm_nonneg _)
        linarith
      linarith
    exact ⟨by have := hstep y x; rw [norm_sub_rev] at this; linarith, hstep x y⟩
  have h_seq_tendsto : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun i => h_seq i x) atTop (𝓝 (h x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnotC : WithLp.toLp 2 (x, h x - ε / 2) ∉ C := by
      rw [h_iff_C]; linarith
    obtain ⟨k₀, hk₀⟩ := hb_sep x (h x - ε / 2) hnotC
    refine ⟨k₀, fun i hi => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hle_h : h_seq i x ≤ h x := by
      simp only [h_seq, Finset.sup'_le_iff]
      intro k _
      exact hb_le_C k x (h x) (h_mem_self x)
    have hge : h x - ε / 2 < h_seq i x :=
      lt_of_lt_of_le hk₀
        (Finset.le_sup' (fun j => ⟪b j, x⟫) (Finset.mem_range.mpr (by omega)))
    exact ⟨by linarith, by linarith⟩
  -- Apply the area formula to h and each h_seq i!
  have ⟨hmeas_h, harea_h⟩ := convex_graph_area_and_meas hd hh_conv hh_lip
  have harea_seq : ∀ i,
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => √(1 + ‖fderiv ℝ (h_seq i) x‖ ^ 2))
        (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ∀ {g : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}, Continuous g →
        ∫ z in Set.range (fun x : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (x, h_seq i x)),
          g z ∂(μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) =
          ∫ x : EuclideanSpace ℝ (Fin d),
            √(1 + ‖fderiv ℝ (h_seq i) x‖ ^ 2) * g (WithLp.toLp 2 (x, h_seq i x))
            ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i => convex_graph_area_and_meas hd (h_seq_conv i) (h_seq_lip i)
  -- Now prove the integral limit for every compactly supported continuous f!
  refine ⟨K_seq, fun i => isPolyhedralCone_polyhedralCone _, fun f hf_cont hf_supp => ?_⟩
  let g : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := f ∘ Φ
  have hg_cont : Continuous g := hf_cont.comp Φ.continuous
  have hg_supp : HasCompactSupport g := hf_supp.comp_homeomorph Φ.toHomeomorph
  have hΦ_int : ∀ S : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)),
      ∫ y in frontier (Φ '' S), f y ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d + 1)))) =
        ∫ z in frontier S, g z ∂(μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) := by
    intro S
    have hfr_img : frontier (Φ '' S) = Φ '' frontier S :=
      (Φ.toHomeomorph.image_frontier S).symm
    rw [hfr_img]
    have hmp : MeasurePreserving Φ
        (μH[(d : ℝ)] : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
        (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      Φ.toIsometryEquiv.measurePreserving_hausdorffMeasure (d : ℝ)
    exact hmp.setIntegral_image_emb Φ.toHomeomorph.measurableEmbedding f (frontier S)
  have hC_eq_epi : C = {z | h (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2} := by
    ext z
    have hz : z = WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := rfl
    conv_lhs => rw [hz]
    exact h_iff_C _ _
  have hC_img : Φ '' C = closure (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    Φ.surjective.image_preimage _
  have hK_lhs : ∀ i,
      ∫ y in frontier (K_seq i : Set (EuclideanSpace ℝ (Fin (d + 1)))), f y
        ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d + 1)))) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        √(1 + ‖fderiv ℝ (h_seq i) x‖ ^ 2) * g (WithLp.toLp 2 (x, h_seq i x))
        ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) := fun i => by
    rw [hK_seq_eq i, hΦ_int (C_seq i), frontier_epigraph_eq_range (h_seq_lip i).continuous]
    exact (harea_seq i).2 hg_cont
  have hK_rhs :
      ∫ y in frontier (K : Set (EuclideanSpace ℝ (Fin (d + 1)))), f y
        ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d + 1)))) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        √(1 + ‖fderiv ℝ h x‖ ^ 2) * g (WithLp.toLp 2 (x, h x))
        ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← hfr_eq, ← hC_img, hΦ_int C, hC_eq_epi, frontier_epigraph_eq_range hh_lip.continuous]
    exact harea_h hg_cont
  simp_rw [hK_lhs, hK_rhs]
  -- Dominated convergence on EuclideanSpace ℝ (Fin d)!
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μH[(d : ℝ)]
  have hμ_haar : IsAddHaarMeasure μ := by
    have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
    dsimp only [μ]; rw [← hfr]; infer_instance
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun z => (WithLp.ofLp z).1
  have hπ₁_cont : Continuous π₁ := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  let S_g : Set (EuclideanSpace ℝ (Fin d)) := π₁ '' tsupport g
  have hSg_comp : IsCompact S_g := hg_supp.image hπ₁_cont
  obtain ⟨B, hB_bound⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖g z‖ ≤ B := by
    obtain ⟨C0, hC0⟩ := hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max C0 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ tsupport g
    · exact (hC0 z hz).trans (le_max_left _ _)
    · have : g z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [this, norm_zero]
      exact le_max_right _ _
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    S_g.indicator (fun _ => √(1 + (M : ℝ) ^ 2) * B)
  have hbound_int : Integrable bound μ := by
    rw [integrable_indicator_iff hSg_comp.measurableSet]
    exact integrableOn_const hSg_comp.measure_lt_top.ne
  have h_norm_fderiv_le : ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)},
      LipschitzWith M φ → DifferentiableAt ℝ φ x → ‖fderiv ℝ φ x‖ ≤ (M : ℝ) := by
    intro φ x hφ_lip hφ_diff
    refine ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg fun v => ?_
    have hline : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
        simpa using hφ_diff.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have htend : Tendsto (fun t : ℝ => ‖t⁻¹ * (φ (x + t • v) - φ x)‖) (𝓝[>] 0)
        (𝓝 ‖fderiv ℝ φ x v‖) := by
      have := hline.tendsto_slope_zero_right.norm
      simpa [slope_def_field, smul_eq_mul, zero_smul, add_zero, div_eq_inv_mul] using this
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ * (φ (x + t • v) - φ x)‖ ≤ (M : ℝ) * ‖v‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos ht]
      have hd1 : ‖φ (x + t • v) - φ x‖ ≤ (M : ℝ) * (t * ‖v‖) := by
        have h0 := hφ_lip.dist_le_mul (x + t • v) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht] at h0
        exact h0
      calc t⁻¹ * ‖φ (x + t • v) - φ x‖
          ≤ t⁻¹ * ((M : ℝ) * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hd1 (inv_pos.mpr ht).le
        _ = (M : ℝ) * ‖v‖ := by field_simp [ht.ne']
    exact le_of_tendsto htend hle
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro i
    have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        g (WithLp.toLp 2 (x, h_seq i x))) :=
      hg_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_id.prodMk (h_seq_lip i).continuous))
    exact (harea_seq i).1.mul hcont_g.aestronglyMeasurable
  · intro i
    filter_upwards [(h_seq_lip i).ae_differentiableAt (μ := μ)] with x hdiff
    by_cases hx : x ∈ S_g
    · dsimp only [bound]
      rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hfd : ‖fderiv ℝ (h_seq i) x‖ ≤ (M : ℝ) := h_norm_fderiv_le (h_seq_lip i) hdiff
      have hsq : √(1 + ‖fderiv ℝ (h_seq i) x‖ ^ 2) ≤ √(1 + (M : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        gcongr
      exact mul_le_mul hsq (hB_bound.2 _) (norm_nonneg _) (Real.sqrt_nonneg _)
    · have hzero : g (WithLp.toLp 2 (x, h_seq i x)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact hx ⟨WithLp.toLp 2 (x, h_seq i x), hmem, rfl⟩
      dsimp only [bound]
      rw [Set.indicator_of_notMem hx, hzero, mul_zero, norm_zero]
  · have hae_all : ∀ᵐ x ∂μ, ∀ i, DifferentiableAt ℝ (h_seq i) x :=
      ae_all_iff.mpr fun i => (h_seq_lip i).ae_differentiableAt (μ := μ)
    filter_upwards [hh_lip.ae_differentiableAt (μ := μ), hae_all] with x hdiff hdiff_seq
    have hfd_tend : Tendsto (fun i => fderiv ℝ (h_seq i) x) atTop (𝓝 (fderiv ℝ h x)) :=
      tendsto_fderiv_of_convex_tendsto h_seq_conv h_seq_lip h_seq_tendsto hdiff hdiff_seq
    have hsqrt_tend : Tendsto (fun i => √(1 + ‖fderiv ℝ (h_seq i) x‖ ^ 2)) atTop
        (𝓝 √(1 + ‖fderiv ℝ h x‖ ^ 2)) :=
      ((tendsto_const_nhds.add (hfd_tend.norm.pow 2))).sqrt
    have hg_tend : Tendsto (fun i => g (WithLp.toLp 2 (x, h_seq i x))) atTop
        (𝓝 (g (WithLp.toLp 2 (x, h x)))) := by
      have hpair : Tendsto (fun i => WithLp.toLp 2 (x, h_seq i x)) atTop
          (𝓝 (WithLp.toLp 2 (x, h x))) :=
        ((WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto).comp
          (tendsto_const_nhds.prodMk_nhds (h_seq_tendsto x))
      exact hg_cont.continuousAt.tendsto.comp hpair
    exact hsqrt_tend.mul hg_tend

end MO218935Proof

theorem OMA.solution : type_of% @OMA.S_mo_218935.main := by
  intro n hn K
  by_cases hfr : frontier (K : Set (EuclideanSpace ℝ (Fin n))) = ∅
  · refine ⟨fun _ => MO218935Proof.polyhedralCone ∅,
      fun _ => MO218935Proof.isPolyhedralCone_polyhedralCone _, fun f _ _ => ?_⟩
    have huniv : (MO218935Proof.polyhedralCone (∅ : Finset (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) = Set.univ := by
      ext x; simp [MO218935Proof.polyhedralCone]
    dsimp only
    rw [huniv, frontier_univ, hfr]
    exact tendsto_const_nhds
  · by_cases hint : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty
    · have hne_univ : (K : Set (EuclideanSpace ℝ (Fin n))) ≠ Set.univ := by
        intro huniv
        rw [huniv, frontier_univ] at hfr
        exact hfr rfl
      by_cases hn1 : n = 1
      · subst hn1
        exact MO218935Proof.approx_dim_one_of_nonempty_interior K hint hne_univ
      · have hn2 : 2 ≤ n := by omega
        exact MO218935Proof.approx_of_nonempty_interior_ge_two hn2 K hint hne_univ
    · have hint_empty : interior (K : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hint
      have hK_ne : (K : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, frontier_empty] at hfr
        exact hfr rfl
      exact MO218935Proof.approx_of_interior_empty hn K hK_ne hint_empty

