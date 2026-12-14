import OMAStatements.S_mo_396520

/- Crux. The compactly supported chain rule for a continuity equation
with a bounded continuous density and square-integrable weak derivatives.
For a one-dimensional Gaussian heat flow, Simpson quadrature at two pairs
of times and three regularization parameters agreed to within 8 × 10⁻¹¹.

compact_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [(volume : Measure E).IsAddHaarMeasure]
    [(volume : Measure (ℝ × E)).IsAddHaarMeasure]
    {ι : Type*} [Fintype ι]
    (e : ι → E) (u : ℝ × E → ℝ) (J G : ι → ℝ × E → ℝ)
    (c a t T M : ℝ) (hca : c < a) (hat : a ≤ t) (htT : t < T)
    (hu : Integrable u) (huM : ∀ p, |u p| ≤ M)
    (hucont : ContinuousOn u (Ioo c T ×ˢ univ))
    (hJ : ∀ i, Integrable (J i)) (hG : ∀ i, Integrable (G i))
    (hJ2 : ∀ i, Integrable (fun p => J i p ^ 2))
    (hG2 : ∀ i, Integrable (fun p => G i p ^ 2))
    (hwt : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo c T ×ˢ univ →
      (∫ p, u p * fderiv ℝ ψ p (1, 0)) =
        ∑ i, ∫ p, J i p * fderiv ℝ ψ p (0, e i))
    (hwx : ∀ i (ψ : ℝ × E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo c T ×ˢ univ →
      (∫ p, u p * fderiv ℝ ψ p (0, e i)) = -(∫ p, G i p * ψ p))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    (∫ x, χ x * β (u (t, x))) - (∫ x, χ x * β (u (a, x))) =
      -(∫ p, ∑ i, J i p *
        (fderiv ℝ χ p.2 (e i) * deriv β (u p) +
          χ p.2 * deriv (deriv β) (u p) * G i p) ∂
        ((volume.restrict (Ioc a t)).prod volume))
-/

open MeasureTheory Set Filter Function ContinuousLinearMap
open OMA.S_mo_396520
open scoped Topology Interval ContDiff NNReal Convolution

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private noncomputable def smooth (μ : Measure E) (k u : E → ℝ) : E → ℝ :=
  u ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] k

private theorem kernel_fderiv (u k : E → ℝ) (hu : LocallyIntegrable u μ)
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (p v : E) :
    fderiv ℝ (smooth μ k u) p v =
      -(∫ y, u y * fderiv ℝ (fun z => k (p - z)) y v ∂μ) := by
  have h (y : E) :
      fderiv ℝ (fun z => k (p - z)) y v = -(fderiv ℝ k (p - y) v) := by
    have hsub : HasFDerivAt (fun z => p - z) (-ContinuousLinearMap.id ℝ E) y := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using
        (hasFDerivAt_const p y).sub (hasFDerivAt_id y)
    have hk' := (hk.differentiable one_ne_zero (p - y)).hasFDerivAt.comp y hsub
    change fderiv ℝ (k ∘ fun z => p - z) y v = _
    rw [hk'.fderiv]
    simp
  rw [smooth, (hkc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu hk p).fderiv]
  rw [convolution_precompR_apply _ hu (hkc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero)]
  simp_rw [convolution_def, ContinuousLinearMap.mul_apply', h, mul_neg, integral_neg, neg_neg]

private theorem kernel_equation {ι : Type*} [Fintype ι]
    (u w : E → ℝ) (J : ι → E → ℝ) (v : E) (e : ι → E) (Ω : Set E)
    (hu : LocallyIntegrable u μ) (hJ : ∀ i, LocallyIntegrable (J i) μ)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ y, u y * fderiv ℝ ψ y v ∂μ) =
        -(∫ y, w y * ψ y ∂μ) + ∑ i, ∫ y, J i y * fderiv ℝ ψ y (e i) ∂μ)
    (k : E → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (p : E) (hp : tsupport (fun y => k (p - y)) ⊆ Ω) :
    fderiv ℝ (smooth μ k u) p v =
      smooth μ k w p + ∑ i, fderiv ℝ (smooth μ k (J i)) p (e i) := by
  have hψ : ContDiff ℝ ∞ (fun y => k (p - y)) :=
    hk.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun y => k (p - y)) :=
    hkc.comp_homeomorph (Homeomorph.subLeft p)
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by simp)
  rw [kernel_fderiv u k hu hk1 hkc, hweak _ hψ hψc hp, neg_add, neg_neg]
  simp_rw [kernel_fderiv _ _ (hJ _) hk1 hkc]
  rw [Finset.sum_neg_distrib]
  rfl

end
private theorem integral_tendsto_of_moving_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F B : ℕ → X → ℝ} {f b : X → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hB : ∀ n, Integrable (B n) μ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B n x)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 (b x)))
    (hBint : Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 (∫ x, b x ∂μ))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hbn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ B n x := fun n =>
    (hbound n).mono fun x hx => (norm_nonneg _).trans hx
  have hbn' : ∀ᵐ x ∂μ, ∀ n, 0 ≤ B n x := ae_all_iff.mpr hbn
  have hb0 : ∀ᵐ x ∂μ, 0 ≤ b x := by
    filter_upwards [hbn', hlim] with x hn hx
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hx hn
  have hfbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x := by
    filter_upwards [ae_all_iff.mpr hbound, hf, hlim] with x hn hx hy
    exact le_of_tendsto_of_tendsto' hx.norm hy hn
  let C : ℕ → X → ℝ := fun n x => min (B n x) (b x)
  have hCnorm (n : ℕ) : ∀ᵐ x ∂μ, ‖C n x‖ ≤ b x := by
    filter_upwards [hbn n, hb0] with x hx hy
    rw [Real.norm_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hCmeas (n : ℕ) : AEStronglyMeasurable (C n) μ :=
    ((hB n).aemeasurable.min hb.aemeasurable).aestronglyMeasurable
  have hC (n : ℕ) : Integrable (C n) μ := hb.mono' (hCmeas n) (hCnorm n)
  have hCint : Tendsto (fun n => ∫ x, C n x ∂μ) atTop (𝓝 (∫ x, b x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence b hCmeas hb hCnorm
    filter_upwards [hlim] with x hx
    simpa using hx.min (tendsto_const_nhds (x := b x))
  let G : ℕ → X → ℝ := fun n x => min (max (F n x) (-b x)) (b x)
  have hGnorm (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖ ≤ b x := by
    filter_upwards [hb0] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hGmeas (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    (((hF n).aemeasurable.max hb.aemeasurable.neg).min hb.aemeasurable).aestronglyMeasurable
  have hG (n : ℕ) : Integrable (G n) μ := hb.mono' (hGmeas n) (hGnorm n)
  have hGint : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence b hGmeas hb hGnorm
    filter_upwards [hf, hfbound] with x hx hy
    rw [Real.norm_eq_abs, abs_le] at hy
    simpa only [max_eq_left hy.1, min_eq_left hy.2] using
      (hx.max (tendsto_const_nhds (x := -b x))).min (tendsto_const_nhds (x := b x))
  have hError (n : ℕ) :
      ‖(∫ x, F n x ∂μ) - (∫ x, G n x ∂μ)‖ ≤
        (∫ x, B n x ∂μ) - (∫ x, C n x ∂μ) := by
    rw [← integral_sub ((hB n).mono' (hF n) (hbound n)) (hG n),
      ← integral_sub (hB n) (hC n)]
    apply norm_integral_le_of_norm_le ((hB n).sub (hC n))
    filter_upwards [hbound n, hb0] with x hx hx0
    rw [Real.norm_eq_abs, abs_le] at hx
    change |F n x - min (max (F n x) (-b x)) (b x)| ≤ B n x - min (B n x) (b x)
    by_cases hbelow : F n x ≤ -b x
    · rw [max_eq_right hbelow, min_eq_left (by linarith), abs_of_nonpos (by linarith)]
      have := min_le_right (B n x) (b x)
      linarith [hx.1]
    · rw [max_eq_left (le_of_not_ge hbelow)]
      by_cases habove : F n x ≤ b x
      · rw [min_eq_left habove, sub_self, abs_zero]
        exact sub_nonneg.mpr (min_le_left _ _)
      · rw [min_eq_right (le_of_not_ge habove), abs_of_nonneg (by linarith)]
        have := min_le_right (B n x) (b x)
        linarith [hx.2]
  have hzero : Tendsto
      (fun n => (∫ x, F n x ∂μ) - (∫ x, G n x ∂μ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm hError
    simpa using hBint.sub hCint
  simpa using hzero.add hGint

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private noncomputable def kernelBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (2 * (n + 1 : ℝ))
  rOut := 1 / (n + 1 : ℝ)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]

private theorem kernel_radii :
    Tendsto (fun n : ℕ => (kernelBump (E := E) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem smooth_bump_eq (n : ℕ) (f : E → ℝ) :
    smooth μ ((kernelBump n).normed μ) f =
      ((kernelBump n).normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  funext p
  rw [smooth, convolution_def, convolution_eq_swap]
  simp only [ContinuousLinearMap.mul_apply', lsmul_apply, smul_eq_mul, mul_comm]

private theorem smooth_bump_tendsto_ae (f : E → ℝ) (hf : LocallyIntegrable f μ) :
    ∀ᵐ p ∂μ, Tendsto (fun n => smooth μ ((kernelBump n).normed μ) f p)
      atTop (𝓝 (f p)) := by
  simp_rw [smooth_bump_eq]
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (K := 2) kernel_radii (Eventually.of_forall fun n => ?_) hf
  change (1 / ((n : ℝ) + 1)) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  rfl

private theorem smooth_bump_tendsto_at (f : E → ℝ) (hf : LocallyIntegrable f μ)
    (p : E) (hp : ContinuousAt f p) :
    Tendsto (fun n => smooth μ ((kernelBump n).normed μ) f p) atTop (𝓝 (f p)) := by
  simp_rw [smooth_bump_eq]
  apply ContDiffBump.convolution_tendsto_right kernel_radii
    (Eventually.of_forall fun _ => hf.aestronglyMeasurable) _ tendsto_const_nhds
  exact (show Tendsto f (𝓝 p) (𝓝 (f p)) from hp).comp tendsto_snd

private theorem smooth_integrable (k f : E → ℝ) (hk : Integrable k μ)
    (hf : Integrable f μ) : Integrable (smooth μ k f) μ :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk

private theorem integral_smooth (k f : E → ℝ) (hk : Integrable k μ)
    (hf : Integrable f μ) (hkmass : (∫ x, k x ∂μ) = 1) :
    (∫ p, smooth μ k f p ∂μ) = ∫ p, f p ∂μ := by
  simp [smooth, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hk, hkmass]

private theorem smooth_translate_integrable (k f : E → ℝ) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hf : LocallyIntegrable f μ) (p : E) :
    Integrable (fun y => f y * k (p - y)) μ :=
  hkc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hk p

private theorem smooth_bound (k f : E → ℝ) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hkn : ∀ x, 0 ≤ k x)
    (hkmass : (∫ x, k x ∂μ) = 1) (hf : LocallyIntegrable f μ)
    (M : ℝ) (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) (p : E) :
    |smooth μ k f p| ≤ M := by
  have hkt : Integrable (fun y => k (p - y)) μ := by
    simpa only [one_mul] using smooth_translate_integrable k (fun _ => 1) hk hkc
      (locallyIntegrable_const 1) p
  calc
    _ ≤ ∫ y, M * k (p - y) ∂μ := by
      change |∫ y, f y * k (p - y) ∂μ| ≤ _
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hkt.const_mul M)
      filter_upwards [hfM] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkn _)]
      exact mul_le_mul_of_nonneg_right hy (hkn _)
    _ = M := by
      rw [integral_const_mul, integral_sub_left_eq_self, hkmass, mul_one]

private theorem smooth_sq_le (k f : E → ℝ) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hkn : ∀ x, 0 ≤ k x)
    (hkmass : (∫ x, k x ∂μ) = 1) (hf : LocallyIntegrable f μ)
    (hf2 : LocallyIntegrable (fun y => f y ^ 2) μ) (p : E) :
    smooth μ k f p ^ 2 ≤ smooth μ k (fun y => f y ^ 2) p := by
  let m := smooth μ k f p
  have hkt : Integrable (fun y => k (p - y)) μ := by
    simpa only [one_mul] using smooth_translate_integrable k (fun _ => 1) hk hkc
      (locallyIntegrable_const 1) p
  have ht := smooth_translate_integrable k f hk hkc hf p
  have ht2 := smooth_translate_integrable k (fun y => f y ^ 2) hk hkc hf2 p
  have hnorm : (∫ y, k (p - y) ∂μ) = 1 := by
    rw [integral_sub_left_eq_self, hkmass]
  calc
    m ^ 2 = ∫ y, (2 * m) * (f y * k (p - y)) - m ^ 2 * k (p - y) ∂μ := by
      rw [integral_sub (ht.const_mul _) (hkt.const_mul _), integral_const_mul,
        integral_const_mul, hnorm]
      change m ^ 2 = (2 * m) * m - m ^ 2 * 1
      ring
    _ ≤ smooth μ k (fun y => f y ^ 2) p :=
      integral_mono ((ht.const_mul _).sub (hkt.const_mul _)) ht2 fun y => by
        have hh := mul_nonneg (sq_nonneg (f y - m)) (hkn (p - y))
        change (2 * m) * (f y * k (p - y)) - m ^ 2 * k (p - y) ≤ f y ^ 2 * k (p - y)
        nlinarith only [hh]

end
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure]

private theorem slice_space_fderiv {U : ℝ × E → ℝ} {s : ℝ} {x : E}
    (hU : DifferentiableAt ℝ U (s, x)) :
    fderiv ℝ (fun y => U (s, y)) x =
      (fderiv ℝ U (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hin : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    convert (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x) using 1 <;> rfl
  exact (hU.hasFDerivAt.comp x hin).fderiv

private theorem slice_time_deriv {U : ℝ × E → ℝ} {s : ℝ} {x : E}
    (hU : DifferentiableAt ℝ U (s, x)) :
    HasDerivAt (fun r => U (r, x)) (fderiv ℝ U (s, x) (1, 0)) s := by
  have hin : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact hU.hasFDerivAt.comp_hasDerivAt s hin

private theorem slab_integrable_of_support (a t : ℝ) (K : Set E) (hK : IsCompact K)
    (F : ℝ × E → ℝ) (hF : Continuous F) (hFK : ∀ s x, x ∉ K → F (s, x) = 0) :
    Integrable F ((volume.restrict (Ioc a t)).prod volume) := by
  let μ : Measure (ℝ × E) := (volume.restrict (Ioc a t)).prod volume
  have hμ : μ.restrict (univ ×ˢ K) = volume.restrict (Ioc a t ×ˢ K) := by
    have hvol : (volume : Measure (ℝ × E)).restrict (Ioc a t ×ˢ univ) = μ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [← hvol, Measure.restrict_restrict (MeasurableSet.univ.prod hK.measurableSet)]
    simp [Set.prod_inter_prod]
  have hF' : IntegrableOn F (Ioc a t ×ˢ K) volume :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hF'' : IntegrableOn F (univ ×ˢ K) μ := by rwa [IntegrableOn, hμ]
  exact hF''.integrable_of_forall_notMem_eq_zero
    (fun ⟨s, x⟩ hx => hFK s x (by simpa using hx))

private theorem smooth_chain_on_slab {ι : Type*} [Fintype ι]
    (e : ι → E) (U : ℝ × E → ℝ) (J : ι → ℝ × E → ℝ)
    (β : ℝ → ℝ) (χ : E → ℝ) (a t : ℝ) (hat : a ≤ t)
    (hU : ContDiff ℝ 2 U) (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hβ : ContDiff ℝ 2 β) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hPDE : ∀ s ∈ Icc a t, ∀ x ∈ tsupport χ,
      fderiv ℝ U (s, x) (1, 0) = ∑ i, fderiv ℝ (J i) (s, x) (0, e i)) :
    (∫ x, χ x * β (U (t, x))) - (∫ x, χ x * β (U (a, x))) =
      -(∫ s in a..t, ∫ x, ∑ i, J i (s, x) *
        fderiv ℝ (fun y => χ y * deriv β (U (s, y))) x (e i)) := by
  let W : ℝ × E → ℝ := fun p => χ p.2 * deriv β (U p)
  have hW : ContDiff ℝ 1 W :=
    (hχ.comp contDiff_snd).mul ((hβ.deriv').comp (hU.of_le (by norm_num)))
  let T : ℝ × E → ℝ := fun p => W p * fderiv ℝ U p (1, 0)
  let D : ℝ × E → ℝ := fun p => W p * ∑ i, fderiv ℝ (J i) p (0, e i)
  have hT : Continuous T :=
    hW.continuous.mul ((hU.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hTi := slab_integrable_of_support a t (tsupport χ) hχc.isCompact T hT
    (fun s x hx => by simp [T, W, image_eq_zero_of_notMem_tsupport hx])
  have hTD (s : ℝ) (hs : s ∈ Icc a t) (x : E) : T (s, x) = D (s, x) := by
    by_cases hx : x ∈ tsupport χ
    · simp only [T, D, hPDE s hs x hx]
    · simp [T, D, W, image_eq_zero_of_notMem_tsupport hx]
  have hFTC (x : E) : (∫ s in a..t, T (s, x)) =
      χ x * β (U (t, x)) - χ x * β (U (a, x)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (by
      exact (hT.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a t)
    intro s hs
    have hUs := slice_time_deriv (x := x) (hU.differentiable (by norm_num) (s, x))
    have hβs := (hβ.differentiable (by norm_num) (U (s,x))).hasDerivAt.comp s hUs
    simpa only [W, T, Function.comp_apply, mul_assoc] using hβs.const_mul (χ x)
  let L : ℝ → E → ℝ := fun s x => χ x * β (U (s, x))
  have hL (s : ℝ) : Integrable (L s) :=
    ((hχ.continuous.mul (hβ.continuous.comp (hU.continuous.comp
      (continuous_const.prodMk continuous_id)))) : Continuous (L s)).integrable_of_hasCompactSupport
      hχc.mul_right
  have hWc (s : ℝ) : HasCompactSupport (fun x => W (s, x)) := hχc.mul_right
  have hIbp (s : ℝ) : (∫ x, D (s, x)) =
      -(∫ x, ∑ i, J i (s, x) * fderiv ℝ (fun y => W (s, y)) x (e i)) := by
    have hWs : ContDiff ℝ 1 (fun x => W (s, x)) :=
      hW.comp (contDiff_const.prodMk contDiff_id)
    have hJs (i : ι) : ContDiff ℝ 1 (fun x => J i (s, x)) :=
      (hJ i).comp (contDiff_const.prodMk contDiff_id)
    have hJd (i : ι) (x : E) :
        fderiv ℝ (fun y => J i (s, y)) x (e i) =
          fderiv ℝ (J i) (s, x) (0, e i) := by
      rw [slice_space_fderiv ((hJ i).differentiable one_ne_zero (s, x))]
      rfl
    have hi₁ (i : ι) : Integrable (fun x => W (s, x) *
        fderiv ℝ (fun y => J i (s, y)) x (e i)) :=
      (hWs.continuous.mul (((hJs i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hWc s).mul_right
    have hi₂ (i : ι) : Integrable (fun x =>
        fderiv ℝ (fun y => W (s, y)) x (e i) * J i (s, x)) :=
      (((hWs.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hJs i).continuous).integrable_of_hasCompactSupport
        ((hWc s).fderiv_apply (𝕜 := ℝ) (e i)).mul_right
    have hi₃ (i : ι) : Integrable (fun x => W (s, x) * J i (s, x)) :=
      (hWs.continuous.mul (hJs i).continuous).integrable_of_hasCompactSupport (hWc s).mul_right
    have hparts (i : ι) :
        (∫ x, W (s, x) * fderiv ℝ (fun y => J i (s, y)) x (e i)) =
          -(∫ x, fderiv ℝ (fun y => W (s, y)) x (e i) * J i (s, x)) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi₂ i) (hi₁ i) (hi₃ i)
        (fun x _ => hWs.differentiable one_ne_zero x)
        (fun x _ => (hJs i).differentiable one_ne_zero x)
    unfold D
    simp_rw [← hJd, Finset.mul_sum, mul_comm (J _ _)]
    rw [integral_finsetSum _ (fun i _ => hi₁ i),
      integral_finsetSum _ (fun i _ => hi₂ i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hparts i
  rw [← integral_sub (hL t) (hL a)]
  simp only [L]
  simp_rw [← hFTC, intervalIntegral.integral_of_le hat]
  rw [← integral_integral_swap hTi, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change (∫ x, T (s, x)) = -(∫ x, ∑ i, J i (s, x) *
    fderiv ℝ (fun y => W (s, y)) x (e i))
  rw [← hIbp s]
  exact integral_congr_ae (ae_of_all _ (hTD s ⟨hs.1.le, hs.2⟩))

end
private noncomputable def spatialBasis {d : ℕ} (i : Fin d) : Space d :=
  PiLp.single 2 i 1

private theorem inner_gradient_sum {d : ℕ} (φ : Space d → ℝ) (x v : Space d) :
    inner ℝ v (gradient φ x) = ∑ i : Fin d, v i * fderiv ℝ φ x (spatialBasis i) := by
  rw [inner_gradient_right]
  change (fderiv ℝ φ x) v = _
  have h := (PiLp.basisFun 2 ℝ (Fin d)).sum_repr v
  simp only [PiLp.basisFun_repr, PiLp.basisFun_apply] at h
  conv_lhs => rw [← h]
  simp only [map_sum, map_smul, smul_eq_mul, spatialBasis]

private theorem spatial_fderiv_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ × E → F} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun p : ℝ × E => fderiv ℝ (fun y => U (p.1, y)) p.2) := by
  have heq : (fun p : ℝ × E => fderiv ℝ (fun y => U (p.1, y)) p.2) =
      fun p => (fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    funext p
    have hin : HasFDerivAt (fun y : E => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
      convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
    exact ((hU.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.2 hin).fderiv
  rw [heq]
  exact (hU.fderiv_right (by simp)).clm_comp contDiff_const

private theorem parabolicTest_of_contDiff {d : ℕ} {ψ : ℝ × Space d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ParabolicTest (fun s x => ψ (s, x)) := by
  have hspace := spatial_fderiv_contDiff hψ
  have hspace2 := spatial_fderiv_contDiff hspace
  have htime : (fun p : ℝ × Space d => deriv (fun r => ψ (r, p.2)) p.1) =
      fun p => fderiv ℝ ψ p (1, 0) := by
    funext p
    exact (slice_time_deriv (hψ.differentiable (by simp) (p.1, p.2))).deriv
  refine ⟨hψ.continuous.continuousOn, fun s _ => ?_, fun x => ?_,
    hspace.continuous.continuousOn, hspace2.continuous.continuousOn, ?_,
    ⟨Prod.snd '' tsupport ψ, hψc.isCompact.image continuous_snd, ?_⟩⟩
  · exact (contDiff_infty.mp hψ 2).comp (contDiff_const.prodMk contDiff_id)
  · exact ((hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableOn
  · rw [htime]
    exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  · intro s hs x hx
    exact ⟨(s,x), subset_tsupport ψ hx, rfl⟩

private theorem integrable_mul_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (U φ : E → ℝ) (hU : Integrable U μ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => U x * φ x) μ := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ
  refine (hU.norm.mul_const M).mono' (hU.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

private theorem weak_time_on_slab {d : ℕ} {ρ : ℝ → Space d → ℝ}
    {v : ℝ → Space d → Space d} (hweak : WeakEquation ρ v)
    {c T : ℝ} (hc : 0 < c) (hcT : c < T)
    (hu : Integrable (fun p : ℝ × Space d => ρ p.1 p.2) (SlabMeasure d T))
    (hJ : ∀ i : Fin d, Integrable (fun p : ℝ × Space d => ρ p.1 p.2 * v p.1 p.2 i)
      (SlabMeasure d T))
    (ψ : ℝ × Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo c T ×ˢ univ) :
    (∫ p, ρ p.1 p.2 * fderiv ℝ ψ p (1, 0) ∂SlabMeasure d T) =
      ∑ i : Fin d, ∫ p, (ρ p.1 p.2 * v p.1 p.2 i) *
        fderiv ℝ ψ p (0, spatialBasis i) ∂SlabMeasure d T := by
  let P : ℝ × Space d → ℝ := fun p => ρ p.1 p.2 * fderiv ℝ ψ p (1, 0)
  let Q : Fin d → (ℝ × Space d) → ℝ := fun i p =>
    (ρ p.1 p.2 * v p.1 p.2 i) * fderiv ℝ ψ p (0, spatialBasis i)
  have hP : Integrable P (SlabMeasure d T) :=
    integrable_mul_test _ _ hu ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψc.fderiv_apply (𝕜 := ℝ) _)
  have hQ (i : Fin d) : Integrable (Q i) (SlabMeasure d T) :=
    integrable_mul_test _ _ (hJ i) ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψc.fderiv_apply (𝕜 := ℝ) _)
  let F : ℝ × Space d → ℝ := fun p => P p - ∑ i, Q i p
  have hF : Integrable F (SlabMeasure d T) := hP.sub (integrable_finsetSum _ fun i _ => hQ i)
  have hcomp (s : ℝ) (x : Space d) :
      (deriv (fun r => ψ (r, x)) s - inner ℝ (v s x) (gradient (fun y => ψ (s, y)) x)) *
        ρ s x = F (s, x) := by
    rw [(slice_time_deriv (hψ.differentiable (by simp) (s, x))).deriv, inner_gradient_sum]
    simp only [F, P, Q, slice_space_fderiv (hψ.differentiable (by simp) (s, x)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, sub_mul, Finset.sum_mul]
    ring_nf
  have hψ0 (s : ℝ) (hs : s ∉ Ioo c T) (x : Space d) : ψ (s, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => hs (hψs hx).1)
  have hF0 (s : ℝ) (hs : s ∉ Ioo c T) (x : Space d) : F (s, x) = 0 := by
    have hd : fderiv ℝ ψ (s, x) = 0 :=
      fderiv_of_notMem_tsupport ℝ fun hx => hs (hψs hx).1
    simp [F, P, Q, hd]
  have hlim := hweak T (hc.trans hcT) _ (parabolicTest_of_contDiff hψ hψc)
  simp only [hcomp, hψ0 T (by simp), hψ0 0 (by simp [not_lt.mpr hc.le]), zero_mul, integral_zero,
    sub_self] at hlim
  have hi : IntervalIntegrable (fun s => ∫ x, F (s, x)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hc.trans hcT).le).2
      hF.integral_prod_left
  have hconst : Tendsto (fun ε : ℝ => ∫ s in ε..T, ∫ x, F (s, x)) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..T, ∫ x, F (s, x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, (Iio_mem_nhds hc : Iio c ∈ 𝓝 (0 : ℝ)) |> nhdsWithin_le_nhds]
      with ε hε hεc
    have hε0 : 0 < ε := hε
    have hεT : ε < T := hεc.trans hcT
    have hzero : (∫ s in (0 : ℝ)..ε, ∫ x, F (s,x)) = 0 := by
      rw [intervalIntegral.integral_of_le hε0.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        simp [hF0 s (notMem_Ioo_of_le (hs.2.trans hεc.le))]
    have h1 : IntervalIntegrable (fun s => ∫ x, F (s,x)) volume 0 ε :=
      hi.mono_set (by
        rw [uIcc_of_le hε0.le, uIcc_of_le (hc.trans hcT).le]
        exact Icc_subset_Icc_right hεT.le)
    have h2 : IntervalIntegrable (fun s => ∫ x, F (s,x)) volume ε T :=
      hi.mono_set (by
        rw [uIcc_of_le hεT.le, uIcc_of_le (hc.trans hcT).le]
        exact Icc_subset_Icc_left hε0.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    simpa only [hzero, zero_add] using hsplit.symm
  have hzero : (∫ s in (0 : ℝ)..T, ∫ x, F (s,x)) = 0 :=
    tendsto_nhds_unique hconst hlim
  rw [intervalIntegral.integral_of_le (hc.trans hcT).le, ← integral_prod F hF] at hzero
  change (∫ p, (P p - ∑ i, Q i p) ∂SlabMeasure d T) = 0 at hzero
  rw [integral_sub hP (integrable_finsetSum _ fun i _ => hQ i),
    integral_finsetSum _ (fun i _ => hQ i)] at hzero
  exact sub_eq_zero.mp hzero

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure]
  [(volume : Measure (ℝ × E)).IsAddHaarMeasure]

omit [(volume : Measure (ℝ × E)).IsAddHaarMeasure] in
private theorem slab_as_product_restrict (a t : ℝ) :
    ((volume.restrict (Ioc a t)).prod volume : Measure (ℝ × E)) =
      volume.restrict (Ioc a t ×ˢ univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem kernel_test_support (c a t T : ℝ)
    (ha : c < a) (ht : t < T) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc a t, ∀ x : E,
      tsupport (fun p : ℝ × E => (kernelBump n).normed volume ((s, x) - p)) ⊆
        Ioo c T ×ˢ univ := by
  have hδ : 0 < min (a - c) (T - t) := lt_min (by linarith) (by linarith)
  filter_upwards [(kernel_radii (E := ℝ × E)).eventually (gt_mem_nhds hδ)]
    with n hn s hs x p hp
  have htsp : ‖(s, x) - p‖ ≤ (kernelBump (E := ℝ × E) n).rOut := by
    have hpre : tsupport (fun p : ℝ × E => (kernelBump n).normed volume ((s, x) - p)) ⊆
        (fun p : ℝ × E => (s, x) - p) ⁻¹' tsupport ((kernelBump (E := ℝ × E) n).normed volume) := by
      apply closure_minimal _ (isClosed_tsupport _ |>.preimage (continuous_const.sub continuous_id))
      intro z hz
      exact subset_tsupport _ hz
    have hp' := hpre hp
    simpa [ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] using hp'
  have htsp1 : |s - p.1| ≤ (kernelBump (E := ℝ × E) n).rOut := by
    exact (le_max_left _ _).trans htsp
  have hh := abs_le.mp htsp1
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · linarith [lt_of_lt_of_le hn (min_le_left (a-c) (T-t)), hs.1, hh.2]
  · linarith [lt_of_lt_of_le hn (min_le_right (a-c) (T-t)), hs.2, hh.1]

set_option maxHeartbeats 1600000 in
private theorem compact_chain {ι : Type*} [Fintype ι]
    (e : ι → E) (u : ℝ × E → ℝ) (J G : ι → ℝ × E → ℝ)
    (c a t T M : ℝ) (hca : c < a) (hat : a ≤ t) (htT : t < T)
    (hu : Integrable u) (huM : ∀ p, |u p| ≤ M)
    (hucont : ContinuousOn u (Ioo c T ×ˢ univ))
    (hJ : ∀ i, Integrable (J i)) (hG : ∀ i, Integrable (G i))
    (hJ2 : ∀ i, Integrable (fun p => J i p ^ 2))
    (hG2 : ∀ i, Integrable (fun p => G i p ^ 2))
    (hwt : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo c T ×ˢ univ →
      (∫ p, u p * fderiv ℝ ψ p (1, 0)) =
        ∑ i, ∫ p, J i p * fderiv ℝ ψ p (0, e i))
    (hwx : ∀ i (ψ : ℝ × E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo c T ×ˢ univ →
      (∫ p, u p * fderiv ℝ ψ p (0, e i)) = -(∫ p, G i p * ψ p))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    (∫ x, χ x * β (u (t, x))) - (∫ x, χ x * β (u (a, x))) =
      -(∫ p, ∑ i, J i p *
        (fderiv ℝ χ p.2 (e i) * deriv β (u p) +
          χ p.2 * deriv (deriv β) (u p) * G i p) ∂
        ((volume.restrict (Ioc a t)).prod volume)) := by
  let k (n : ℕ) : ℝ × E → ℝ := (kernelBump n).normed volume
  let U (n : ℕ) := smooth volume (k n) u
  let Jn (n : ℕ) (i : ι) := smooth volume (k n) (J i)
  let Gn (n : ℕ) (i : ι) := smooth volume (k n) (G i)
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := ContDiffBump.contDiff_normed _
  have hkc (n : ℕ) : HasCompactSupport (k n) := ContDiffBump.hasCompactSupport_normed _
  have hk0 (n : ℕ) (p : ℝ × E) : 0 ≤ k n p := ContDiffBump.nonneg_normed _ _
  have hk1 (n : ℕ) : (∫ p, k n p) = 1 := ContDiffBump.integral_normed _
  have hki (n : ℕ) : Integrable (k n) :=
    (hk n).continuous.integrable_of_hasCompactSupport (hkc n)
  have hUk (n : ℕ) : ContDiff ℝ ∞ (U n) :=
    (hkc n).contDiff_convolution_right _ hu.locallyIntegrable (hk n)
  have hJk (n : ℕ) (i : ι) : ContDiff ℝ ∞ (Jn n i) :=
    (hkc n).contDiff_convolution_right _ (hJ i).locallyIntegrable (hk n)
  have hGk (n : ℕ) (i : ι) : ContDiff ℝ ∞ (Gn n i) :=
    (hkc n).contDiff_convolution_right _ (hG i).locallyIntegrable (hk n)
  have hUM (n : ℕ) (p : ℝ × E) : |U n p| ≤ M :=
    smooth_bound (μ := volume) (k n) u (hk n).continuous (hkc n) (hk0 n) (hk1 n)
      hu.locallyIntegrable M (Eventually.of_forall huM) p
  let K := tsupport χ
  let B := Ioc a t ×ˢ K
  let μat : Measure (ℝ × E) := (volume.restrict (Ioc a t)).prod volume
  have hBm : MeasurableSet B := measurableSet_Ioc.prod (isClosed_tsupport χ).measurableSet
  have hBi : Integrable (B.indicator fun _ => (1 : ℝ)) :=
    integrable_indicator_iff hBm |>.2 <|
      continuous_const.continuousOn.integrableOn_compact
        (isCompact_Icc.prod hχc.isCompact) |>.mono_set
          (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hderivβ : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ'' : Continuous (deriv (deriv β)) := hderivβ.continuous_deriv_one
  obtain ⟨N, hN⟩ := (isCompact_Icc.image hβ.continuous).isBounded.exists_norm_le
  obtain ⟨N₁, hN₁⟩ := (isCompact_Icc.image hderivβ.continuous :
      IsCompact (deriv β '' Icc (-M) M)).isBounded.exists_norm_le
  obtain ⟨N₂, hN₂⟩ := (isCompact_Icc.image hβ'' :
      IsCompact (deriv (deriv β) '' Icc (-M) M)).isBounded.exists_norm_le
  have hβN (z : ℝ) (hz : |z| ≤ M) : ‖β z‖ ≤ N :=
    hN _ ⟨z, abs_le.mp hz, rfl⟩
  have hβN₁ (z : ℝ) (hz : |z| ≤ M) : ‖deriv β z‖ ≤ N₁ :=
    hN₁ _ ⟨z, abs_le.mp hz, rfl⟩
  have hβN₂ (z : ℝ) (hz : |z| ≤ M) : ‖deriv (deriv β) z‖ ≤ N₂ :=
    hN₂ _ ⟨z, abs_le.mp hz, rfl⟩
  let P (i : ι) (v j g : (ℝ × E) → ℝ) (p : ℝ × E) :=
    j p * (fderiv ℝ χ p.2 (e i) * deriv β (v p) +
      χ p.2 * deriv (deriv β) (v p) * g p)
  have hχ0 (x : E) (hx : x ∉ K) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hχd0 (x : E) (hx : x ∉ K) : fderiv ℝ χ x = 0 :=
    fderiv_of_notMem_tsupport ℝ hx
  have hP0 (i : ι) (v j g : (ℝ × E) → ℝ) (p : ℝ × E) (hp : p.2 ∉ K) :
      P i v j g p = 0 := by simp [P, hχ0 _ hp, hχd0 _ hp]
  have hKB : μat.restrict (univ ×ˢ K) = volume.restrict B := by
    change (((volume.restrict (Ioc a t)).prod volume).restrict (univ ×ˢ K)) = _
    rw [slab_as_product_restrict, Measure.restrict_restrict
      (MeasurableSet.univ.prod (isClosed_tsupport χ).measurableSet)]
    simp [B, K, Set.prod_inter_prod]
  have hrestrict (i : ι) (v j g : (ℝ × E) → ℝ) :
      (∫ p, B.indicator (P i v j g) p) = ∫ p, P i v j g p ∂μat := by
    rw [integral_indicator hBm, ← hKB]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => hP0 i v j g p (by simpa using hp))
  have hEnd (s : ℝ) (hs : s ∈ Ioo c T) :
      Tendsto (fun n => ∫ x, χ x * β (U n (s, x))) atTop
        (𝓝 (∫ x, χ x * β (u (s, x)))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖χ x‖ * N)
    · intro n
      exact (hχ.continuous.mul (hβ.continuous.comp ((hUk n).continuous.comp
        (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · exact (hχ.continuous.norm.integrable_of_hasCompactSupport hχc.norm).mul_const N
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hβN _ (hUM n _)) (norm_nonneg _)
    · exact Eventually.of_forall fun x =>
        ((hβ.continuous.tendsto _).comp (smooth_bump_tendsto_at u hu.locallyIntegrable (s,x)
          (hucont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            ⟨hs, Set.mem_univ _⟩)))).const_mul (χ x)
  have hsq (i : ι) (f : (ℝ × E) → ℝ) (hf : Integrable f)
      (hf2 : Integrable (fun p => f p ^ 2)) (n : ℕ) (p : ℝ × E) :
      smooth volume (k n) f p ^ 2 ≤ smooth volume (k n) (fun p => f p ^ 2) p :=
    smooth_sq_le (k n) f (hk n).continuous (hkc n) (hk0 n) (hk1 n)
      hf.locallyIntegrable hf2.locallyIntegrable p
  have hInt (i : ι) : (∀ n, Integrable (P i (U n) (Jn n i) (Gn n i)) μat) ∧
      Integrable (P i u (J i) (G i)) μat ∧
      Tendsto (fun n => ∫ p, P i (U n) (Jn n i) (Gn n i) p ∂μat) atTop
        (𝓝 (∫ p, P i u (J i) (G i) p ∂μat)) := by
    obtain ⟨L, hL⟩ := hχc.exists_bound_of_continuous hχ.continuous
    have hc' : Continuous (fun x => fderiv ℝ χ x (e i)) :=
      (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨L', hL'⟩ := (hχc.fderiv_apply (𝕜 := ℝ) (e i)).exists_bound_of_continuous hc'
    let C := |L * N₂| + |L' * N₁|
    have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hbound (v j g : (ℝ × E) → ℝ) (hv : ∀ p, |v p| ≤ M) (p : ℝ × E) :
        ‖P i v j g p‖ ≤ C * (j p ^ 2 + g p ^ 2 + 1) := by
      have hα : ‖fderiv ℝ χ p.2 (e i) * deriv β (v p)‖ ≤ |L' * N₁| := by
        rw [norm_mul]
        exact (mul_le_mul (hL' _) (hβN₁ _ (hv _)) (norm_nonneg _)
          ((norm_nonneg (fderiv ℝ χ p.2 (e i))).trans (hL' p.2))).trans (le_abs_self _)
      have hγ : ‖χ p.2 * deriv (deriv β) (v p)‖ ≤ |L * N₂| := by
        rw [norm_mul]
        exact (mul_le_mul (hL _) (hβN₂ _ (hv _)) (norm_nonneg _)
          ((norm_nonneg (χ p.2)).trans (hL p.2))).trans (le_abs_self _)
      have hj : ‖j p‖ ^ 2 = j p ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have hg : ‖g p‖ ^ 2 = g p ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h1 : ‖j p‖ ≤ j p ^ 2 + g p ^ 2 + 1 := by
        nlinarith only [sq_nonneg (‖j p‖ - 1), hj, sq_nonneg (g p)]
      have h2 : ‖j p‖ * ‖g p‖ ≤ j p ^ 2 + g p ^ 2 + 1 := by
        nlinarith only [sq_nonneg (‖j p‖ - ‖g p‖), hj, hg, sq_nonneg (j p), sq_nonneg (g p)]
      calc
        _ ≤ |L' * N₁| * ‖j p‖ + |L * N₂| * (‖j p‖ * ‖g p‖) := by
          unfold P
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
          rw [norm_mul (χ p.2 * deriv (deriv β) (v p)) (g p), mul_add]
          have hα' := mul_le_mul_of_nonneg_left hα (norm_nonneg (j p))
          have hγ' := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hγ (norm_nonneg (g p))) (norm_nonneg (j p))
          convert add_le_add hα' hγ' using 1 <;> ring
        _ ≤ _ := by
          rw [show C = |L' * N₁| + |L * N₂| from add_comm _ _, add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    let JS := fun p => J i p ^ 2
    let GS := fun p => G i p ^ 2
    let W n := fun p => C * (smooth volume (k n) JS p + smooth volume (k n) GS p +
      B.indicator (fun _ => (1 : ℝ)) p)
    let w := fun p => C * (JS p + GS p + B.indicator (fun _ => (1 : ℝ)) p)
    have hW (n : ℕ) : Integrable (W n) := ((smooth_integrable _ _ (hki n) (hJ2 i)).add
      (smooth_integrable _ _ (hki n) (hG2 i)) |>.add hBi).const_mul C
    have hw : Integrable w := (((hJ2 i).add (hG2 i)).add hBi).const_mul C
    have hW0 (n : ℕ) (p : ℝ × E) :
        ‖B.indicator (P i (U n) (Jn n i) (Gn n i)) p‖ ≤ W n p := by
      have hj := hsq i (J i) (hJ i) (hJ2 i) n p
      have hg := hsq i (G i) (hG i) (hG2 i) n p
      by_cases hp : p ∈ B
      · simp only [W, indicator_of_mem hp]
        exact (hbound _ _ _ (hUM n) p).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add hj hg) _) hC)
      · simp only [W, indicator_of_notMem hp, norm_zero, add_zero]
        exact mul_nonneg hC
          (add_nonneg ((sq_nonneg _).trans hj) ((sq_nonneg _).trans hg))
    have hw0 (p : ℝ × E) : ‖B.indicator (P i u (J i) (G i)) p‖ ≤ w p := by
      by_cases hp : p ∈ B
      · simpa only [w, JS, GS, indicator_of_mem hp] using hbound u (J i) (G i) huM p
      · simp only [w, JS, GS, indicator_of_notMem hp, norm_zero, add_zero]
        exact mul_nonneg hC (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hPmeas (v j g : (ℝ × E) → ℝ) (hv : AEStronglyMeasurable v volume)
        (hj : AEStronglyMeasurable j volume) (hg : AEStronglyMeasurable g volume) :
        AEStronglyMeasurable (B.indicator (P i v j g)) volume := by
      have h1 := (((hχ.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := e i))).comp continuous_snd).aestronglyMeasurable.mul
          (hderivβ.continuous.comp_aestronglyMeasurable hv)
      have h2 := ((hχ.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (hβ''.comp_aestronglyMeasurable hv)).mul hg
      exact (hj.mul (h1.add h2)).indicator hBm
    have hPn (n : ℕ) := hPmeas (U n) (Jn n i) (Gn n i)
      (hUk n).continuous.aestronglyMeasurable (hJk n i).continuous.aestronglyMeasurable
      (hGk n i).continuous.aestronglyMeasurable
    have hPu := hPmeas u (J i) (G i) hu.aestronglyMeasurable
      (hJ i).aestronglyMeasurable (hG i).aestronglyMeasurable
    have hIn (f : ℝ × E → ℝ) (hf : Integrable (B.indicator f))
        (h0 : ∀ p : ℝ × E, p.2 ∉ K → f p = 0) : Integrable f μat := by
      exact (show IntegrableOn f (univ ×ˢ K) μat by
        rw [IntegrableOn, hKB]
        exact (integrable_indicator_iff hBm).mp hf).integrable_of_forall_notMem_eq_zero
          (fun p hp => h0 p (by simpa using hp))
    refine ⟨fun n => hIn _ ((hW n).mono' (hPn n) (Eventually.of_forall (hW0 n)))
      (hP0 _ _ _ _), hIn _ (hw.mono' hPu (Eventually.of_forall hw0)) (hP0 _ _ _ _), ?_⟩
    simp_rw [← hrestrict]
    apply integral_tendsto_of_moving_bound hPn hW hw
      (fun n => Eventually.of_forall (hW0 n))
    · filter_upwards [smooth_bump_tendsto_ae u hu.locallyIntegrable,
        smooth_bump_tendsto_ae (J i) (hJ i).locallyIntegrable,
        smooth_bump_tendsto_ae (G i) (hG i).locallyIntegrable] with p hp hj hg
      by_cases hpB : p ∈ B
      · simp only [indicator_of_mem hpB, P]
        exact hj.mul (((hderivβ.continuous.tendsto _).comp hp).const_mul _ |>.add
          ((((hβ''.tendsto _).comp hp).const_mul _).mul hg))
      · simp [indicator_of_notMem hpB]
    · filter_upwards [smooth_bump_tendsto_ae JS (hJ2 i).locallyIntegrable,
        smooth_bump_tendsto_ae GS (hG2 i).locallyIntegrable] with p hj hg
      exact ((hj.add hg).add_const _).const_mul C
    · apply tendsto_const_nhds.congr
      intro n
      have hJS : Integrable (smooth volume (k n) JS) :=
        smooth_integrable _ _ (hki n) (hJ2 i)
      have hGS : Integrable (smooth volume (k n) GS) :=
        smooth_integrable _ _ (hki n) (hG2 i)
      change (∫ p, C * (JS p + GS p + B.indicator (fun _ => (1 : ℝ)) p)) =
        ∫ p, C * (smooth volume (k n) JS p + smooth volume (k n) GS p +
          B.indicator (fun _ => (1 : ℝ)) p)
      simp only [integral_const_mul]
      have hjs : Integrable JS := hJ2 i
      have hgs : Integrable GS := hG2 i
      have hadd (f g : ℝ × E → ℝ) (hf : Integrable f) (hg : Integrable g) :
          (∫ p, f p + g p + B.indicator (fun _ => (1 : ℝ)) p) =
            (∫ p, f p) + (∫ p, g p) + ∫ p, B.indicator (fun _ => (1 : ℝ)) p := by
        calc
          _ = (∫ p, f p + g p) + ∫ p, B.indicator (fun _ => (1 : ℝ)) p := by
            simpa only [Pi.add_apply] using integral_add (hf.add hg) hBi
          _ = _ := by rw [integral_add hf hg]
      rw [hadd JS GS hjs hgs, hadd _ _ hJS hGS,
        integral_smooth _ _ (hki n) hjs (hk1 n),
        integral_smooth _ _ (hki n) hgs (hk1 n)]
  have hAP : ∀ᶠ n : ℕ in atTop,
      (∫ x, χ x * β (U n (t, x))) - (∫ x, χ x * β (U n (a, x))) =
        -(∑ i, ∫ p, P i (U n) (Jn n i) (Gn n i) p ∂μat) := by
    filter_upwards [kernel_test_support (E := E) c a t T hca htT] with n hn
    have hPDE (s : ℝ) (hs : s ∈ Icc a t) (x : E) :
        fderiv ℝ (U n) (s, x) (1, 0) = ∑ i, fderiv ℝ (Jn n i) (s, x) (0, e i) := by
      rw [kernel_equation (μ := volume) u (fun _ => 0) J (1, 0) (fun i => (0, e i))
        (Ioo c T ×ˢ univ) hu.locallyIntegrable (fun i => (hJ i).locallyIntegrable)
        (by intro ψ hψ hψc hψs; simpa using hwt ψ hψ hψc hψs)
        (k n) (hk n) (hkc n) (s,x) (hn s hs x)]
      have hz : smooth volume (k n) (fun _ => 0) (s,x) = 0 := by
        simp [smooth, convolution_def]
      rw [hz, zero_add]
    have hGrad (s : ℝ) (hs : s ∈ Icc a t) (x : E) (i : ι) :
        fderiv ℝ (U n) (s, x) (0, e i) = Gn n i (s, x) := by
      rw [kernel_fderiv _ _ hu.locallyIntegrable ((hk n).of_le (by simp)) (hkc n)]
      have hw := hwx i (fun z => k n ((s,x) - z))
        ((hk n).comp (contDiff_const.sub contDiff_id))
        ((hkc n).comp_homeomorph (Homeomorph.subLeft (s,x))) (hn s hs x)
      rw [hw, neg_neg]
      rfl
    rw [smooth_chain_on_slab e (U n) (Jn n) β χ a t hat
      (contDiff_infty.mp (hUk n) 2) (fun i => (hJk n i).of_le (by norm_num))
      hβ hχ hχc (fun s hs x _ => hPDE s hs x)]
    rw [← integral_finsetSum _ (fun i _ => (hInt i).1 n)]
    have hFi := integrable_finsetSum Finset.univ (fun i _ => (hInt i).1 n)
    change -(∫ s in a..t, ∫ x, _) = -(∫ p, ∑ i, P i (U n) (Jn n i) (Gn n i) p ∂μat)
    rw [integral_prod _ hFi, intervalIntegral.integral_of_le hat]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    apply Finset.sum_congr rfl
    intro i hi
    have hUs : DifferentiableAt ℝ (fun y => U n (s, y)) x :=
      ((hUk n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have hd := (hderivβ.differentiable one_ne_zero (U n (s, x))).hasDerivAt.comp_hasFDerivAt
      x hUs.hasFDerivAt
    have hχd := (hχ.differentiable one_ne_zero x).hasFDerivAt.mul hd
    change Jn n i (s, x) * fderiv ℝ (fun y => χ y * deriv β (U n (s,y))) x (e i) = _
    have hfd : fderiv ℝ (fun y => χ y * deriv β (U n (s,y))) x =
        χ x • deriv (deriv β) (U n (s,x)) • fderiv ℝ (fun y => U n (s,y)) x +
        deriv β (U n (s,x)) • fderiv ℝ χ x := hχd.fderiv
    rw [hfd, slice_space_fderiv ((hUk n).differentiable (by simp) (s,x))]
    change Jn n i (s,x) * _ = _
    simp [P, hGrad s ⟨hs.1.le, hs.2⟩, mul_comm, mul_assoc, mul_left_comm, add_comm]
  have hleft := (hEnd t ⟨hca.trans_le hat, htT⟩).sub (hEnd a ⟨hca, hat.trans_lt htT⟩)
  have hright := (tendsto_finsetSum Finset.univ (fun i _ => (hInt i).2.2)).neg
  rw [integral_finsetSum _ (fun i _ => (hInt i).2.1)]
  exact tendsto_nhds_unique hleft (hright.congr' (hAP.mono fun _ h => h.symm))

end

private theorem density_uniform_bound {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (hp : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hm : ∀ s ≥ 0, Integrable (ρ s) ∧ (∫ x, ρ s x) = 1)
    {α C : ℝ≥0}
    (hh : HolderOnWith C α (fun p : ℝ × Space d => ρ p.1 p.2) (Ici 0 ×ˢ univ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≥ 0, ∀ x, |ρ s x| ≤ M := by
  let v : ℝ := volume.real (Metric.ball (0 : Space d) 1)
  have hv : 0 < v := ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume _ zero_lt_one))
    measure_ball_ne_top
  refine ⟨v⁻¹ + C, add_nonneg (inv_nonneg.mpr hv.le) C.coe_nonneg, ?_⟩
  intro s hs x
  have hb (y : Space d) (hy : y ∈ Metric.ball x 1) : ρ s x - C ≤ ρ s y := by
    have hd : dist (s, x) (s, y) ≤ (1 : ℝ) := by
      rw [Prod.dist_eq, dist_self, max_le_iff]
      exact ⟨zero_le_one, (by simpa only [dist_comm] using (Metric.mem_ball.mp hy).le)⟩
    have h := hh.dist_le_of_le (show (s,x) ∈ Ici 0 ×ˢ univ from ⟨hs, mem_univ _⟩)
      (show (s,y) ∈ Ici 0 ×ˢ univ from ⟨hs, mem_univ _⟩) hd
    rw [Real.dist_eq, Real.one_rpow, mul_one] at h
    linarith [(le_abs_self (ρ s x - ρ s y)).trans h]
  have hInt : (∫ y in Metric.ball x 1, ρ s x - (C : ℝ)) ≤
      ∫ y in Metric.ball x 1, ρ s y := by
    apply setIntegral_mono_on (integrableOn_const measure_ball_ne_top) (hm s hs).1.integrableOn
      Metric.isOpen_ball.measurableSet
    exact hb
  have hle : (∫ y in Metric.ball x 1, ρ s y) ≤ 1 := by
    rw [← (hm s hs).2]
    exact setIntegral_le_integral (hm s hs).1 (Eventually.of_forall fun x => (hp s hs x).le)
  rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_ball_center] at hInt
  have hr := hInt.trans hle
  change v * (ρ s x - (C : ℝ)) ≤ 1 at hr
  rw [abs_of_pos (hp s hs x)]
  have hbound := (le_div_iff₀ hv).2 (by simpa only [mul_comm] using hr)
  linarith [hbound, one_div v]

private theorem density_integrable_slab {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (hp : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hm : ∀ s ≥ 0, Integrable (ρ s) ∧ (∫ x, ρ s x) = 1)
    (hc : ContinuousOn (fun p : ℝ × Space d => ρ p.1 p.2) (Ici 0 ×ˢ univ)) (T : ℝ) :
    Integrable (fun p : ℝ × Space d => ρ p.1 p.2) (SlabMeasure d T) := by
  have hμ : SlabMeasure d T = volume.restrict (Ioc 0 T ×ˢ univ) := by
    unfold SlabMeasure
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × Space d => ρ p.1 p.2) (SlabMeasure d T) := by
    rw [hμ]
    exact (hc.mono (fun p hp => ⟨hp.1.1.le, hp.2⟩)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  apply (integrable_prod_iff hmeas).2
  have ha : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), s ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
  refine ⟨ha.mono (fun s hs => (hm s hs.1.le).1), ?_⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Ioc_lt_top⟩
  refine (integrable_const (1 : ℝ)).congr ?_
  filter_upwards [ha] with s hs
  simp only [Real.norm_eq_abs, show ∀ x, |ρ s x| = ρ s x from fun x => abs_of_pos (hp s hs.1.le x), (hm s hs.1.le).2]

private theorem weak_space_on_slab {d : ℕ} {ρ : ℝ → Space d → ℝ}
    {g : ℝ → Space d → Space d} {T : ℝ}
    (hw : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), HasWeakSpatialGradient (ρ s) (g s))
    (hu : Integrable (fun p : ℝ × Space d => ρ p.1 p.2) (SlabMeasure d T))
    (hg : ∀ i : Fin d, Integrable (fun p : ℝ × Space d => g p.1 p.2 i) (SlabMeasure d T))
    (i : Fin d) (ψ : ℝ × Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ p : ℝ × Space d, ρ p.1 p.2 * fderiv ℝ ψ p (0, spatialBasis i) ∂SlabMeasure d T) =
      -(∫ p : ℝ × Space d, g p.1 p.2 i * ψ p ∂SlabMeasure d T) := by
  have hD : Continuous (fun p : ℝ × Space d => fderiv ℝ ψ p (0, spatialBasis i)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLeft := integrable_mul_test _ _ hu hD (hψc.fderiv_apply (𝕜 := ℝ) (0, spatialBasis i))
  have hRight := integrable_mul_test _ _ (hg i) hψ.continuous hψc
  let P : ℝ × Space d → ℝ := fun p => ρ p.1 p.2 * fderiv ℝ ψ p (0, spatialBasis i)
  let Q : ℝ × Space d → ℝ := fun p => g p.1 p.2 i * ψ p
  change (∫ p, P p ∂(volume.restrict (Ioc 0 T)).prod volume) =
    -(∫ p, Q p ∂(volume.restrict (Ioc 0 T)).prod volume)
  rw [integral_prod P hLeft, integral_prod Q hRight, ← integral_neg]
  have hw' : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) T)), HasWeakSpatialGradient (ρ s) (g s) :=
    ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hw
  apply integral_congr_ae
  filter_upwards [hw'] with s hs
  have hslice : ContDiff ℝ ∞ (fun x : Space d => ψ (s,x)) :=
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have hsc : HasCompactSupport (fun x : Space d => ψ (s,x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hψc.isCompact.image continuous_snd)
    intro x hx
    exact ⟨(s,x), subset_tsupport ψ hx, rfl⟩
  have hder (x : Space d) : fderiv ℝ (fun y => ψ (s,y)) x (spatialBasis i) =
      fderiv ℝ ψ (s,x) (0, spatialBasis i) := by
    rw [slice_space_fderiv (hψ.differentiable (by simp) (s, x))]
    rfl
  have hh := hs.2.2 _ hslice hsc i
  change (∫ x, ρ s x * fderiv ℝ (fun y => ψ (s,y)) x (spatialBasis i)) =
    -(∫ x, g s x i * ψ (s,x)) at hh
  simp_rw [hder] at hh
  exact hh

private theorem coord_aemeas {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f : α → Space d} (hf : AEStronglyMeasurable f μ) (i : Fin d) :
    AEStronglyMeasurable (fun p => f p i) μ :=
  (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf

private theorem weighted_to_norms {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u : α → ℝ} {G : α → E} {M : ℝ}
    (hu : Integrable u μ) (hG : AEStronglyMeasurable G μ)
    (hp : ∀ᵐ p ∂μ, 0 < u p ∧ u p ≤ M)
    (hGwt : Integrable (fun p => ‖G p‖ ^ 2 / u p) μ) :
    Integrable G μ ∧ Integrable (fun p => ‖G p‖ ^ 2) μ := by
  refine ⟨((hGwt.add hu).const_mul (1 / 2)).mono' hG ?_,
    (hGwt.const_mul M).mono' (hG.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_⟩
  · filter_upwards [hp] with p hp
    change ‖G p‖ ≤ (1 / 2 : ℝ) * (‖G p‖ ^ 2 / u p + u p)
    have hs : (‖G p‖ - u p) ^ 2 / u p =
        ‖G p‖ ^ 2 / u p - 2 * ‖G p‖ + u p := by
      field_simp [hp.1.ne']
      ring
    have h := div_nonneg (sq_nonneg (‖G p‖ - u p)) hp.1.le
    linarith only [h, hs]
  · filter_upwards [hp] with p hp
    change |‖G p‖ ^ 2| ≤ M * (‖G p‖ ^ 2 / u p)
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      ‖G p‖ ^ 2 = u p * (‖G p‖ ^ 2 / u p) := by field_simp [hp.1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.2 (div_nonneg (sq_nonneg _) hp.1.le)

private noncomputable def matrixOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Space d →L[ℝ] Space d :=
  (Matrix.toLpLin 2 2 A).toContinuousLinearMap

private theorem flux_as_linear {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Space d → Space d) (ρ : ℝ → Space d → ℝ) (g : ℝ → Space d → Space d)
    (s : ℝ) (x : Space d) (hρ : ρ s x ≠ 0) :
    ρ s x • FluxVelocity A b ρ g s x =
      matrixOperator A (g s x) + ρ s x • b x := by
  have h (z : Space d) : matrixOperator A z = WithLp.toLp 2 (A.mulVec fun i => z i) := by
    exact Matrix.toLpLin_apply 2 2 A z
  rw [FluxVelocity, ← h, LogGradient, map_smul, smul_add, smul_smul,
    mul_inv_cancel₀ hρ, one_smul]

private theorem flux_weighted_integrable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {u : α → ℝ} {G B : α → E}
    (hu : AEStronglyMeasurable u μ) (hG : AEStronglyMeasurable G μ)
    (hB : AEStronglyMeasurable B μ) (hp : ∀ᵐ p ∂μ, 0 < u p)
    (hGwt : Integrable (fun p => ‖G p‖ ^ 2 / u p) μ)
    (hBwt : Integrable (fun p => ‖B p‖ ^ 2 * u p) μ) :
    Integrable (fun p => ‖L (G p) + u p • B p‖ ^ 2 / u p) μ := by
  have hJ := (L.continuous.comp_aestronglyMeasurable hG).add (hu.smul hB)
  refine (((hGwt.const_mul (‖L‖ ^ 2)).add hBwt).const_mul 2).mono'
    (((hJ.norm.aemeasurable.pow_const 2).div hu.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [hp] with p hp
  change |‖L (G p) + u p • B p‖ ^ 2 / u p| ≤
    2 * (‖L‖ ^ 2 * (‖G p‖ ^ 2 / u p) + ‖B p‖ ^ 2 * u p)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
  apply (div_le_iff₀ hp).2
  have hn : ‖L (G p) + u p • B p‖ ≤ ‖L‖ * ‖G p‖ + u p * ‖B p‖ := by
    refine (norm_add_le _ _).trans (add_le_add (L.le_opNorm _) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hp.le (norm_nonneg _)))).2 hn
  calc
    ‖L (G p) + u p • B p‖ ^ 2 ≤ (‖L‖ * ‖G p‖ + u p * ‖B p‖) ^ 2 := hs
    _ ≤ 2 * ((‖L‖ * ‖G p‖) ^ 2 + (u p * ‖B p‖) ^ 2) := by
      nlinarith only [sq_nonneg (‖L‖ * ‖G p‖ - u p * ‖B p‖)]
    _ = 2 * (‖L‖ ^ 2 * (‖G p‖ ^ 2 / u p) + ‖B p‖ ^ 2 * u p) * u p := by
      field_simp [hp.ne'] <;> ring

private theorem coord_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f : α → Space d} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun p => ‖f p‖ ^ 2) μ) (i : Fin d) :
    Integrable (fun p => (f p i) ^ 2) μ := by
  refine h.mono' ((coord_aemeas hf i).aemeasurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (PiLp.norm_apply_le (f p) i)
  simpa only [Real.norm_eq_abs, sq_abs] using hh

private theorem coord_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f : α → Space d} (hf : Integrable f μ) (i : Fin d) :
    Integrable (fun p => f p i) μ :=
  hf.norm.mono' (coord_aemeas hf.aestronglyMeasurable i)
    (Eventually.of_forall fun p => PiLp.norm_apply_le (f p) i)

private theorem slab_le_positive {d : ℕ} (T : ℝ) :
    SlabMeasure d T ≤ (volume.restrict (Ioi (0 : ℝ))).prod volume :=
  Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl

private theorem slab_as_restrict {d : ℕ} (T : ℝ) :
    SlabMeasure d T = volume.restrict (Ioc 0 T ×ˢ univ) :=
  slab_as_product_restrict 0 T

set_option maxHeartbeats 1000000 in
private theorem compact_chain_for_density {d : ℕ}
    (ρ : ℝ → Space d → ℝ) (v g : ℝ → Space d → Space d)
    (hweak : WeakEquation ρ v)
    (hsp : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), HasWeakSpatialGradient (ρ s) (g s))
    (a t T M : ℝ) (ha : 0 < a) (hat : a ≤ t) (htT : t < T) (hM : 0 ≤ M)
    (hρM : ∀ s ≥ 0, ∀ x, |ρ s x| ≤ M)
    (hρcont : ContinuousOn (fun p : ℝ × Space d => ρ p.1 p.2) (Ici 0 ×ˢ univ))
    (hρ : Integrable (fun p : ℝ × Space d => ρ p.1 p.2) (SlabMeasure d T))
    (hJ : ∀ i : Fin d, Integrable (fun p : ℝ × Space d => ρ p.1 p.2 * v p.1 p.2 i)
      (SlabMeasure d T))
    (hG : ∀ i : Fin d, Integrable (fun p : ℝ × Space d => g p.1 p.2 i) (SlabMeasure d T))
    (hJ2 : ∀ i : Fin d, Integrable (fun p : ℝ × Space d => (ρ p.1 p.2 * v p.1 p.2 i) ^ 2)
      (SlabMeasure d T))
    (hG2 : ∀ i : Fin d, Integrable (fun p : ℝ × Space d => (g p.1 p.2 i) ^ 2) (SlabMeasure d T))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Space d → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    (∫ x, χ x * β (ρ t x)) - (∫ x, χ x * β (ρ a x)) =
      -(∫ p : ℝ × Space d, ∑ i : Fin d, (ρ p.1 p.2 * v p.1 p.2 i) *
        (fderiv ℝ χ p.2 (spatialBasis i) * deriv β (ρ p.1 p.2) +
          χ p.2 * deriv (deriv β) (ρ p.1 p.2) * g p.1 p.2 i) ∂
        ((volume.restrict (Ioc a t)).prod volume)) := by
  letI : (volume : Measure (ℝ × Space d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let c := a / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hca : c < a := by dsimp [c]; linarith
  have hcT := hca.trans (hat.trans_lt htT)
  let S : Set (ℝ × Space d) := Ioc 0 T ×ˢ univ
  have hSm : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hμ : SlabMeasure d T = volume.restrict S := slab_as_restrict T
  let u := S.indicator (fun p => ρ p.1 p.2)
  let J := fun i : Fin d => S.indicator (fun p => ρ p.1 p.2 * v p.1 p.2 i)
  let G := fun i : Fin d => S.indicator (fun p => g p.1 p.2 i)
  have hzero_ext {f : ℝ × Space d → ℝ} (hf : Integrable f (SlabMeasure d T)) :
      Integrable (S.indicator f) volume :=
    (integrable_indicator_iff hSm).2 (by
      change Integrable f (volume.restrict S)
      rwa [← hμ])
  have hzero_sq {f : ℝ × Space d → ℝ}
      (hf : Integrable (fun p => f p ^ 2) (SlabMeasure d T)) :
      Integrable (fun p => S.indicator f p ^ 2) volume := by
    have he : (fun p => S.indicator f p ^ 2) = S.indicator (fun p => f p ^ 2) := by
      funext p
      by_cases hp : p ∈ S <;> simp [hp]
    rw [he]
    exact hzero_ext hf
  have hSl (p : ℝ × Space d) (hp : p ∈ Ioo c T ×ˢ univ) : p ∈ S :=
    ⟨⟨hc.trans hp.1.1, hp.1.2.le⟩, hp.2⟩
  have huM (p : ℝ × Space d) : |u p| ≤ M := by
    by_cases hp : p ∈ S
    · simpa only [u, indicator_of_mem hp] using hρM _ hp.1.1.le p.2
    · simpa only [u, indicator_of_notMem hp, abs_zero] using hM
  have hucont : ContinuousOn u (Ioo c T ×ˢ univ) := by
    refine (hρcont.mono (fun p hp => ⟨(hc.trans hp.1.1).le, hp.2⟩)).congr ?_
    intro p hp
    exact indicator_of_mem (hSl p hp) _
  have hzero_int (f F : ℝ × Space d → ℝ) :
      (∫ p, S.indicator f p * F p) = ∫ p, f p * F p ∂SlabMeasure d T := by
    rw [hμ, ← integral_indicator hSm]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by by_cases hp : p ∈ S <;> simp [hp]
  have hwt (ψ : ℝ × Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ Ioo c T ×ˢ univ) :
      (∫ p, u p * fderiv ℝ ψ p (1, 0)) =
        ∑ i, ∫ p, J i p * fderiv ℝ ψ p (0, spatialBasis i) := by
    simp_rw [u, J, hzero_int]
    exact weak_time_on_slab hweak hc hcT hρ hJ ψ hψ hψc hψs
  have hwx (i : Fin d) (ψ : ℝ × Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hψc : HasCompactSupport ψ) (_ : tsupport ψ ⊆ Ioo c T ×ˢ univ) :
      (∫ p, u p * fderiv ℝ ψ p (0, spatialBasis i)) = -(∫ p, G i p * ψ p) := by
    simp_rw [u, G, hzero_int]
    exact weak_space_on_slab hsp hρ hG i ψ hψ hψc
  have heq := compact_chain spatialBasis u J G c a t T M hca hat htT (hzero_ext hρ) huM hucont
    (fun i => hzero_ext (hJ i)) (fun i => hzero_ext (hG i))
    (fun i => hzero_sq (hJ2 i)) (fun i => hzero_sq (hG2 i))
    hwt hwx β hβ χ hχ hχc
  have hua (x : Space d) : u (a,x) = ρ a x := by
    have hx : (a,x) ∈ S := ⟨⟨ha, (hat.trans_lt htT).le⟩, mem_univ _⟩
    exact indicator_of_mem hx _
  have hut (x : Space d) : u (t,x) = ρ t x := by
    have hx : (t,x) ∈ S := ⟨⟨ha.trans_le hat, htT.le⟩, mem_univ _⟩
    exact indicator_of_mem hx _
  simp only [hua, hut] at heq
  convert heq using 1
  apply congrArg Neg.neg
  apply integral_congr_ae
  rw [slab_as_product_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  have hs : p ∈ S := ⟨⟨ha.trans hp.1.1, hp.1.2.trans htT.le⟩, hp.2⟩
  simp only [u, J, G, indicator_of_mem hs]


set_option maxHeartbeats 700000 in
private theorem chain_limit_left {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (hρcont : ContinuousOn (fun p : ℝ × Space d => ρ p.1 p.2) (Ici 0 ×ˢ univ))
    {t M : ℝ} (ht : 0 < t) (hρM : ∀ s ≥ 0, ∀ x, |ρ s x| ≤ M)
    (β : ℝ → ℝ) (hβ : Continuous β)
    (χ : Space d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (F : ℝ × Space d → ℝ) (hF : Integrable F (SlabMeasure d t))
    (h : ∀ a, 0 < a → a ≤ t →
      (∫ x, χ x * β (ρ t x)) - (∫ x, χ x * β (ρ a x)) =
        -(∫ p, F p ∂(volume.restrict (Ioc a t)).prod volume)) :
    (∫ x, χ x * β (ρ t x)) - (∫ x, χ x * β (ρ 0 x)) =
      -(∫ p, F p ∂SlabMeasure d t) := by
  let a : ℕ → ℝ := fun n => t / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := div_pos ht (by positivity)
  have hat (n : ℕ) : a n ≤ t :=
    div_le_self ht.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hh := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [a, Function.comp_def, div_eq_mul_inv, mul_zero] using hh.const_mul t
  have haIci : Tendsto a atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha0, Eventually.of_forall fun n => (ha n).le⟩
  have hprod (x : Space d) :
      Tendsto (fun n => (a n,x)) atTop (𝓝[Ici 0 ×ˢ univ] (0,x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact haIci.prodMk tendsto_const_nhds
  have hρslice (s : ℝ) (hs : 0 ≤ s) : Continuous (ρ s) :=
    hρcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hs, mem_univ _⟩)
  obtain ⟨N, hN⟩ := (isCompact_Icc.image hβ :
    IsCompact (β '' Icc (-M) M)).isBounded.exists_norm_le
  have hleft : Tendsto (fun n => ∫ x, χ x * β (ρ (a n) x)) atTop
      (𝓝 (∫ x, χ x * β (ρ 0 x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖χ x‖ * N)
    · intro n
      exact (hχ.mul (hβ.comp (hρslice _ (ha n).le))).aestronglyMeasurable
    · exact (hχ.norm.integrable_of_hasCompactSupport hχc.norm).mul_const N
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (hN _ ⟨_, abs_le.mp (hρM _ (ha n).le x), rfl⟩) (norm_nonneg _)
    · apply Eventually.of_forall
      intro x
      exact ((hβ.tendsto _).comp ((hρcont (0,x) ⟨mem_Ici.mpr (le_refl (0 : ℝ)), mem_univ _⟩).tendsto.comp
        (hprod x))).const_mul (χ x)
  have hi : IntervalIntegrable (fun s => ∫ x, F (s,x)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 hF.integral_prod_left
  have htc : ContinuousOn (fun r => ∫ s in r..t, ∫ x, F (s,x)) (Icc 0 t) := by
    have hcont := (intervalIntegral.continuousOn_primitive_interval' hi
        (right_mem_uIcc : t ∈ uIcc 0 t)).neg
    rw [uIcc_of_le ht.le] at hcont
    refine hcont.congr fun r _ => ?_
    exact intervalIntegral.integral_symm t r
  have har : Tendsto a atTop (𝓝[Icc 0 t] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha0, Eventually.of_forall fun n => ⟨(ha n).le, hat n⟩⟩
  have hright := ((htc 0 ⟨le_rfl, ht.le⟩).tendsto.comp har).neg
  have heq (n : ℕ) :
      (∫ x, χ x * β (ρ t x)) - (∫ x, χ x * β (ρ (a n) x)) =
      -(∫ s in a n..t, ∫ x, F (s,x)) := by
    have hμ : ((volume.restrict (Ioc (a n) t)).prod volume : Measure (ℝ × Space d)) ≤
        SlabMeasure d t :=
      Measure.prod_mono (Measure.restrict_mono
        (Ioc_subset_Ioc_left (ha n).le) le_rfl) le_rfl
    rw [intervalIntegral.integral_of_le (hat n), ← integral_prod F (hF.mono_measure hμ)]
    exact h _ (ha n) (hat n)
  rw [SlabMeasure, integral_prod F hF, ← intervalIntegral.integral_of_le ht.le]
  exact tendsto_nhds_unique (tendsto_const_nhds.sub hleft)
    (hright.congr (fun n => (heq n).symm))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def cutoff (n : ℕ) (x : E) : ℝ :=
  (kernelBump (E := E) 0) (((n : ℝ) + 1)⁻¹ • x)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff (E := E) n) :=
  (kernelBump (E := E) 0).contDiff.comp (contDiff_const.smul contDiff_id)

private theorem cutoff_support (n : ℕ) : HasCompactSupport (cutoff (E := E) n) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  exact (kernelBump (E := E) 0).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹ (inv_ne_zero hn))

private theorem cutoff_bounds (n : ℕ) (x : E) : 0 ≤ cutoff n x ∧ cutoff n x ≤ 1 :=
  ⟨(kernelBump (E := E) 0).nonneg, (kernelBump (E := E) 0).le_one⟩

private theorem cutoff_local (x : E) : ∀ᶠ n : ℕ in atTop, cutoff n =ᶠ[𝓝 x] fun _ => 1 := by
  have ht : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) • x) atTop (𝓝 (0 : E)) := by
    have hh := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    simpa only [Function.comp_def, zero_smul] using hh.smul_const x
  have hb : Metric.ball (0 : E) (kernelBump (E := E) 0).rIn ∈ 𝓝 (0 : E) :=
    Metric.ball_mem_nhds _ (kernelBump (E := E) 0).rIn_pos
  filter_upwards [ht.eventually hb] with n hn
  have he : ∀ᶠ y : E in 𝓝 x, ((n : ℝ) + 1)⁻¹ • y ∈
      Metric.ball (0 : E) (kernelBump (E := E) 0).rIn :=
    ((continuous_const.smul continuous_id).tendsto x).eventually (Metric.isOpen_ball.mem_nhds hn)
  exact he.mono fun y hy => (kernelBump (E := E) 0).one_of_mem_closedBall
    (Metric.ball_subset_closedBall hy)

private theorem cutoff_tendsto (x : E) : Tendsto (fun n => cutoff n x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((cutoff_local x).mono fun _ hn => hn.eq_of_nhds.symm)

private theorem cutoff_deriv_tendsto (x : E) :
    Tendsto (fun n => fderiv ℝ (cutoff n) x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [cutoff_local x] with n hn
  rw [hn.fderiv_eq]
  exact (hasFDerivAt_const (1 : ℝ) x).fderiv.symm

private theorem cutoff_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E), ‖fderiv ℝ (cutoff n) x‖ ≤ C := by
  let k := kernelBump (E := E) 0
  have hc : ContDiff ℝ 1 (fun y => k y) := k.contDiff
  obtain ⟨C, hC⟩ := (k.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun n x => ?_⟩
  let q : ℝ := ((n : ℝ) + 1)⁻¹
  have hq : ‖q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [q]; positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hf : fderiv ℝ (cutoff n) x = q • fderiv ℝ k (q • x) := by
    have h := (hc.differentiable one_ne_zero (q • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul q)
    refine h.fderiv.trans ?_
    ext y
    change fderiv ℝ (fun z => k z) (q • x) (q • y) =
      q * fderiv ℝ (fun z => k z) (q • x) y
    rw [map_smul]
    rfl
  rw [hf, norm_smul]
  exact (mul_le_mul hq (hC _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

end

private noncomputable def regularEntropy (ε z : ℝ) : ℝ :=
  z * (Real.log (z ^ 2 + ε ^ 2) / 2)

private theorem regularEntropy_smooth {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 2 (regularEntropy ε) := by
  have hs : ContDiff ℝ 2 (fun z : ℝ => z ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact contDiff_id.mul (hs.log (fun z => by positivity) |>.div_const 2)

private theorem regularEntropy_deriv {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    deriv (regularEntropy ε) z =
      Real.log (z ^ 2 + ε ^ 2) / 2 + z ^ 2 / (z ^ 2 + ε ^ 2) := by
  have hd := (hasDerivAt_pow 2 z).add_const (ε ^ 2)
  have hd' := (hd.log (show z ^ 2 + ε ^ 2 ≠ 0 by positivity)).div_const 2
  have hf : HasDerivAt (regularEntropy ε) _ z := (hasDerivAt_id z).mul hd'
  rw [hf.deriv]
  simp only [id_eq, Nat.cast_ofNat, pow_one]
  ring

private theorem regularEntropy_second {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    deriv (deriv (regularEntropy ε)) z =
      z * (z ^ 2 + 3 * ε ^ 2) / (z ^ 2 + ε ^ 2) ^ 2 := by
  have hd := (hasDerivAt_pow 2 z).add_const (ε ^ 2)
  have hd' := (hd.log (show z ^ 2 + ε ^ 2 ≠ 0 by positivity)).div_const 2
  have hq := (hasDerivAt_pow 2 z).div hd (show z ^ 2 + ε ^ 2 ≠ 0 by positivity)
  have hf := hd'.add hq
  change HasDerivAt (fun x => Real.log (x ^ 2 + ε ^ 2) / 2 + x ^ 2 / (x ^ 2 + ε ^ 2)) _ z at hf
  rw [show deriv (regularEntropy ε) = _ from funext (regularEntropy_deriv hε), hf.deriv]
  norm_num only [Nat.cast_ofNat, pow_one]
  have hz : z ^ 2 + ε ^ 2 ≠ 0 := by positivity
  field_simp [hz] <;> ring

private noncomputable def referenceTruncation (q z : ℝ) : ℝ :=
  z / (1 + (q * z) ^ 2)

private theorem referenceTruncation_smooth (q : ℝ) : ContDiff ℝ ∞ (referenceTruncation q) := by
  apply contDiff_id.div (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2))
  intro x
  positivity

private theorem referenceTruncation_deriv (q z : ℝ) :
    deriv (referenceTruncation q) z =
      (1 - (q * z) ^ 2) / (1 + (q * z) ^ 2) ^ 2 := by
  have hlin : HasDerivAt (fun x => q * x) q z := by
    simpa using (hasDerivAt_id z).const_mul q
  have hs : HasDerivAt (fun x => 1 + (q * x) ^ 2) (2 * (q * z) * q) z := by
    have hs := (hlin.pow 2).const_add 1
    change HasDerivAt (fun x => 1 + (q * x) ^ 2) _ z at hs
    simpa only [Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one] using hs
  have hz : 1 + (q * z) ^ 2 ≠ 0 := by positivity
  have hf : HasDerivAt (referenceTruncation q) _ z := (hasDerivAt_id z).div hs hz
  rw [hf.deriv]
  simp only [id_eq]
  ring

private theorem real_inner_coordinates {d : ℕ} (v w : Space d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

private theorem coordinate_chain_integrand {d : ℕ} (χ : Space d → ℝ)
    (x v w : Space d) (r q : ℝ) :
    (∑ i : Fin d, v i * (fderiv ℝ χ x (spatialBasis i) * r + χ x * q * w i)) =
      r * fderiv ℝ χ x v + (χ x * q) * inner ℝ v w := by
  have h : fderiv ℝ χ x v = ∑ i : Fin d, v i * fderiv ℝ χ x (spatialBasis i) := by
    have h := inner_gradient_sum χ x v
    rwa [inner_gradient_right] at h
  rw [h, real_inner_coordinates,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem bounded_continuous_on_interval (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) :
    ∃ C : ℝ, ∀ z, |z| ≤ M → ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hf :
    IsCompact (f '' Icc (-M) M)).isBounded.exists_norm_le
  exact ⟨C, fun z hz => hC _ ⟨z, abs_le.mp hz, rfl⟩⟩

private theorem integrable_mul_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f m : X → ℝ} {C : ℝ} (hf : Integrable f μ) (hm : AEStronglyMeasurable m μ)
    (hbound : ∀ᵐ p ∂μ, ‖m p‖ ≤ C) : Integrable (fun p => m p * f p) μ := by
  apply (hf.norm.const_mul C).mono' (hm.mul hf.aestronglyMeasurable)
  filter_upwards [hbound] with p hp
  change ‖m p * f p‖ ≤ C * ‖f p‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

private theorem integral_mul_tendsto_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f m : X → ℝ} {mN : ℕ → X → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hm : ∀ n, AEStronglyMeasurable (mN n) μ)
    (hbound : ∀ n, ∀ᵐ p ∂μ, ‖mN n p‖ ≤ C)
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => mN n p) atTop (𝓝 (m p))) :
    Tendsto (fun n => ∫ p, mN n p * f p ∂μ) atTop (𝓝 (∫ p, m p * f p ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => C * ‖f p‖)
  · exact fun n => (hm n).mul hf.aestronglyMeasurable
  · exact hf.norm.const_mul C
  · intro n
    filter_upwards [hbound n] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  · exact hlim.mono fun p hp => hp.mul_const (f p)

private theorem integral_cutoff_mul {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : X → E} (hx : ∀ n, AEStronglyMeasurable (fun p => cutoff n (x p)) μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ p, cutoff n (x p) * f p ∂μ) atTop (𝓝 (∫ p, f p ∂μ)) := by
  simpa only [one_mul] using integral_mul_tendsto_of_bound hf hx
    (C := 1) (fun n => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds n (x p)).1]
      exact (cutoff_bounds n (x p)).2)
    (Eventually.of_forall fun p => cutoff_tendsto (x p))

private theorem cutoff_mul_integrable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : X → E} {n : ℕ} (hx : AEStronglyMeasurable (fun p => cutoff n (x p)) μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun p => cutoff n (x p) * f p) μ :=
  integrable_mul_bounded hf hx (C := 1) (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds n (x p)).1]
    exact (cutoff_bounds n (x p)).2)

private theorem integral_cutoff_fderiv {d : ℕ} {μ : Measure (ℝ × Space d)}
    {J : ℝ × Space d → Space d} (hJ : AEStronglyMeasurable J μ)
    (f : ℝ × Space d → ℝ) (hf : AEStronglyMeasurable f μ)
    (hB : Integrable (fun p => ‖f p‖ * ‖J p‖) μ) :
    Tendsto (fun n => ∫ p, f p * fderiv ℝ (cutoff n) p.2 (J p) ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := cutoff_deriv_bound (E := Space d)
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun p : ℝ × Space d => fderiv ℝ (cutoff n) p.2 (J p)) μ :=
    let hcut : ContDiff ℝ 1 (cutoff (E := Space d) n) := (cutoff_smooth n).of_le (by simp)
    (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (Space d →L[ℝ] ℝ) × Space d => z.1 z.2)).comp_aestronglyMeasurable₂
      ((hcut.continuous_fderiv one_ne_zero).comp continuous_snd).aestronglyMeasurable hJ
  rw [show (0 : ℝ) = ∫ _ : ℝ × Space d, (0 : ℝ) ∂μ by simp]
  apply tendsto_integral_of_dominated_convergence (fun p => C * (‖f p‖ * ‖J p‖))
  · exact fun n => hf.mul (hmeas n)
  · exact hB.const_mul C
  · intro n
    exact Eventually.of_forall fun p => by
      rw [norm_mul]
      calc
        ‖f p‖ * ‖fderiv ℝ (cutoff n) p.2 (J p)‖ ≤ ‖f p‖ * (C * ‖J p‖) :=
          mul_le_mul_of_nonneg_left
            (((fderiv ℝ (cutoff n) p.2).le_opNorm (J p)).trans
              (mul_le_mul_of_nonneg_right (hbound n p.2) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
  · exact Eventually.of_forall fun p => by
      have h := ((ContinuousLinearMap.apply ℝ ℝ (J p)).continuous.tendsto (0 : Space d →L[ℝ] ℝ)).comp
        (cutoff_deriv_tendsto p.2)
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_apply, mul_zero] using h.const_mul (f p)

private theorem integrable_density_log {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u l : X → ℝ} (hu : Integrable u μ) (hl : AEStronglyMeasurable l μ)
    (hpos : ∀ᵐ p ∂μ, 0 ≤ u p)
    (hl2 : Integrable (fun p => |l p| ^ 2 * u p) μ) :
    Integrable (fun p => l p * u p) μ := by
  apply (hu.add hl2).mono' (hl.mul hu.aestronglyMeasurable)
  filter_upwards [hpos] with p hp
  change ‖l p * u p‖ ≤ u p + |l p| ^ 2 * u p
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    |l p| * u p ≤ (1 + |l p| ^ 2) * u p :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (|l p| - 1)]) hp
    _ = _ := by ring

private theorem integrable_inner_div {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : X → ℝ} {J G : X → E} (hu : AEStronglyMeasurable u μ)
    (hJ : AEStronglyMeasurable J μ) (hG : AEStronglyMeasurable G μ)
    (hpos : ∀ᵐ p ∂μ, 0 < u p)
    (hJw : Integrable (fun p => ‖J p‖ ^ 2 / u p) μ)
    (hGw : Integrable (fun p => ‖G p‖ ^ 2 / u p) μ) :
    Integrable (fun p => inner ℝ (J p) (G p) / u p) μ := by
  apply (hJw.add hGw).mono' (((hJ.inner hG).aemeasurable.div hu.aemeasurable).aestronglyMeasurable)
  filter_upwards [hpos] with p hp
  change ‖inner ℝ (J p) (G p) / u p‖ ≤ ‖J p‖ ^ 2 / u p + ‖G p‖ ^ 2 / u p
  rw [norm_div, Real.norm_eq_abs (u p), abs_of_pos hp, ← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (norm_inner_le_norm _ _).trans ?_
  have h := mul_nonneg (norm_nonneg (J p)) (norm_nonneg (G p))
  nlinarith only [sq_nonneg (‖J p‖ - ‖G p‖), h]

private theorem integrable_inner_weighted {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : X → ℝ} {J H : X → E} (hJ : AEStronglyMeasurable J μ) (hH : AEStronglyMeasurable H μ)
    (hpos : ∀ᵐ p ∂μ, 0 < u p)
    (hJw : Integrable (fun p => ‖J p‖ ^ 2 / u p) μ)
    (hHw : Integrable (fun p => ‖H p‖ ^ 2 * u p) μ) :
    Integrable (fun p => inner ℝ (J p) (H p)) μ := by
  apply (hJw.add hHw).mono' (hJ.inner hH)
  filter_upwards [hpos] with p hp
  apply (norm_inner_le_norm _ _).trans
  change ‖J p‖ * ‖H p‖ ≤ ‖J p‖ ^ 2 / u p + ‖H p‖ ^ 2 * u p
  calc
    ‖J p‖ * ‖H p‖ ≤ (‖J p‖ ^ 2 + (‖H p‖ * u p) ^ 2) / u p := by
      apply (le_div_iff₀ hp).2
      nlinarith only [sq_nonneg (‖J p‖ - ‖H p‖ * u p),
        mul_nonneg (norm_nonneg (J p)) (mul_nonneg (norm_nonneg (H p)) hp.le)]
    _ = _ := by field_simp [hp.ne'] <;> ring

private theorem fderiv_pair_aemeas {d : ℕ} {μ : Measure (ℝ × Space d)}
    {χ : Space d → ℝ} (hχ : ContDiff ℝ 1 χ) {J : ℝ × Space d → Space d}
    (hJ : AEStronglyMeasurable J μ) :
    AEStronglyMeasurable (fun p => fderiv ℝ χ p.2 (J p)) μ :=
    (continuous_fst.clm_apply continuous_snd :
    Continuous (fun z : (Space d →L[ℝ] ℝ) × Space d => z.1 z.2)).comp_aestronglyMeasurable₂
    ((hχ.continuous_fderiv one_ne_zero).comp continuous_snd).aestronglyMeasurable hJ

private theorem integrable_fderiv_compact {d : ℕ} {μ : Measure (ℝ × Space d)}
    {χ : Space d → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {J : ℝ × Space d → Space d} (hJ : Integrable J μ) :
    Integrable (fun p => fderiv ℝ χ p.2 (J p)) μ := by
  obtain ⟨C, hC⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv one_ne_zero)
  apply (hJ.norm.const_mul C).mono' (fderiv_pair_aemeas hχ hJ.aestronglyMeasurable)
  exact Eventually.of_forall fun p =>
    ((fderiv ℝ χ p.2).le_opNorm (J p)).trans
      (mul_le_mul_of_nonneg_right (hC p.2) (norm_nonneg _))

private noncomputable def chainIntegrand {d : ℕ} (u : ℝ × Space d → ℝ)
    (J G : ℝ × Space d → Space d) (β : ℝ → ℝ) (χ : Space d → ℝ)
    (p : ℝ × Space d) : ℝ :=
  deriv β (u p) * fderiv ℝ χ p.2 (J p) + (χ p.2 * deriv (deriv β) (u p)) * inner ℝ (J p) (G p)

private theorem integrable_chainIntegrand {d : ℕ} {μ : Measure (ℝ × Space d)}
    {u : ℝ × Space d → ℝ} {J G : ℝ × Space d → Space d} {M : ℝ}
    (hu : AEStronglyMeasurable u μ) (huM : ∀ᵐ p ∂μ, |u p| ≤ M)
    (hJG : Integrable (fun p => inner ℝ (J p) (G p)) μ)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    {χ : Space d → ℝ} (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    (hD : Integrable (fun p => fderiv ℝ χ p.2 (J p)) μ) :
    Integrable (chainIntegrand u J G β χ) μ := by
  have hb1 : Continuous (deriv β) := (hβ.deriv' : ContDiff ℝ 1 (deriv β)).continuous
  have hb2 : Continuous (deriv (deriv β)) :=
    (hβ.deriv' : ContDiff ℝ 1 (deriv β)).continuous_deriv_one
  obtain ⟨C₁, hC₁⟩ := bounded_continuous_on_interval _ hb1 M
  obtain ⟨C₂, hC₂⟩ := bounded_continuous_on_interval _ hb2 M
  refine (integrable_mul_bounded hD (hb1.comp_aestronglyMeasurable hu)
    (huM.mono fun p hp => hC₁ _ hp)).add ?_
  apply integrable_mul_bounded hJG
    (((hχ.comp continuous_snd).aestronglyMeasurable).mul (hb2.comp_aestronglyMeasurable hu))
    (C := C * C₂)
  filter_upwards [huM] with p hp
  change ‖χ p.2 * deriv (deriv β) (u p)‖ ≤ C * C₂
  rw [norm_mul]
  exact mul_le_mul (hC _) (hC₂ _ hp) (norm_nonneg _) ((norm_nonneg _).trans (hC p.2))

private theorem chain_remove_cutoff {d : ℕ} {t M : ℝ} (ρ : ℝ → Space d → ℝ)
    (J G : ℝ × Space d → Space d)
    (hu : AEStronglyMeasurable (fun p : ℝ × Space d => ρ p.1 p.2) (SlabMeasure d t))
    (huM : ∀ᵐ p ∂(SlabMeasure d t), |ρ p.1 p.2| ≤ M)
    (hJ : Integrable J (SlabMeasure d t))
    (hJG : Integrable (fun p => inner ℝ (J p) (G p)) (SlabMeasure d t))
    (hChain : ∀ (β : ℝ → ℝ), ContDiff ℝ 2 β →
      ∀ (χ : Space d → ℝ), ContDiff ℝ 1 χ → HasCompactSupport χ →
      (∫ x, χ x * β (ρ t x)) - (∫ x, χ x * β (ρ 0 x)) =
        -(∫ p, chainIntegrand (fun p => ρ p.1 p.2) J G β χ p ∂SlabMeasure d t))
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβt : Integrable (fun x => β (ρ t x))) (hβ0 : Integrable (fun x => β (ρ 0 x)))
    {W : Space d → ℝ} (hW : ContDiff ℝ 1 W) {C : ℝ} (hC : ∀ x, ‖W x‖ ≤ C)
    (hD : Integrable (fun p => fderiv ℝ W p.2 (J p)) (SlabMeasure d t)) :
    (∫ x, W x * β (ρ t x)) - (∫ x, W x * β (ρ 0 x)) =
      -(∫ p, chainIntegrand (fun p => ρ p.1 p.2) J G β W p ∂SlabMeasure d t) := by
  let μ := SlabMeasure d t
  let F := chainIntegrand (fun p => ρ p.1 p.2) J G β W
  let f : ℝ × Space d → ℝ := fun p => W p.2 * deriv β (ρ p.1 p.2)
  let χ : ℕ → Space d → ℝ := fun n x => cutoff n x * W x
  have hcut (n : ℕ) : ContDiff ℝ 1 (cutoff (E := Space d) n) := (cutoff_smooth n).of_le (by simp)
  have hχ (n : ℕ) : ContDiff ℝ 1 (χ n) := (hcut n).mul hW
  have hχc (n : ℕ) : HasCompactSupport (χ n) := (cutoff_support n).mul_right
  have hF : Integrable F μ := integrable_chainIntegrand hu huM hJG hβ hW.continuous hC hD
  have hm (n : ℕ) : AEStronglyMeasurable (fun p : ℝ × Space d => cutoff n p.2) μ :=
    ((hcut n).continuous.comp continuous_snd).aestronglyMeasurable
  have hi (s : ℝ) (hs : Integrable (fun x => β (ρ s x))) :
      Integrable (fun x => W x * β (ρ s x)) :=
    integrable_mul_bounded hs hW.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hleft (s : ℝ) (hs : Integrable (fun x => β (ρ s x))) :
      Tendsto (fun n => ∫ x, χ n x * β (ρ s x)) atTop (𝓝 (∫ x, W x * β (ρ s x))) := by
    simpa only [χ, mul_assoc, id_eq] using
      (integral_cutoff_mul (x := id) (fun n => (hcut n).continuous.aestronglyMeasurable) (hi s hs))
  have hlim₁ := integral_cutoff_mul hm hF
  have hb1 : Continuous (deriv β) := (hβ.deriv' : ContDiff ℝ 1 (deriv β)).continuous
  obtain ⟨C₁, hC₁⟩ := bounded_continuous_on_interval _ hb1 M
  have hf : AEStronglyMeasurable f μ :=
    ((hW.continuous.comp continuous_snd).aestronglyMeasurable).mul (hb1.comp_aestronglyMeasurable hu)
  have hfB : Integrable (fun p => ‖f p‖ * ‖J p‖) μ := by
    apply integrable_mul_bounded hJ.norm hf.norm (C := C * C₁)
    filter_upwards [huM] with p hp
    change ‖‖f p‖‖ ≤ C * C₁
    rw [norm_norm, show f p = W p.2 * deriv β (ρ p.1 p.2) from rfl, norm_mul]
    exact mul_le_mul (hC _) (hC₁ _ hp) (norm_nonneg _) ((norm_nonneg _).trans (hC p.2))
  have hlim₂ := integral_cutoff_fderiv hJ.aestronglyMeasurable f hf hfB
  have heq (n : ℕ) (p : ℝ × Space d) :
      chainIntegrand (fun p => ρ p.1 p.2) J G β (χ n) p =
        cutoff n p.2 * F p + f p * fderiv ℝ (cutoff n) p.2 (J p) := by
    simp only [chainIntegrand, χ, F, f, fderiv_fun_mul
      ((hcut n).differentiable one_ne_zero p.2) (hW.differentiable one_ne_zero p.2),
      add_apply, smul_apply, smul_eq_mul]
    ring
  have hi₂ (n : ℕ) : Integrable (fun p => f p * fderiv ℝ (cutoff n) p.2 (J p)) μ := by
    obtain ⟨K, _, hK⟩ := cutoff_deriv_bound (E := Space d)
    apply (hfB.const_mul K).mono' (hf.mul (fderiv_pair_aemeas (hcut n) hJ.aestronglyMeasurable))
    exact Eventually.of_forall fun p => by
      change ‖f p * fderiv ℝ (cutoff n) p.2 (J p)‖ ≤ K * (‖f p‖ * ‖J p‖)
      rw [norm_mul, mul_left_comm K]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((fderiv ℝ (cutoff n) p.2).le_opNorm (J p)).trans
        (mul_le_mul_of_nonneg_right (hK n p.2) (norm_nonneg _))
  have hn (n : ℕ) :
      (∫ x, χ n x * β (ρ t x)) - (∫ x, χ n x * β (ρ 0 x)) =
      -((∫ p, cutoff n p.2 * F p ∂μ) + (∫ p, f p * fderiv ℝ (cutoff n) p.2 (J p) ∂μ)) := by
    rw [← integral_add (cutoff_mul_integrable (hm n) hF) (hi₂ n)]
    simpa only [heq] using hChain β hβ (χ n) (hχ n) (hχc n)
  exact tendsto_nhds_unique ((hleft t hβt).sub (hleft 0 hβ0))
    ((by simpa only [add_zero] using (hlim₁.add hlim₂).neg : Tendsto
      (fun n => -((∫ p, cutoff n p.2 * F p ∂μ) + (∫ p, f p * fderiv ℝ (cutoff n) p.2 (J p) ∂μ)))
      atTop (𝓝 (-(∫ p, F p ∂μ)))).congr (fun n => (hn n).symm))

private noncomputable def logParameter (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem logParameter_pos (n : ℕ) : 0 < logParameter n := by
  unfold logParameter
  positivity

private theorem logParameter_le_one (n : ℕ) : logParameter n ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem logParameter_tendsto : Tendsto logParameter atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private theorem regularEntropy_bound {ε z M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hz : 0 < z) (hzM : z ≤ M) :
    ‖regularEntropy ε z‖ ≤ ‖Real.log z * z‖ + (M ^ 2 + 1) * z := by
  have hs : 0 < z ^ 2 + ε ^ 2 := by positivity
  have hlow : 2 * Real.log z ≤ Real.log (z ^ 2 + ε ^ 2) := by
    rw [show 2 * Real.log z = Real.log (z ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (le_add_of_nonneg_right (sq_nonneg ε))
  have hsM : z ^ 2 + ε ^ 2 ≤ M ^ 2 + 1 :=
    add_le_add ((sq_le_sq₀ hz.le (hz.le.trans hzM)).2 hzM)
      (by simpa using (sq_le_sq₀ hε.le zero_le_one).2 hε1)
  have hhigh := (Real.log_le_sub_one_of_pos hs).trans (by linarith : z ^ 2 + ε ^ 2 - 1 ≤ M ^ 2 + 1)
  have hb : |Real.log (z ^ 2 + ε ^ 2) / 2| ≤ |Real.log z| + (M ^ 2 + 1) := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log z), abs_nonneg (Real.log z), sq_nonneg M]
  rw [regularEntropy, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hz, Real.norm_eq_abs]
  calc
    z * |Real.log (z ^ 2 + ε ^ 2) / 2| ≤ z * (|Real.log z| + (M ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left hb hz.le
    _ = _ := by ring

private theorem regularEntropy_tendsto {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => regularEntropy (logParameter n) z) atTop (𝓝 (Real.log z * z)) := by
  have hs : Tendsto (fun n => z ^ 2 + logParameter n ^ 2) atTop (𝓝 (z ^ 2)) := by
    simpa using tendsto_const_nhds.add (logParameter_tendsto.pow 2)
  have hlog := (Real.continuousAt_log (show z ^ 2 ≠ 0 by positivity)).tendsto.comp hs
  have h := (hlog.div_const 2).const_mul z
  have hr : z * (Real.log (z ^ 2) / 2) = Real.log z * z := by
    rw [Real.log_pow]
    push_cast
    ring
  simpa only [Function.comp_def, regularEntropy, hr] using h

private theorem regularEntropy_second_factor {ε z : ℝ} (hε : ε ≠ 0) (hz : 0 < z) :
    ‖z * deriv (deriv (regularEntropy ε)) z‖ ≤ 3 := by
  rw [regularEntropy_second hε, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : 0 < (z ^ 2 + ε ^ 2) ^ 2 := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  have h := mul_nonneg (sq_nonneg z) (sq_nonneg ε)
  nlinarith only [h, sq_nonneg (ε ^ 2)]

private theorem regularEntropy_second_tendsto {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => z * deriv (deriv (regularEntropy (logParameter n))) z) atTop (𝓝 1) := by
  have hp := logParameter_tendsto.pow 2
  have hd : Tendsto (fun n => (z ^ 2 + logParameter n ^ 2) ^ 2) atTop
      (𝓝 ((z ^ 2) ^ 2)) := by
    simpa using (tendsto_const_nhds.add hp |>.pow 2)
  have hn : Tendsto (fun n => z * (z ^ 2 + 3 * logParameter n ^ 2)) atTop (𝓝 (z * z ^ 2)) := by
    simpa using (tendsto_const_nhds.add (hp.const_mul 3)).const_mul z
  have h := (hn.div hd (by positivity)).const_mul z
  have he : z * (z * z ^ 2 / (z ^ 2) ^ 2) = 1 := by field_simp [hz.ne'] <;> ring
  simpa only [he, Pi.div_apply, regularEntropy_second (logParameter_pos _).ne'] using h

private theorem integral_regularEntropy_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {M : ℝ} (hu : Integrable u μ) (hpos : ∀ᵐ p ∂μ, 0 < u p ∧ u p ≤ M)
    (hlog : Integrable (fun p => Real.log (u p) * u p) μ) :
    (∀ n, Integrable (fun p => regularEntropy (logParameter n) (u p)) μ) ∧
    Tendsto (fun n => ∫ p, regularEntropy (logParameter n) (u p) ∂μ) atTop
      (𝓝 (∫ p, Real.log (u p) * u p ∂μ)) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun p => regularEntropy (logParameter n) (u p)) μ :=
    (regularEntropy_smooth (logParameter_pos n).ne').continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  have hb := hlog.norm.add (hu.const_mul (M ^ 2 + 1))
  have hbnd (n : ℕ) : ∀ᵐ p ∂μ,
      ‖regularEntropy (logParameter n) (u p)‖ ≤ ‖Real.log (u p) * u p‖ + (M ^ 2 + 1) * u p :=
    hpos.mono fun p hp => regularEntropy_bound (logParameter_pos n) (logParameter_le_one n) hp.1 hp.2
  exact ⟨fun n => hb.mono' (hmeas n) (hbnd n),
    tendsto_integral_of_dominated_convergence _ hmeas hb hbnd
      (hpos.mono fun p hp => regularEntropy_tendsto hp.1)⟩

private theorem referenceTruncation_bound {q : ℝ} (hq : 0 < q) (z : ℝ) :
    ‖referenceTruncation q z‖ ≤ q⁻¹ := by
  have hd : 0 < 1 + (q * z) ^ 2 := by positivity
  rw [referenceTruncation, norm_div, Real.norm_eq_abs z,
    Real.norm_eq_abs (1 + (q * z) ^ 2), abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  calc
    |z| ≤ (1 + (q * z) ^ 2) / q := by
      apply (le_div_iff₀ hq).2
      have h := sq_nonneg (q * |z| - 1)
      have he : (q * |z|) ^ 2 = (q * z) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
      nlinarith only [h, he, mul_nonneg hq.le (abs_nonneg z)]
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

private theorem referenceTruncation_abs_le (q z : ℝ) :
    ‖referenceTruncation q z‖ ≤ ‖z‖ := by
  rw [referenceTruncation, norm_div]
  exact div_le_self (norm_nonneg _) (by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [sq_nonneg (q * z)])

private theorem referenceTruncation_deriv_bound (q z : ℝ) :
    ‖deriv (referenceTruncation q) z‖ ≤ 1 := by
  have hd : 0 < (1 + (q * z) ^ 2) ^ 2 := by positivity
  rw [referenceTruncation_deriv, norm_div, Real.norm_eq_abs (1 - (q * z) ^ 2),
    Real.norm_eq_abs ((1 + (q * z) ^ 2) ^ 2), abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  rw [one_mul, abs_le]
  have h := sq_nonneg (q * z)
  have h' := sq_nonneg ((q * z) ^ 2)
  constructor <;> nlinarith only [h, h']

private theorem referenceTruncation_tendsto (z : ℝ) :
    Tendsto (fun n => referenceTruncation (logParameter n) z) atTop (𝓝 z) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hd : Tendsto (fun n => 1 + (logParameter n * z) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa using hc.add ((logParameter_tendsto.mul_const z).pow 2)
  have hz : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  change Tendsto ((fun _ : ℕ => z) / fun n => 1 + (logParameter n * z) ^ 2) atTop (𝓝 z)
  simpa only [div_one] using hz.div hd one_ne_zero

private theorem referenceTruncation_deriv_tendsto (z : ℝ) :
    Tendsto (fun n => deriv (referenceTruncation (logParameter n)) z) atTop (𝓝 1) := by
  have h := (logParameter_tendsto.mul_const z).pow 2
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hd : Tendsto (fun n => (1 + (logParameter n * z) ^ 2) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa using (hc.add h).pow 2
  have hn : Tendsto (fun n => 1 - (logParameter n * z) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa using hc.sub h
  simp_rw [referenceTruncation_deriv]
  change Tendsto ((fun n => 1 - (logParameter n * z) ^ 2) /
    fun n => (1 + (logParameter n * z) ^ 2) ^ 2) atTop (𝓝 1)
  simpa only [div_one] using hn.div hd one_ne_zero

private theorem fderiv_referenceTruncation {d : ℕ} {l : Space d → ℝ}
    (hl : Differentiable ℝ l) (q : ℝ) (x j : Space d) :
    fderiv ℝ (fun y => referenceTruncation q (l y)) x j =
      deriv (referenceTruncation q) (l x) * inner ℝ j (gradient l x) := by
  have h := (((referenceTruncation_smooth q).differentiable (by simp) (l x)).hasDerivAt.comp_hasFDerivAt
    x (hl x).hasFDerivAt).fderiv
  change fderiv ℝ (referenceTruncation q ∘ l) x j = _
  rw [h, smul_apply, smul_eq_mul, inner_gradient_right] <;> rfl

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_mo_396520.main := by
  intro d ρ g A b R hρpos hρmass hρholder hgMeas hρSobolev hA hb hweak hR hRpos
    hRmass hDrift hFisher hLogDensity hLogReference hGradReference hTimeDual hInitial t ht
  obtain ⟨α, C, hα, _, hh⟩ := hρholder
  have hρcont := hh.continuousOn hα
  obtain ⟨M, hM, hρM⟩ := density_uniform_bound ρ hρpos hρmass hh
  let u : ℝ × Space d → ℝ := fun p => ρ p.1 p.2
  let G : ℝ × Space d → Space d := fun p => g p.1 p.2
  let B : ℝ × Space d → Space d := fun p => b p.2
  let L := matrixOperator A
  let J : ℝ × Space d → Space d := fun p => L (G p) + u p • B p
  let v := FluxVelocity A b ρ g
  have hData (T : ℝ) (hT : 0 ≤ T) :
      Integrable u (SlabMeasure d T) ∧
      Integrable J (SlabMeasure d T) ∧
      Integrable G (SlabMeasure d T) ∧
      Integrable (fun p => ‖J p‖ ^ 2) (SlabMeasure d T) ∧
      Integrable (fun p => ‖G p‖ ^ 2) (SlabMeasure d T) ∧
      Integrable (fun p => ‖J p‖ ^ 2 / u p) (SlabMeasure d T) ∧
      (∀ᵐ p ∂(SlabMeasure d T), 0 < u p ∧ u p ≤ M ∧ u p • v p.1 p.2 = J p) := by
    have hu : Integrable u (SlabMeasure d T) := density_integrable_slab ρ hρpos hρmass hρcont T
    have huP : ∀ᵐ p ∂(SlabMeasure d T), 0 < u p ∧ u p ≤ M ∧ u p • v p.1 p.2 = J p := by
      rw [slab_as_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      have hpos := hρpos p.1 hp.1.1.le p.2
      refine ⟨hpos, (le_abs_self _).trans (hρM p.1 hp.1.1.le p.2), ?_⟩
      exact flux_as_linear A b ρ g p.1 p.2 hpos.ne'
    have hG : AEStronglyMeasurable G (SlabMeasure d T) := hgMeas.mono_measure (slab_le_positive T)
    have hB : AEStronglyMeasurable B (SlabMeasure d T) :=
      (hb.continuous.comp continuous_snd).aestronglyMeasurable
    have hJ : AEStronglyMeasurable J (SlabMeasure d T) :=
      (L.continuous.comp_aestronglyMeasurable hG).add (hu.aestronglyMeasurable.smul hB)
    have hGwt : Integrable (fun p => ‖G p‖ ^ 2 / u p) (SlabMeasure d T) := hFisher T hT
    have hJwt : Integrable (fun p => ‖J p‖ ^ 2 / u p) (SlabMeasure d T) :=
      flux_weighted_integrable L hu.aestronglyMeasurable hG hB
        (huP.mono fun _ h => h.1) hGwt (hDrift T hT)
    have hP : ∀ᵐ p ∂(SlabMeasure d T), 0 < u p ∧ u p ≤ M :=
      huP.mono fun p hp => ⟨hp.1, hp.2.1⟩
    have hJ' := weighted_to_norms hu hJ hP hJwt
    have hG' := weighted_to_norms hu hG hP hGwt
    exact ⟨hu, hJ'.1, hG'.1, hJ'.2, hG'.2, hJwt, huP⟩
  let T := t + 1
  have htT : t < T := by dsimp [T]; linarith
  obtain ⟨hu, hJ, hG, hJ2, hG2, hJwt, hP⟩ := hData T (ht.trans htT).le
  have hco (i : Fin d) : (fun p : ℝ × Space d => J p i) =ᵐ[SlabMeasure d T]
      (fun p => ρ p.1 p.2 * v p.1 p.2 i) := by
    filter_upwards [hP] with p hp
    have hh := congrArg (fun w : Space d => w i) hp.2.2.symm
    exact hh
  have hJw (i : Fin d) := (coord_integrable hJ i).congr (hco i)
  have hJw2 (i : Fin d) := (coord_integrable_sq hJ.aestronglyMeasurable hJ2 i).congr
    ((hco i).mono fun p hp => congrArg (fun z : ℝ => z ^ 2) hp)
  have hLocal (a : ℝ) (ha : 0 < a) (hat : a ≤ t)
      (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
      (χ : Space d → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :=
    compact_chain_for_density ρ v g hweak hρSobolev a t T M ha hat htT hM hρM hρcont hu
      hJw (coord_integrable hG) hJw2 (coord_integrable_sq hG.aestronglyMeasurable hG2)
      β hβ χ hχ hχc
  let μ := SlabMeasure d t
  have hslab (a : ℝ) (ha : 0 ≤ a) :
      ((volume.restrict (Ioc a t)).prod volume : Measure (ℝ × Space d)) ≤ SlabMeasure d T :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha htT.le) le_rfl) le_rfl
  have hμ : μ ≤ SlabMeasure d T := hslab 0 le_rfl
  have huμ := hu.mono_measure hμ
  have hJμ := hJ.mono_measure hμ
  have hGμ := hG.mono_measure hμ
  have hPμ := hP.filter_mono (ae_mono hμ)
  have hpos : ∀ᵐ p ∂μ, 0 < u p := hPμ.mono fun _ hp => hp.1
  have huMb : ∀ᵐ p ∂μ, |u p| ≤ M := hPμ.mono fun _ hp =>
    (abs_of_pos hp.1).symm ▸ hp.2.1
  have hEDiv : Integrable (fun p => inner ℝ (J p) (G p) / u p) μ :=
    integrable_inner_div huμ.aestronglyMeasurable hJμ.aestronglyMeasurable
      hGμ.aestronglyMeasurable hpos (hJwt.mono_measure hμ) (hFisher t ht.le)
  have hJG : Integrable (fun p => inner ℝ (J p) (G p)) μ := by
    apply (integrable_mul_bounded hEDiv huμ.aestronglyMeasurable huMb).congr
    filter_upwards [hpos] with p hp
    change u p * (inner ℝ (J p) (G p) / u p) = _
    field_simp [hp.ne']
  have hChain (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
      (χ : Space d → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
      (∫ x, χ x * β (ρ t x)) - (∫ x, χ x * β (ρ 0 x)) =
        -(∫ p, chainIntegrand u J G β χ p ∂μ) := by
    obtain ⟨K, hK⟩ := hχc.exists_bound_of_continuous hχ.continuous
    have hF := integrable_chainIntegrand huμ.aestronglyMeasurable huMb hJG hβ hχ.continuous hK
      (integrable_fderiv_compact hχ hχc hJμ)
    apply chain_limit_left ρ hρcont ht hρM β hβ.continuous χ hχ.continuous hχc _ hF
    intro a ha hat
    rw [hLocal a ha hat β hβ χ hχ hχc]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hP.filter_mono (ae_mono (hslab a ha.le))] with p hp
    have he (i : Fin d) : ρ p.1 p.2 * v p.1 p.2 i = J p i :=
      congrArg (fun w : Space d => w i) hp.2.2
    simp only [he, chainIntegrand]
    exact coordinate_chain_integrand χ p.2 (J p) (G p) (deriv β (u p)) (deriv (deriv β) (u p))
  have hρslice (s : ℝ) (hs : 0 ≤ s) : Continuous (ρ s) :=
    hρcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hs, mem_univ _⟩)
  have hLogρ (s : ℝ) (hs : 0 ≤ s) : Integrable (fun x => Real.log (ρ s x) * ρ s x) :=
    integrable_density_log (hρmass s hs).1
      ((hρslice s hs).measurable.log.aestronglyMeasurable)
      (Eventually.of_forall fun x => (hρpos s hs x).le) (hLogDensity s hs)
  have hRegular (s : ℝ) (hs : 0 ≤ s) := integral_regularEntropy_tendsto
    (hρmass s hs).1 (M := M)
    (Eventually.of_forall fun x => ⟨hρpos s hs x, (le_abs_self _).trans (hρM s hs x)⟩)
    (hLogρ s hs)
  have hEnt :
      (∫ x, Real.log (ρ t x) * ρ t x) - (∫ x, Real.log (ρ 0 x) * ρ 0 x) =
        -(∫ p, inner ℝ (J p) (G p) / u p ∂μ) := by
    let m (n : ℕ) (p : ℝ × Space d) :=
      u p * deriv (deriv (regularEntropy (logParameter n))) (u p)
    have hm (n : ℕ) : AEStronglyMeasurable (m n) μ := by
      have hd : ContDiff ℝ 1 (deriv (regularEntropy (logParameter n))) :=
        (regularEntropy_smooth (logParameter_pos n).ne').deriv'
      exact huμ.aestronglyMeasurable.mul
        (hd.continuous_deriv_one.comp_aestronglyMeasurable huμ.aestronglyMeasurable)
    have hright := integral_mul_tendsto_of_bound hEDiv hm (C := 3)
      (fun n => hpos.mono fun p hp => regularEntropy_second_factor (logParameter_pos n).ne' hp)
      (hpos.mono fun p hp => regularEntropy_second_tendsto hp)
    simp only [one_mul] at hright
    have hn (n : ℕ) :
        (∫ x, regularEntropy (logParameter n) (ρ t x)) -
          (∫ x, regularEntropy (logParameter n) (ρ 0 x)) =
        -(∫ p, m n p * (inner ℝ (J p) (G p) / u p) ∂μ) := by
      have hc := chain_remove_cutoff ρ J G huμ.aestronglyMeasurable huMb hJμ hJG hChain
        (regularEntropy_smooth (logParameter_pos n).ne')
        ((hRegular t ht.le).1 n) ((hRegular 0 le_rfl).1 n)
        (W := fun _ => 1) contDiff_const (C := 1) (fun _ => by norm_num)
        (by simp : Integrable (fun p => fderiv ℝ (fun _ : Space d => (1 : ℝ)) p.2 (J p)) μ)
      have hf (x j : Space d) : fderiv ℝ (fun _ : Space d => (1 : ℝ)) x j = 0 := by simp
      simp only [one_mul, chainIntegrand, hf, mul_zero, zero_add] at hc
      rw [hc]
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hpos] with p hp
      change _ * inner ℝ (J p) (G p) = (u p * _) * (inner ℝ (J p) (G p) / u p)
      field_simp [hp.ne'] <;> ring
    exact tendsto_nhds_unique ((hRegular t ht.le).2.sub (hRegular 0 le_rfl).2)
      (hright.neg.congr fun n => (hn n).symm)
  let l : Space d → ℝ := fun x => Real.log (R x)
  have hl : ContDiff ℝ ∞ l := hR.log (fun x => (hRpos x).ne')
  let H : ℝ × Space d → Space d := fun p => gradient l p.2
  have hl1 : ContDiff ℝ 1 l := hl.of_le (by simp)
  have hH : Continuous H :=
    (((InnerProductSpace.toDual ℝ (Space d)).symm.continuous).comp
      (hl1.continuous_fderiv one_ne_zero)).comp continuous_snd
  have hRefD : Integrable (fun p => inner ℝ (J p) (H p)) μ :=
    integrable_inner_weighted hJμ.aestronglyMeasurable hH.aestronglyMeasurable
      hpos (hJwt.mono_measure hμ) (hGradReference t ht.le)
  have hLogR (s : ℝ) (hs : 0 ≤ s) : Integrable (fun x => l x * ρ s x) :=
    integrable_density_log (hρmass s hs).1 hl.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (hρpos s hs x).le) (hLogReference s hs)
  have hRef :
      (∫ x, l x * ρ t x) - (∫ x, l x * ρ 0 x) = -(∫ p, inner ℝ (J p) (H p) ∂μ) := by
    let W (n : ℕ) (x : Space d) := referenceTruncation (logParameter n) (l x)
    have hW (n : ℕ) : ContDiff ℝ 1 (W n) :=
      ((referenceTruncation_smooth (logParameter n)).comp hl).of_le (by simp)
    have hleft (s : ℝ) (hs : 0 ≤ s) :
        Tendsto (fun n => ∫ x, W n x * ρ s x) atTop (𝓝 (∫ x, l x * ρ s x)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖l x * ρ s x‖)
      · intro n
        exact ((hW n).continuous.mul (hρslice s hs)).aestronglyMeasurable
      · exact (hLogR s hs).norm
      · intro n
        exact Eventually.of_forall fun x => by
          simp only [norm_mul]
          exact mul_le_mul_of_nonneg_right (referenceTruncation_abs_le _ _) (norm_nonneg _)
      · exact Eventually.of_forall fun x => (referenceTruncation_tendsto (l x)).mul_const (ρ s x)
    let m (n : ℕ) (p : ℝ × Space d) := deriv (referenceTruncation (logParameter n)) (l p.2)
    have hm (n : ℕ) : AEStronglyMeasurable (m n) μ := by
      have hd : ContDiff ℝ 1 (referenceTruncation (logParameter n)) :=
        (referenceTruncation_smooth _).of_le (by simp)
      exact (hd.continuous_deriv_one.comp (hl.continuous.comp continuous_snd)).aestronglyMeasurable
    have hbd (n : ℕ) : ∀ᵐ p ∂μ, ‖m n p‖ ≤ 1 :=
      Eventually.of_forall fun p => referenceTruncation_deriv_bound _ _
    have hright := integral_mul_tendsto_of_bound hRefD hm hbd
      (Eventually.of_forall fun p => referenceTruncation_deriv_tendsto (l p.2))
    simp only [one_mul] at hright
    have he (n : ℕ) (p : ℝ × Space d) :
        fderiv ℝ (W n) p.2 (J p) = m n p * inner ℝ (J p) (H p) :=
      fderiv_referenceTruncation (hl.differentiable (by simp)) _ _ _
    have hn (n : ℕ) :
        (∫ x, W n x * ρ t x) - (∫ x, W n x * ρ 0 x) =
          -(∫ p, m n p * inner ℝ (J p) (H p) ∂μ) := by
      have hD : Integrable (fun p => fderiv ℝ (W n) p.2 (J p)) μ :=
        (integrable_mul_bounded hRefD (hm n) (hbd n)).congr
          (Eventually.of_forall fun p => (he n p).symm)
      have hc := chain_remove_cutoff ρ J G huμ.aestronglyMeasurable huMb hJμ hJG hChain
        (β := id) contDiff_id (hρmass t ht.le).1 (hρmass 0 le_rfl).1
        (hW n) (fun x => referenceTruncation_bound (logParameter_pos n) (l x)) hD
      simpa only [id_eq, chainIntegrand, deriv_id', deriv_id'', deriv_const, mul_zero, zero_mul,
        add_zero, one_mul, he] using hc
    exact tendsto_nhds_unique ((hleft t ht.le).sub (hleft 0 le_rfl))
      (hright.neg.congr fun n => (hn n).symm)
  have hsplit (s : ℝ) (hs : 0 ≤ s) :
      RelativeEntropy ρ R s =
        (∫ x, Real.log (ρ s x) * ρ s x) - (∫ x, l x * ρ s x) := by
    rw [RelativeEntropy, ← integral_sub (hLogρ s hs) (hLogR s hs)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change Real.log (ρ s x / R x) * ρ s x =
        Real.log (ρ s x) * ρ s x - Real.log (R x) * ρ s x
      rw [Real.log_div (hρpos s hs x).ne' (hRpos x).ne', sub_mul])
  let Q : ℝ × Space d → ℝ := fun p =>
    inner ℝ (v p.1 p.2) (LogGradient ρ g p.1 p.2 - H p) * u p
  have hQ : (fun p => inner ℝ (J p) (G p) / u p - inner ℝ (J p) (H p)) =ᵐ[μ] Q := by
    filter_upwards [hPμ] with p hp
    change _ = inner ℝ (v p.1 p.2) ((u p)⁻¹ • G p - H p) * u p
    rw [← hp.2.2, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, div_eq_mul_inv]
    ring
  have hQi : Integrable Q μ := (hEDiv.sub hRefD).congr hQ
  change RelativeEntropy ρ R t - RelativeEntropy ρ R 0 =
    -(∫ s in (0 : ℝ)..t, ∫ x, Q (s,x))
  rw [hsplit t ht.le, hsplit 0 le_rfl, intervalIntegral.integral_of_le ht.le,
    ← integral_prod Q hQi]
  change _ = -(∫ p, Q p ∂μ)
  rw [← integral_congr_ae hQ, integral_sub hEDiv hRefD]
  linarith only [hEnt, hRef]
