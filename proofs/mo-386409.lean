import OMAStatements.S_mo_386409

noncomputable section

/-
Crux (shortPiecesHessian). For every finite-dimensional real normed space E,
compact Hausdorff smooth manifold M modeled on E, and metric g : Metric E M,
there exists δ : ℝ with 0 < δ such that for every γ : ℝ → M with
IsGeodesic g γ, every k n : ℕ, every V : (Fin n → ℝ) × ℝ → M with
IsFixedEndpointVariation γ V, and every v : Fin n → ℝ, the following holds.
If length g γ < δ * ((k : ℝ) + 1) and for every i : Fin k, with
t = ((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1), one has
  fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E) (γ t) (V (p, t))) 0 v = 0,
then
  0 ≤ iteratedFDeriv ℝ 2 (fun p : Fin n → ℝ => energy g (fun t => V (p, t)))
    0 (fun _ => v).
-/

open OMA.S_mo_386409
open Set
open scoped ContDiff ENNReal Manifold

section

open MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integral_lower_bound_of_zero_endpoint
    {a b A B D speed : ℝ} (hab : a < b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hspeed : 0 ≤ speed) {z dz : ℝ → E} {qform : ℝ → ℝ}
    (hz : ContinuousOn z (Icc a b)) (hdz : ContinuousOn dz (Icc a b))
    (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (dz t) t) (hza : z a = 0)
    (hqform : ContinuousOn qform (Icc a b))
    (hpoint : ∀ t ∈ Icc a b, A * ‖dz t‖ ^ 2 - B * speed * ‖z t‖ * ‖dz t‖ -
      D * speed ^ 2 * ‖z t‖ ^ 2 ≤ qform t) :
    (A - B * (speed * (b - a)) - D * (speed * (b - a)) ^ 2) *
      (∫ t in a..b, ‖dz t‖ ^ 2) ≤ ∫ t in a..b, qform t := by
  let q : ℝ := ∫ t in a..b, ‖dz t‖
  let r : ℝ := ∫ t in a..b, ‖dz t‖ ^ 2
  have intNorm : IntervalIntegrable (fun t => ‖dz t‖) volume a b :=
    hdz.norm.intervalIntegrable_of_Icc hab.le
  have intSq : IntervalIntegrable (fun t => ‖dz t‖ ^ 2) volume a b :=
    (hdz.norm.pow 2).intervalIntegrable_of_Icc hab.le
  have hq : 0 ≤ q := integral_nonneg hab.le fun _ _ => norm_nonneg _
  have hzq (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ q := by
    have sub : Icc a t ⊆ Icc a b := fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩
    have integral := integral_eq_sub_of_hasDerivAt_of_le ht.1 (hz.mono sub)
      (fun x hx => hz' x ⟨hx.1, hx.2.trans_le ht.2⟩)
      ((hdz.mono sub).intervalIntegrable_of_Icc ht.1)
    rw [hza, sub_zero] at integral
    rw [← integral]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (integral_mono_interval (le_refl a) ht.1 ht.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) intNorm)
  have hqr : q ^ 2 ≤ (b - a) * r := by
    let c := q / (b - a)
    have hpoly (t : ℝ) : ‖dz t‖ ^ 2 - (2 * c) * ‖dz t‖ + c ^ 2 = (‖dz t‖ - c) ^ 2 := by
      ring
    have hnonneg := integral_nonneg (μ := volume) (f := fun t =>
        ‖dz t‖ ^ 2 - (2 * c) * ‖dz t‖ + c ^ 2) hab.le
      (fun t _ => by rw [hpoly]; positivity)
    rw [integral_add (intSq.sub (intNorm.const_mul _)) (intervalIntegrable_const),
      integral_sub intSq (intNorm.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      smul_eq_mul] at hnonneg
    change 0 ≤ r - 2 * c * q + (b - a) * c ^ 2 at hnonneg
    have hc : (b - a) * c = q := by
      dsimp [c]
      field_simp [ne_of_gt (sub_pos.mpr hab)]
    calc
      q ^ 2 = (b - a) * (2 * c * q - (b - a) * c ^ 2) := by
        rw [show (b - a) * (2 * c * q - (b - a) * c ^ 2) =
            2 * ((b - a) * c) * q - ((b - a) * c) ^ 2 by ring, hc]
        ring
      _ ≤ (b - a) * r := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcoeff : 0 ≤ B * speed := mul_nonneg hB hspeed
  have hcoeff' : 0 ≤ D * speed ^ 2 := mul_nonneg hD (sq_nonneg _)
  have hint : A * r - B * speed * q ^ 2 - D * speed ^ 2 * (b - a) * q ^ 2 ≤
      ∫ t in a..b, qform t := by
    have h := integral_mono_on hab.le
      (((intSq.const_mul A).sub (intNorm.const_mul (B * speed * q))).sub
        (intervalIntegrable_const (c := D * speed ^ 2 * q ^ 2)))
      (hqform.intervalIntegrable_of_Icc hab.le) (fun t ht => ?_)
    · rw [integral_sub ((intSq.const_mul A).sub (intNorm.const_mul (B * speed * q)))
        (intervalIntegrable_const), integral_sub (intSq.const_mul A)
        (intNorm.const_mul (B * speed * q)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
      change A * r - B * speed * q * q - (b - a) * (D * speed ^ 2 * q ^ 2) ≤ _ at h
      convert h using 1 <;> ring
    refine le_trans ?_ (hpoint t ht)
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hzq t ht) hcoeff) (norm_nonneg (dz t))
    have hr := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (z t)) (hzq t ht) 2) hcoeff'
    linarith
  refine le_trans ?_ hint
  have h1 := mul_le_mul_of_nonneg_left hqr hcoeff
  have h2 := mul_le_mul_of_nonneg_left hqr
    (show 0 ≤ D * speed ^ 2 * (b - a) by positivity)
  nlinarith only [h1, h2]

end

section

open MeasureTheory Filter
open scoped Topology

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem hasFDerivAt_intervalIntegral_of_continuousOn
    {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U) {a b : ℝ} (hab : a ≤ b)
    {f : P → ℝ → F} {f' : P → ℝ → P →L[ℝ] F}
    (hf : ContinuousOn (fun z : P × ℝ => f z.1 z.2) (U ×ˢ Icc a b))
    (hf' : ContinuousOn (fun z : P × ℝ => f' z.1 z.2) (U ×ˢ Icc a b))
    (hderiv : ∀ x ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun y => f y t) (f' x t) x) :
    HasFDerivAt (fun x => ∫ t in a..b, f x t) (∫ t in a..b, f' p t) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  have hr : 0 < ε / 2 := by positivity
  have hsub : Metric.closedBall p (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p (ε / 2)).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (hf'.mono (Set.prod_mono hsub Subset.rfl))
  have hslice (x : P) (hx : x ∈ U) : ContinuousOn (f x) (Icc a b) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, ht⟩)
  have hslice' : ContinuousOn (f' p) (Icc a b) :=
    hf'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hp, ht⟩)
  have hui : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball p (ε / 2)) (bound := fun _ => C) (Metric.ball_mem_nhds _ hr) ?_
    ((hslice p hp).intervalIntegrable_of_Icc hab)
    ((hslice'.mono hui).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_
  · filter_upwards [hU.mem_nhds hp] with x hx
    exact ((hslice x hx).mono hui).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht x hx =>
      hC (x, t) ⟨Metric.ball_subset_closedBall hx, hui ht⟩
  · exact Eventually.of_forall fun t ht x hx =>
      hderiv x (hsub (Metric.ball_subset_closedBall hx)) t (hui ht)

private theorem hasFDerivAt_fderiv_intervalIntegral
    {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U) {a b : ℝ} (hab : a ≤ b)
    {f : P → ℝ → F} {f' : P → ℝ → P →L[ℝ] F}
    {f'' : P → ℝ → P →L[ℝ] P →L[ℝ] F}
    (hf : ContinuousOn (fun z : P × ℝ => f z.1 z.2) (U ×ˢ Icc a b))
    (hf' : ContinuousOn (fun z : P × ℝ => f' z.1 z.2) (U ×ˢ Icc a b))
    (hf'' : ContinuousOn (fun z : P × ℝ => f'' z.1 z.2) (U ×ˢ Icc a b))
    (hderiv : ∀ x ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun y => f y t) (f' x t) x)
    (hderiv' : ∀ x ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun y => f' y t) (f'' x t) x) :
    HasFDerivAt (fderiv ℝ (fun x => ∫ t in a..b, f x t)) (∫ t in a..b, f'' p t) p := by
  refine (hasFDerivAt_intervalIntegral_of_continuousOn hU hp hab hf' hf'' hderiv').congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hp] with x hx
  exact (hasFDerivAt_intervalIntegral_of_continuousOn hU hx hab hf hf' hderiv).fderiv

end

section

open MeasureTheory

private theorem eqOn_constant_of_reparametrization_tests {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (h : ∀ η : ℝ → ℝ, ContDiffOn ℝ ∞ η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      (∫ t in (0 : ℝ)..1, f t * derivWithin η (Icc 0 1) t) = 0) :
    EqOn f (fun _ => f 0) (Icc 0 1) := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, f t
  let F : ℝ → ℝ := fun t => f (projIcc 0 1 zero_le_one t) - c
  have hF : Continuous F :=
    (hf.continuousOn.restrict.comp continuous_projIcc).sub continuous_const
  have hFc : EqOn F (fun t => f t - c) (Icc 0 1) := by
    intro t ht
    change f (projIcc 0 1 zero_le_one t) - c = f t - c
    rw [projIcc_of_mem zero_le_one ht]
  let η : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, F u
  have heta (t : ℝ) : HasDerivAt η (F t) t := by
    apply intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    · exact hF.stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hF.continuousAt
  have hη' : EqOn (derivWithin η (Icc 0 1)) (fun t => f t - c) (Icc 0 1) := by
    intro t ht
    rw [(heta t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht), hFc ht]
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) := by
    rw [contDiffOn_infty_iff_derivWithin uniqueDiffOn_Icc_zero_one]
    exact ⟨fun t _ => (heta t).differentiableAt.differentiableWithinAt,
      (hf.sub contDiffOn_const).congr hη'⟩
  have ha : η 0 = 0 := intervalIntegral.integral_same
  have hi : IntervalIntegrable f volume 0 1 :=
    hf.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hb : η 1 = 0 := by
    unfold η
    rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le zero_le_one] using hFc),
      intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const]
    simp [c]
  have ht := h η hη ha hb
  have htest : (∫ t in (0 : ℝ)..1, f t * (f t - c)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun t => f t * derivWithin η (Icc 0 1) t) ?_).trans ht
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp
    rw [hη' ht]
  have hmean : (∫ t in (0 : ℝ)..1, (f t - c)) = 0 := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const]
    simp [c]
  have hfc : ContinuousOn (fun t => f t - c) (Icc 0 1) :=
    hf.continuousOn.sub continuousOn_const
  have hsq : (∫ t in (0 : ℝ)..1, (f t - c) ^ 2) = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (f t * (f t - c) - c * (f t - c)) := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = 0 := by
        have hleft : IntervalIntegrable (fun t => f t * (f t - c)) volume 0 1 :=
          (hf.continuousOn.mul hfc).intervalIntegrable_of_Icc zero_le_one
        have hright : IntervalIntegrable (fun t => c * (f t - c)) volume 0 1 :=
          (hfc.const_mul c).intervalIntegrable_of_Icc zero_le_one
        rw [intervalIntegral.integral_sub hleft hright,
          intervalIntegral.integral_const_mul, htest, hmean, mul_zero, sub_zero]
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Filter.Eventually.of_forall fun t => sq_nonneg (f t - c))
    ((hfc.pow 2).intervalIntegrable_of_Icc zero_le_one)).mp hsq
  have hae' : (fun t => (f t - c) ^ 2) =ᵐ[volume.restrict (Icc 0 1)] fun _ => 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hae
  have hzero := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae' (hfc.pow 2) continuousOn_const
  have hc (t : ℝ) (ht : t ∈ Icc 0 1) : f t = c := by
    have h := hzero ht
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  intro t ht
  exact (hc t ht).trans (hc 0 ⟨le_rfl, zero_le_one⟩).symm

end


section

open MeasureTheory Filter
open scoped Topology

private theorem eqOn_zero_of_smooth_tests {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo a b →
      (∫ t in a..b, f t * η t) = 0) : EqOn f 0 (Ioo a b) := by
  intro t ht
  by_contra! hne
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hcont := (hf t ht').continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hp : 0 < f t * f t := mul_self_pos.mpr hne
  have hnbd : {s : ℝ | 0 < f s * f t} ∩ Ioo a b ∈ 𝓝 t :=
    inter_mem ((hcont.mul continuousAt_const).preimage_mem_nhds (Ioi_mem_nhds hp))
      (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnbd
  let bump : ContDiffBump t := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let η : ℝ → ℝ := fun s => bump s * f t
  have hη : ContDiff ℝ ∞ η := bump.contDiff.mul contDiff_const
  have hv (s : ℝ) (hs : s ∉ Metric.ball t r) : bump s = 0 := by
    by_contra! hn
    have hm : s ∈ Function.support (bump : ℝ → ℝ) := hn
    rw [bump.support_eq] at hm
    exact hs (Metric.ball_subset_ball (show r / 2 ≤ r by linarith) hm)
  have hηsupp : tsupport η ⊆ Ioo a b := by
    refine tsupport_mul_subset_left.trans ?_
    rw [bump.tsupport_eq]
    exact fun s hs => (hball (Metric.closedBall_subset_ball (show r / 2 < r by linarith) hs)).2
  let F : ℝ → ℝ := fun s => f s * η s
  have hz : (∫ s in a..b, F s) = 0 := htest η hη hηsupp
  have hF : ContinuousOn F (Icc a b) := hf.mul hη.continuous.continuousOn
  have hnon (s : ℝ) : 0 ≤ F s := by
    change 0 ≤ f s * (bump s * f t)
    rw [mul_left_comm]
    by_cases hs : s ∈ Metric.ball t r
    · exact mul_nonneg bump.nonneg (hball hs).1.le
    · rw [hv s hs, zero_mul]
  have hab := ht.1.trans ht.2
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Eventually.of_forall hnon) (hF.intervalIntegrable_of_Icc hab.le)).mp hz
  have hae' : F =ᵐ[volume.restrict (Icc a b)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hae
  have hzero : F t = 0 := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae' hF continuousOn_const ht'
  have htone : bump t = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  exact hp.ne' (by simpa [F, η, htone] using hzero)

end

private theorem uniform_coercivity_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContinuousOn B K) (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K, ∀ v : E, A * ‖v‖ ^ 2 ≤ B x v v := by
  let S := K ×ˢ Metric.sphere (0 : E) 1
  let F : E × E → ℝ := fun z => B z.1 z.2 z.2
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hF : ContinuousOn F S :=
    ((hB.comp continuous_fst.continuousOn (fun _ hz => hz.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hunit {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have hchoose : ∃ A : ℝ, 0 < A ∧ ∀ z ∈ S, A ≤ F z := by
    by_cases hne : S.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hF
      refine ⟨F z, hpos z.1 hz.1 z.2 ?_, hmin⟩
      intro hzero
      have hz' := hz.2
      rw [mem_sphere_zero_iff_norm, hzero, norm_zero] at hz'
      exact zero_ne_one hz'
    · exact ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨A, hA, hbnd⟩ := hchoose
  refine ⟨A, hA, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let u : E := ‖v‖⁻¹ • v
  have hu : (x, u) ∈ S := ⟨hx, hunit hv⟩
  have hvu : ‖v‖ • u = v := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  calc
    A * ‖v‖ ^ 2 ≤ F (x, u) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hbnd _ hu) (sq_nonneg _)
    _ = B x (‖v‖ • u) (‖v‖ • u) := by
      simp only [F, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = B x v v := by rw [hvu]


section

open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem contMDiff_const_tangent (w : E) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : E => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  intro x
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := E)) x
  have hchart (y : E) : y ∈ (chartAt E x).source := by
    change y ∈ (OpenPartialHomeomorph.refl E).source
    simp
  have hsource (y : E) : y ∈ e.baseSet := by simpa [e] using hchart y
  refine (e.contMDiffAt_iff (e.mem_source.mpr (hsource x))).2 ⟨contMDiffAt_id, ?_⟩
  have hcoords : (fun y : E => (e (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E)).2) =
      fun _ => w := by
    funext y
    calc
      _ = e.continuousLinearMapAt ℝ y (w : TangentSpace 𝓘(ℝ, E) y) :=
        (e.continuousLinearMapAt_apply_of_mem ℝ (hsource y) (w : TangentSpace 𝓘(ℝ, E) y)).symm
      _ = w := by
        change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ y w = w
        rw [TangentBundle.continuousLinearMapAt_trivializationAt (hchart y), extChartAt_model_space_eq_id]
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : E → E) y) w = w
        rw [mfderiv_id]
        rfl
  rw [hcoords]
  exact contMDiffAt_const

set_option maxHeartbeats 1000000 in
private theorem contDiffOn_speedSquared_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : Metric E M) {U : Set P} (hU : IsOpen U)
    {V : P × ℝ → M} (hV : ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => speedSquared g (fun t => V (z.1, t)) z.2)
      (U ×ˢ Icc 0 1) := by
  let S : Set (P × ℝ) := U ×ˢ Icc 0 1
  let J := 𝓘(ℝ, P × ℝ)
  let I := 𝓘(ℝ, E)
  let w : P × ℝ := (0, 1)
  have huniq : UniqueMDiffOn J S := by
    rw [show J = 𝓘(ℝ, P).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod]
    exact hU.uniqueMDiffOn.prod uniqueDiffOn_Icc_zero_one.uniqueMDiffOn
  let L : P × ℝ → TangentBundle I M := fun z => ⟨V z, mfderivWithin J I V S z w⟩
  have htangent : ContMDiffOn (J.prod J) (I.prod 𝓘(ℝ, E)) ∞
      (tangentMapWithin J I V S) (π (P × ℝ) (TangentSpace J) ⁻¹' S) :=
    hV.contMDiffOn_tangentMapWithin (m := ∞) (by simp) huniq
  have hL : ContMDiffOn J (I.prod 𝓘(ℝ, E)) ∞ L S :=
    htangent.comp (contMDiff_const_tangent w).contMDiffOn (fun _ hz => hz)
  letI : RiemannianBundle (TangentSpace I (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M)) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let vel (z : P × ℝ) : TangentSpace I (V z) := mfderivWithin J I V S z w
  have hinnerM : ContMDiffOn J 𝓘(ℝ, ℝ) ∞
      (fun z => g.inner (V z) (mfderivWithin J I V S z w) (mfderivWithin J I V S z w)) S := by
    exact ContMDiffOn.inner_bundle (b := V) (v := vel) (w := vel) hL hL
  have hinner := hinnerM.contDiffOn
  refine hinner.congr ?_
  rintro ⟨p, t⟩ hpt
  obtain ⟨hp, ht⟩ := hpt
  change g.inner (V (p, t)) _ _ = g.inner (V (p, t)) _ _
  have hd : HasFDerivAt (fun s : ℝ => (p, s)) (ContinuousLinearMap.inr ℝ P ℝ) t := by
    have hj : ContinuousLinearMap.inr ℝ P ℝ =
        (0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ) := by
      ext s <;> rfl
    rw [hj]
    exact (hasFDerivAt_const (𝕜 := ℝ) (c := p) t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  have hs : MapsTo (fun s : ℝ => (p, s)) (Icc 0 1) S := fun _ hs => ⟨hp, hs⟩
  have hvel := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := J) (I'' := I) t
    ((hV (p, t) ⟨hp, ht⟩).mdifferentiableWithinAt (by simp))
    hd.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt hs
    (uniqueDiffOn_Icc_zero_one.uniqueMDiffOn t ht)
  rw [mfderivWithin_eq_fderivWithin, hd.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc_zero_one t ht)] at hvel
  have heval := congrArg (fun D : ℝ →L[ℝ] TangentSpace I (V (p, t)) => D 1) hvel
  change mfderivWithin 𝓘(ℝ, ℝ) I (fun s => V (p, s)) (Icc 0 1) t 1 =
    mfderivWithin J I V S (p, t) w at heval
  exact congrArg (fun x => g.inner (V (p, t)) x x) heval

end


section

open MeasureTheory Filter
open scoped Topology

private theorem reparametrization_mapsTo
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (ha : η 0 = 0) (hb : η 1 = 0) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∀ s ∈ U, MapsTo (fun t => t + s * η t) (Icc 0 1) (Icc 0 1) := by
  let d := derivWithin η (Icc 0 1)
  have hd : ContDiffOn ℝ ∞ d (Icc 0 1) :=
    (contDiffOn_infty_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hη |>.2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  let R := |K| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let U := Metric.ball (0 : ℝ) (1 / R)
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  intro s hs
  have hs' : |s| < 1 / R := by simpa [U, Real.dist_eq] using hs
  have hsmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |s * d t| < 1 := by
    rw [abs_mul]
    have hdt : |d t| ≤ R := (hK t ht).trans (by dsimp [R]; linarith [le_abs_self K])
    exact (mul_le_mul_of_nonneg_left hdt (abs_nonneg _)).trans_lt ((lt_div_iff₀ hR).mp hs')
  let φ : ℝ → ℝ := fun t => t + s * η t
  have hφ : ContinuousOn φ (Icc 0 1) := continuous_id.continuousOn.add (hη.continuousOn.const_mul _)
  have hφ' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt φ (1 + s * d t) t := by
    have hti : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hηt := ((hη.differentiableOn (by simp)) t hti).hasDerivWithinAt
    have hda := hηt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hasDerivAt_id t).add (hda.const_mul s)
  have hmono : MonotoneOn φ (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hφ
    · rw [interior_Icc]
      exact fun t ht => (hφ' t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ' t ht).deriv]
      linarith [(abs_lt.mp (hsmall t (Ioo_subset_Icc_self ht))).1]
  intro t ht
  have hlow := hmono (left_mem_Icc.mpr (by norm_num)) ht ht.1
  have hupp := hmono ht (right_mem_Icc.mpr (by norm_num)) ht.2
  exact ⟨by simpa [φ, ha] using hlow, by simpa [φ, hb] using hupp⟩

private theorem speedSquared_reparametrization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : Metric E M) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1))
    {φ : ℝ → ℝ} (hφ : MapsTo φ (Icc 0 1) (Icc 0 1))
    {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : HasDerivWithinAt φ d (Icc 0 1) t) :
    speedSquared g (γ ∘ φ) t = d ^ 2 * speedSquared g γ (φ t) := by
  have hchain := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, E)) t
    ((hγ (φ t) (hφ ht)).mdifferentiableWithinAt (by simp))
    hd.differentiableWithinAt.mdifferentiableWithinAt hφ
    (uniqueDiffOn_Icc_zero_one.uniqueMDiffOn t ht)
  rw [mfderivWithin_eq_fderivWithin, hd.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc_zero_one t ht)] at hchain
  have heval := congrArg (fun A : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) ((γ ∘ φ) t) => A 1) hchain
  change (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ φ) (Icc 0 1) t) 1 =
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) (φ t))
      ((ContinuousLinearMap.toSpanSingleton ℝ d) 1) at heval
  rw [ContinuousLinearMap.toSpanSingleton_apply_one] at heval
  unfold speedSquared
  simp only [Function.comp_apply]
  rw [heval]
  have hv : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) (φ t)) d =
      d • (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) (φ t)) 1 := by
    calc
      _ = (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) (φ t)) (d • (1 : ℝ)) := by
        rw [smul_eq_mul, mul_one]
      _ = _ := map_smul _ _ _
  simp only [hv, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
private theorem geodesic_reparametrization_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : Metric E M) {γ : ℝ → M} (hγ : IsGeodesic g γ)
    (hf : ContDiffOn ℝ ∞ (speedSquared g γ) (Icc 0 1))
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (ha : η 0 = 0) (hb : η 1 = 0) :
    (∫ t in (0 : ℝ)..1, speedSquared g γ t * derivWithin η (Icc 0 1) t) = 0 := by
  let J := Icc (0 : ℝ) 1
  let f := speedSquared g γ
  let df := derivWithin f J
  let dη := derivWithin η J
  have hdf : ContDiffOn ℝ ∞ df J :=
    (contDiffOn_infty_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hf |>.2
  have hdη : ContDiffOn ℝ ∞ dη J :=
    (contDiffOn_infty_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hη |>.2
  have hf' (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt f (df t) J t :=
    ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hη' (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt η (dη t) J t :=
    ((hη.differentiableOn (by simp)) t ht).hasDerivWithinAt
  obtain ⟨U, hU, h0, hmap⟩ := reparametrization_mapsTo hη ha hb
  let φ : ℝ × ℝ → ℝ := fun z => z.2 + z.1 * η z.2
  have hφmaps : MapsTo φ (U ×ˢ J) J := fun z hz => hmap z.1 hz.1 hz.2
  have hηz : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => η z.2) (U ×ˢ J) :=
    hη.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hφ : ContDiffOn ℝ ∞ φ (U ×ˢ J) :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.mul hηz)
  let V : ℝ × ℝ → M := γ ∘ φ
  have hV : IsFixedEndpointVariation (E := E) γ V :=
    ⟨U, hU, h0, hγ.1.comp hφ.contMDiffOn hφmaps,
      fun t _ => by simp [V, φ], fun s _ => by simp [V, φ, ha, hb]⟩
  let w : ℝ × ℝ → ℝ := fun z => 1 + z.1 * dη z.2
  have hw : ContinuousOn w (U ×ˢ J) :=
    continuousOn_const.add (continuous_fst.continuousOn.mul
      (hdη.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)))
  let F : ℝ → ℝ → ℝ := fun s t => w (s, t) ^ 2 * f (φ (s, t))
  let G : ℝ × ℝ → ℝ := fun z =>
    2 * w z * dη z.2 * f (φ z) + w z ^ 2 * df (φ z) * η z.2
  have hdηz : ContinuousOn (fun z : ℝ × ℝ => dη z.2) (U ×ˢ J) :=
    hdη.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hfφ := hf.continuousOn.comp hφ.continuousOn hφmaps
  have hdfφ := hdf.continuousOn.comp hφ.continuousOn hφmaps
  have hF : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (U ×ˢ J) := (hw.pow 2).mul hfφ
  have hG : ContinuousOn G (U ×ˢ J) :=
    (((hw.const_mul 2).mul hdηz).mul hfφ).add (((hw.pow 2).mul hdfφ).mul hηz.continuousOn)
  have hpartial (s : ℝ) (hs : s ∈ U) (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun a => F a t) (G (s, t)) s := by
    have hws : HasDerivAt (fun a => w (a, t)) (dη t) s := by
      simpa [w] using ((hasDerivAt_id s).mul_const (dη t)).const_add 1
    have hφs : HasDerivAt (fun a => φ (a, t)) (η t) s := by
      simpa [φ] using ((hasDerivAt_id s).mul_const (η t)).const_add t
    have hfs : HasDerivAt (fun a => f (φ (a, t))) (df (φ (s, t)) * η t) s := by
      change HasDerivAt (f ∘ fun a => φ (a, t)) (df (φ (s, t)) * η t) s
      exact ((hf' (φ (s, t)) (hmap s hs ht)).comp s hφs.hasDerivWithinAt
        (show MapsTo (fun a => φ (a, t)) U J from fun a ha => hmap a ha ht)).hasDerivAt
        (hU.mem_nhds hs)
    change HasDerivAt (fun a => w (a, t) ^ 2 * f (φ (a, t))) _ s
    apply ((hws.pow 2).mul hfs).congr_deriv
    norm_num [G] <;> ring
  have hGop : ContinuousOn (fun z => ContinuousLinearMap.toSpanSingleton ℝ (G z)) (U ×ˢ J) := by
    have heq (r : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ r =
        r • ContinuousLinearMap.id ℝ ℝ := by
      ext x
      simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
    simp_rw [heq]
    exact hG.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))
  have hderiv := (hasFDerivAt_intervalIntegral_of_continuousOn hU h0 zero_le_one hF hGop
    (fun s hs t ht => (hpartial s hs t ht).hasFDerivAt)).hasDerivAt
  have hGzero := hGop.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun t : ℝ => ((0 : ℝ), t)) J (U ×ˢ J) from fun _ ht => ⟨h0, ht⟩)
  have hGi : IntegrableOn (fun t : ℝ => ContinuousLinearMap.toSpanSingleton ℝ (G (0, t)))
      (Icc 0 1) volume := hGzero.integrableOn_Icc
  have hval : ((∫ t in (0 : ℝ)..1, ContinuousLinearMap.toSpanSingleton ℝ (G (0, t))) 1) =
      ∫ t in (0 : ℝ)..1, G (0, t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ContinuousLinearMap.integral_apply (hGi.mono_set Ioc_subset_Icc_self)]
    simp
  rw [hval] at hderiv
  have henergy : (fun s => energy g (fun t => V (s, t))) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, F s t) := by
    filter_upwards [hU.mem_nhds h0] with s hs
    unfold energy
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hφt : HasDerivWithinAt (fun q => φ (s, q)) (w (s, t)) J t :=
      (hasDerivWithinAt_id t J).add ((hη' t ht).const_mul s)
    exact speedSquared_reparametrization g hγ.1 (hmap s hs) ht hφt
  have hstationary := hγ.2 V hV
  have hstationary' := ((hderiv.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq henergy).deriv
  have hGint : (∫ t in (0 : ℝ)..1, G (0, t)) = 0 := by linarith
  have hprod : (∫ t in (0 : ℝ)..1, dη t * f t + η t * df t) = 0 := by
    have hηu (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivWithinAt η (dη t) (uIcc 0 1) t := by
      rw [uIcc_of_le zero_le_one] at ht ⊢
      exact hη' t ht
    have hfu (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivWithinAt f (df t) (uIcc 0 1) t := by
      rw [uIcc_of_le zero_le_one] at ht ⊢
      exact hf' t ht
    have hi : IntervalIntegrable dη volume 0 1 :=
      hdη.continuousOn.intervalIntegrable_of_Icc zero_le_one
    have hj : IntervalIntegrable df volume 0 1 :=
      hdf.continuousOn.intervalIntegrable_of_Icc zero_le_one
    simpa [ha, hb] using intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt hηu hfu hi hj
  have hsum : (∫ t in (0 : ℝ)..1, G (0, t)) =
      (∫ t in (0 : ℝ)..1, f t * dη t) + (∫ t in (0 : ℝ)..1, dη t * f t + η t * df t) := by
    have hi : IntervalIntegrable (fun t => f t * dη t) volume 0 1 :=
      (hf.continuousOn.mul hdη.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hj : IntervalIntegrable (fun t => dη t * f t + η t * df t) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((hdη.continuousOn.mul hf.continuousOn).add (hη.continuousOn.mul hdf.continuousOn))
    rw [← intervalIntegral.integral_add hi hj]
    apply intervalIntegral.integral_congr
    intro t _
    simp [G, w, φ]
    ring
  rw [hGint, hprod, add_zero] at hsum
  exact hsum.symm

private theorem geodesic_constant_speedSquared
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : Metric E M) {γ : ℝ → M} (hγ : IsGeodesic g γ) :
    EqOn (speedSquared g γ) (fun _ => speedSquared g γ 0) (Icc 0 1) := by
  let V : ℝ × ℝ → M := γ ∘ Prod.snd
  have hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ V (univ ×ˢ Icc 0 1) :=
    hγ.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h => h.2)
  have hF := contDiffOn_speedSquared_family g isOpen_univ hV
  have hf : ContDiffOn ℝ ∞ (speedSquared g γ) (Icc 0 1) :=
    hF.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
      (fun _ h => ⟨mem_univ _, h⟩)
  exact eqOn_constant_of_reparametrization_tests hf fun η hη ha hb =>
    geodesic_reparametrization_test g hγ hf hη ha hb

private theorem geodesic_length_eq_speed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : Metric E M) {γ : ℝ → M} (hγ : IsGeodesic g γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    length g γ = Real.sqrt (speedSquared g γ t) := by
  have hs := geodesic_constant_speedSquared g hγ
  unfold length
  calc
    (∫ u in (0 : ℝ)..1, Real.sqrt (speedSquared g γ u)) =
        ∫ _ in (0 : ℝ)..1, Real.sqrt (speedSquared g γ t) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      exact congrArg Real.sqrt ((hs hu).trans (hs ht).symm)
    _ = _ := by rw [intervalIntegral.integral_const]; simp

end

private theorem second_derivative_of_bilinear_evaluation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {s : ℝ} (hs : s ∈ U)
    {A dA ddA : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {u du ddu : ℝ → E}
    (hA : ∀ x ∈ U, HasDerivAt A (dA x) x)
    (hA' : HasDerivAt dA (ddA s) s) (hu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hu' : HasDerivAt du (ddu s) s) :
    HasDerivAt (deriv (fun x => A x (u x) (u x)))
      (ddA s (u s) (u s) + 2 * dA s (du s) (u s) + 2 * dA s (u s) (du s) +
        2 * A s (du s) (du s) + A s (ddu s) (u s) + A s (u s) (ddu s)) s := by
  have h1 (x : ℝ) (hx : x ∈ U) :
      HasDerivAt (fun y => A y (u y) (u y))
        (dA x (u x) (u x) + A x (du x) (u x) + A x (u x) (du x)) x := by
    apply (((hA x hx).clm_apply (hu x hx)).clm_apply (hu x hx)).congr_deriv
    simp only [ContinuousLinearMap.add_apply]
  have h2 := ((hA'.clm_apply (hu s hs)).clm_apply (hu s hs)).add
    (((hA s hs).clm_apply hu').clm_apply (hu s hs)) |>.add
    (((hA s hs).clm_apply (hu s hs)).clm_apply hu')
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [ContinuousLinearMap.add_apply]
    ring
  · filter_upwards [hU.mem_nhds hs] with x hx
    exact (h1 x hx).deriv



open OMA.S_mo_386409 Set Bundle Filter
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def chartMetric (g : Metric E M) (x : M) (q : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let y := (extChartAt 𝓘(ℝ, E) x).symm q
  ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M => TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x)
      (TotalSpace.mk' _ y (g.inner y))).2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
private theorem contDiffOn_chartMetric (g : Metric E M) (x : M) :
    ContDiffOn ℝ ∞ (chartMetric g x) (extChartAt 𝓘(ℝ, E) x).target := by
  let I := 𝓘(ℝ, E)
  let L := E →L[ℝ] E →L[ℝ] ℝ
  let F := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ
  let e := trivializationAt L F x
  let φ := extChartAt I x
  let f : E → TotalSpace L F := fun q => TotalSpace.mk' L (φ.symm q) (g.inner (φ.symm q))
  have hf : ContMDiffOn I (I.prod 𝓘(ℝ, L)) ∞ f φ.target :=
    g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
  have hs : MapsTo f φ.target e.source := by
    intro q hq
    have h : φ.symm q ∈ (chartAt E x).source := by
      simpa [φ] using φ.map_target hq
    simpa [f, e, L, F, I] using h
  exact ((e.contMDiffOn_iff (IM := I) (IB := I) (n := ∞) hs).mp hf).2.contDiffOn

private theorem chartMetric_apply (g : Metric E M) (x : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source) (u w : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) x
    chartMetric g x (extChartAt 𝓘(ℝ, E) x y) u w =
      g.inner y (e.symmL ℝ y u) (e.symmL ℝ y w) := by
  let I := 𝓘(ℝ, E)
  let B := TangentSpace I (M := M)
  let φ := extChartAt I x
  have hb : y ∈ (trivializationAt E B x).baseSet := by
    simpa [B] using hy
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M => B z →L[ℝ] B z →L[ℝ] ℝ) x
  change (e (TotalSpace.mk' _ (φ.symm (φ y)) (g.inner (φ.symm (φ y))))).2 u w = _
  rw [φ.left_inv hy]
  dsimp only [e]
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem]
  · rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem]
    · rfl
    · simp
  · simpa [B] using hb

private theorem speedSquared_in_chart (g : Metric E M) (x : M) {γ : ℝ → M}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t)
    (hy : γ t ∈ (extChartAt 𝓘(ℝ, E) x).source) :
    let q := extChartAt 𝓘(ℝ, E) x ∘ γ
    let w := derivWithin q (Icc 0 1) t
    speedSquared g γ t = chartMetric g x (q t) w w := by
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let J := Icc (0 : ℝ) 1
  let v : TangentSpace I (γ t) := mfderivWithin 𝓘(ℝ, ℝ) I γ J t 1
  have hy' : γ t ∈ (chartAt E x).source := by simpa using hy
  have hφ := mdifferentiableAt_extChartAt (I := I) (x := x) hy'
  have hd := mfderiv_comp_mfderivWithin t hφ hγ (uniqueDiffOn_Icc_zero_one.uniqueMDiffOn t ht)
  rw [mfderivWithin_eq_fderivWithin] at hd
  have hv : derivWithin (φ ∘ γ) J t = mfderiv I I φ (γ t) v := by
    exact congrArg (fun D : ℝ →L[ℝ] E => D 1) hd
  dsimp only [Function.comp_apply]
  rw [chartMetric_apply g x hy, hv]
  let e := trivializationAt E (TangentSpace I (M := M)) x
  have hb : γ t ∈ e.baseSet := by simpa [e, I] using hy'
  have he := e.symmL_continuousLinearMapAt (R := ℝ) hb v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy'] at he
  exact congrArg (fun w : TangentSpace I (γ t) => g.inner (γ t) w w) he.symm

private theorem speedSquared_in_chart_on_piece (g : Metric E M) (x : M)
    {γ : ℝ → M} {a b t : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (ht : t ∈ Icc a b)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t)
    (hy : γ t ∈ (extChartAt 𝓘(ℝ, E) x).source) :
    let q := extChartAt 𝓘(ℝ, E) x ∘ γ
    let w := derivWithin q (Icc a b) t
    speedSquared g γ t = chartMetric g x (q t) w w := by
  have hy' : γ t ∈ (chartAt E x).source := by simpa using hy
  have hφ := mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := x) hy'
  have hq := (hφ.comp_mdifferentiableWithinAt t hγ).differentiableWithinAt
  simpa only [derivWithin_subset hsub (uniqueDiffOn_Icc hab t ht) hq] using
    (speedSquared_in_chart g x (hsub ht) hγ hy)

end


open OMA.S_mo_386409 Set Bundle MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold Topology

private theorem edist_le_length_mul_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : Metric E M) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, length g γ = Real.sqrt (speedSquared g γ t))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) (M := M)) := ⟨g.toRiemannianMetric⟩
    riemannianEDist 𝓘(ℝ, E) (γ a) (γ b) ≤ ENNReal.ofReal (length g γ * (b - a)) := by
  let I := 𝓘(ℝ, E)
  letI : RiemannianBundle (TangentSpace I (M := M)) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist I (γ a) (γ b) ≤ ENNReal.ofReal (length g γ * (b - a))
  by_cases h : a = b
  · subst b
    simp [riemannianEDist_self]
  have hab' : a < b := lt_of_le_of_ne hab h
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have hdiff : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b) := (hγ.of_le (by simp)).mono hsub
  refine (riemannianEDist_le_pathELength hdiff rfl rfl hab).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hval (t : ℝ) (ht : t ∈ Icc a b) :
      ‖(mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t) 1‖ₑ = ENNReal.ofReal (length g γ) := by
    have hderiv := mfderivWithin_subset hsub
      ((uniqueDiffOn_Icc hab').uniqueMDiffOn t ht)
      ((hγ t (hsub ht)).mdifferentiableWithinAt (by simp))
    rw [hderiv, hspeed t (hsub ht)]
    let v : TangentSpace I (γ t) := mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1
    change ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner (γ t) v v))
    have hn : g.inner (γ t) v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [hn, Real.sqrt_sq (norm_nonneg _), ofReal_norm]
  have hnonneg : 0 ≤ length g γ :=
    (hspeed a (hsub (left_mem_Icc.mpr hab))) ▸ Real.sqrt_nonneg _
  calc
    (∫⁻ t in Icc a b, ‖(mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t) 1‖ₑ) =
        ∫⁻ _ in Icc a b, ENNReal.ofReal (length g γ) :=
      lintegral_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hval))
    _ = ENNReal.ofReal (length g γ * (b - a)) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_Icc, ENNReal.ofReal_mul hnonneg]

private theorem short_pieces_in_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : Metric E M)
    {c : M → Set M} (hc : ∀ x : M, c x ∈ 𝓝 x) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, length g γ = Real.sqrt (speedSquared g γ t)) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → length g γ * (b - a) < δ →
        ∃ x : M, MapsTo γ (Icc a b) (c x) := by
  let I := 𝓘(ℝ, E)
  letI : RiemannianBundle (TangentSpace I (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I (M := M)) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_emetric_nhds (c := c) isCompact_univ
    (fun x _ => hc x)
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  refine ⟨δ, ENNReal.ofReal_pos.mp hδ, fun γ hγ hspeed a b ha hab hb hshort => ?_⟩
  obtain ⟨x, hx⟩ := hball (γ a) (mem_univ _)
  refine ⟨x, fun t ht => hx ?_⟩
  have hlen : 0 ≤ length g γ :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  rw [Metric.mem_eball, edist_comm]
  change riemannianEDist I (γ a) (γ t) < ε
  calc
    _ ≤ ENNReal.ofReal (length g γ * (t - a)) :=
      edist_le_length_mul_time g hγ hspeed ha (ht.2.trans hb) ht.1
    _ ≤ ENNReal.ofReal (length g γ * (b - a)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hlen)
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hshort.le
    _ < ε := hδε


open OMA.S_mo_386409 Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def directional (S : Set (ℝ × ℝ)) (d : ℝ × ℝ)
    (f : ℝ × ℝ → F) (z : ℝ × ℝ) : F := fderivWithin ℝ f S z d

private theorem contDiffOn_partial {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f S) (d : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (directional S d f) S :=
  (hf.fderivWithin hS (by simp)).clm_apply contDiffOn_const

private theorem partial_comm {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hclosure : S ⊆ closure (interior S)) {f : ℝ × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f S) (d e : ℝ × ℝ) :
    EqOn (directional S d (directional S e f)) (directional S e (directional S d f)) S := by
  intro z hz
  have hD := hf.fderivWithin hS (m := ∞) (by simp)
  have hderiv (v : ℝ × ℝ) : HasFDerivWithinAt (directional S v f)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderivWithin ℝ (fderivWithin ℝ f S) S z)) S z :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.hasFDerivWithinAt.comp z
      ((hD z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt (mapsTo_univ _ _)
  have h₁ := (hderiv e).fderivWithin (hS z hz)
  have h₂ := (hderiv d).fderivWithin (hS z hz)
  unfold directional
  rw [show (fun z => fderivWithin ℝ f S z e) = directional S e f from rfl,
    show (fun z => fderivWithin ℝ f S z d) = directional S d f from rfl, h₁, h₂]
  exact (hf z hz).isSymmSndFDerivWithinAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    hS (hclosure hz) hz d e

private theorem partial_congr {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f g : ℝ × ℝ → F} (hfg : EqOn f g S) (d : ℝ × ℝ) :
    EqOn (directional S d f) (directional S d g) S := by
  intro z hz
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] F => L d)
    (fderivWithin_congr hfg (hfg hz))

private theorem hasDerivAt_left_partial {U J : Set ℝ} (hU : IsOpen U)
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ J))
    {s t : ℝ} (hs : s ∈ U) (ht : t ∈ J) :
    HasDerivAt (fun r => f (r, t)) (directional (U ×ˢ J) (1, 0) f (s, t)) s := by
  have hline : HasDerivAt (fun r : ℝ => (r, t)) ((1, 0) : ℝ × ℝ) s := by
    exact (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hmap : MapsTo (fun r : ℝ => (r, t)) U (U ×ˢ J) := fun _ hr => ⟨hr, ht⟩
  exact (((hf (s, t) ⟨hs, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt s hline.hasDerivWithinAt hmap
    ).hasDerivAt (hU.mem_nhds hs)

private theorem hasDerivWithinAt_right_partial {U J : Set ℝ}
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ J))
    {s t : ℝ} (hs : s ∈ U) (ht : t ∈ J) :
    HasDerivWithinAt (fun r => f (s, r)) (directional (U ×ˢ J) (0, 1) f (s, t)) J t := by
  have hline : HasDerivAt (fun r : ℝ => (s, r)) ((0, 1) : ℝ × ℝ) t := by
    exact (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact ((hf (s, t) ⟨hs, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt t hline.hasDerivWithinAt (fun _ hr => ⟨hs, hr⟩)

private theorem rectangle_subset_closure_interior {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hab : a < b) : U ×ˢ Icc a b ⊆ closure (interior (U ×ˢ Icc a b)) := by
  rw [interior_prod_eq, hU.interior_eq, interior_Icc, closure_prod_eq, closure_Ioo hab.ne]
  exact prod_mono subset_closure Subset.rfl

end


open Set MeasureTheory Filter intervalIntegral
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem derive_euler_lagrange {a b : ℝ} (hab : a < b)
    {P G : ℝ → E →L[ℝ] ℝ}
    (hP : ContDiffOn ℝ ∞ P (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (htest : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → tsupport η ⊆ Ioo a b → ∀ v : E,
      (∫ t in a..b, G t v * η t + P t v * deriv η t) = 0) :
    EqOn (derivWithin P (Icc a b)) G (Ioo a b) := by
  let J := Icc a b
  let P' := derivWithin P J
  have huniq := uniqueDiffOn_Icc hab
  have hP' : ContDiffOn ℝ ∞ P' J := hP.derivWithin huniq (by simp)
  have hD (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt P (P' t) J t :=
    ((hP t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  intro t ht
  ext v
  let f : ℝ → ℝ := fun r => G r v - P' r v
  have hfc : ContinuousOn f J :=
    (hG.clm_apply continuousOn_const).sub (hP'.continuousOn.clm_apply continuousOn_const)
  have hz := eqOn_zero_of_smooth_tests hfc (fun η hη hsupp => ?_) ht
  · exact (sub_eq_zero.mp hz).symm
  have ha : η a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hsupp h).1.false)
  have hb : η b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hsupp h).2.false)
  have PInt : IntervalIntegrable (fun r => P' r v) volume a b :=
    (hP'.continuousOn.clm_apply continuousOn_const).intervalIntegrable_of_Icc hab.le
  have ηCont : Continuous (deriv η) :=
    hη.continuous_deriv (by simp)
  have ηInt : IntervalIntegrable (deriv η) volume a b := ηCont.intervalIntegrable _ _
  have hprod : (∫ r in a..b, P' r v * η r + P r v * deriv η r) = 0 := by
    refine (integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (u := fun r => P r v) (v := η) (u' := fun r => P' r v) (v' := deriv η) ?_ ?_ PInt ηInt
      ).trans ?_
    · intro r hr
      rw [uIcc_of_le hab.le] at hr ⊢
      simpa only [map_zero, add_zero] using (hD r hr).clm_apply (hasDerivWithinAt_const r J v)
    · intro r _
      exact ((hη.differentiable (by simp) r).hasDerivAt).hasDerivWithinAt
    · rw [ha, hb, mul_zero, mul_zero, sub_self]
  have hfi : IntervalIntegrable (fun r => f r * η r) volume a b :=
    (hfc.mul hη.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
  have hpc : ContinuousOn (fun r => P' r v * η r + P r v * deriv η r) J :=
    ((hP'.continuousOn.clm_apply continuousOn_const).mul hη.continuous.continuousOn).add
      ((hP.continuousOn.clm_apply continuousOn_const).mul ηCont.continuousOn)
  have hpi := hpc.intervalIntegrable_of_Icc (μ := volume) hab.le
  have h := calc
    (∫ r in a..b, f r * η r) + (∫ r in a..b, P' r v * η r + P r v * deriv η r) =
        ∫ r in a..b, G r v * η r + P r v * deriv η r := by
      rw [← integral_add hfi hpi]
      apply integral_congr
      intro r _
      dsimp [f]
      ring
    _ = 0 := htest η hη hsupp v
  rwa [hprod, add_zero] at h

private theorem integral_euler_lagrange_boundary {a b : ℝ} (hab : a < b)
    {P G : ℝ → E →L[ℝ] ℝ} {w w' : ℝ → E}
    (hP : ContDiffOn ℝ ∞ P (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hEL : EqOn (derivWithin P (Icc a b)) G (Ioo a b))
    (hw : ContinuousOn w (Icc a b)) (hw' : ContinuousOn w' (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t) :
    (∫ t in a..b, G t (w t) + P t (w' t)) = P b (w b) - P a (w a) := by
  have hc := hP.continuousOn.clm_apply hw
  have hgc := (hG.clm_apply hw).add (hP.continuousOn.clm_apply hw')
  refine integral_eq_sub_of_hasDerivAt_of_le hab.le hc (fun t ht => ?_)
    (hgc.intervalIntegrable_of_Icc hab.le)
  have ht' := Ioo_subset_Icc_self ht
  have hp : HasDerivAt P (G t) t := by
    rw [← hEL ht]
    exact (((hP t ht').differentiableWithinAt (by simp)).hasDerivWithinAt
      ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact hp.clm_apply (hD t ht)

end


open Set Filter MeasureTheory intervalIntegral
open scoped ContDiff Topology

section

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def leftFDeriv (S : Set (P × ℝ)) (f : P × ℝ → F)
    (z : P × ℝ) : P →L[ℝ] F :=
  (fderivWithin ℝ f S z).comp (ContinuousLinearMap.inl ℝ P ℝ)

private theorem contDiffOn_leftFDeriv {S : Set (P × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f : P × ℝ → F} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (leftFDeriv S f) S :=
  ((ContinuousLinearMap.compL ℝ P (P × ℝ) F).flip
    (ContinuousLinearMap.inl ℝ P ℝ)).contDiff.comp_contDiffOn
      (hf.fderivWithin hS (by simp))

private theorem hasFDerivAt_leftFDeriv {U J : Set _} (hU : IsOpen U)
    {f : P × ℝ → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ J))
    {p : P} {t : ℝ} (hp : p ∈ U) (ht : t ∈ J) :
    HasFDerivAt (fun q => f (q, t)) (leftFDeriv (U ×ˢ J) f (p, t)) p := by
  have hline : HasFDerivAt (fun q : P => (q, t)) (ContinuousLinearMap.inl ℝ P ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  have hmap : MapsTo (fun q : P => (q, t)) U (U ×ˢ J) := fun _ hq => ⟨hq, ht⟩
  exact (((hf (p, t) ⟨hp, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    |>.comp p hline.hasFDerivWithinAt hmap).hasFDerivAt (hU.mem_nhds hp)

private theorem hasDerivAt_leftLine {U J : Set _} (hU : IsOpen U)
    {f : P × ℝ → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ J))
    {v : P} {s t : ℝ} (hs : s • v ∈ U) (ht : t ∈ J) :
    HasDerivAt (fun r : ℝ => f (r • v, t)) (leftFDeriv (U ×ˢ J) f (s • v, t) v) s := by
  have hline : HasDerivAt (fun r : ℝ => r • v) v s := by
    simpa using (hasDerivAt_id s).smul_const v
  have hd : HasFDerivAt (fun q : P => f (q, t)) (leftFDeriv (U ×ˢ J) f (s • v, t)) (s • v) :=
    hasFDerivAt_leftFDeriv hU hf hs ht
  change HasDerivAt ((fun q : P => f (q, t)) ∘ (fun r : ℝ => r • v)) _ s
  exact hd.comp_hasDerivAt s hline

private theorem hessian_intervalIntegral [ProperSpace P]
    {U : Set P} (hU : IsOpen U) (h0 : (0 : P) ∈ U)
    {a b : ℝ} (hab : a < b) {f : P × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ Icc a b)) (v : P) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasDerivAt (deriv (fun s : ℝ => f (s • v, t))) (H t) 0) ∧
      iteratedFDeriv ℝ 2 (fun p => ∫ t in a..b, f (p, t)) 0 (fun _ => v) =
        ∫ t in a..b, H t := by
  let S := U ×ˢ Icc a b
  let L := leftFDeriv S f
  let K := leftFDeriv S L
  let H : ℝ → ℝ := fun t => K (0, t) v v
  have hs : UniqueDiffOn ℝ S := hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have hL : ContDiffOn ℝ ∞ L S := contDiffOn_leftFDeriv hs hf
  have hK : ContDiffOn ℝ ∞ K S := contDiffOn_leftFDeriv hs hL
  have hslice : MapsTo (fun t : ℝ => ((0 : P), t)) (Icc a b) S := fun _ ht => ⟨h0, ht⟩
  have hKc : ContinuousOn (fun t => K (0, t)) (Icc a b) :=
    hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hslice
  have hKvc : ContinuousOn (fun t => K (0, t) v) (Icc a b) :=
    hKc.clm_apply continuousOn_const
  refine ⟨H, hKvc.clm_apply continuousOn_const, fun t ht => ?_, ?_⟩
  · have hKv := (hasDerivAt_leftLine hU hL (v := v) (s := 0) (by simpa using h0) ht)
    have hd := hKv.clm_apply (hasDerivAt_const 0 v)
    refine (show HasDerivAt (fun s : ℝ => L (s • v, t) v) (H t) 0 by
      simpa [H] using hd).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, s • v ∈ U := by
      have hc : Continuous (fun s : ℝ => s • v) := continuous_id.smul continuous_const
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds h0)
    filter_upwards [hnear] with s hs
    exact (hasDerivAt_leftLine hU hf hs ht).deriv
  · have hD := hasFDerivAt_fderiv_intervalIntegral hU h0 hab.le hf.continuousOn
      hL.continuousOn hK.continuousOn
      (fun _ hp _ ht => hasFDerivAt_leftFDeriv hU hf hp ht)
      (fun _ hp _ ht => hasFDerivAt_leftFDeriv hU hL hp ht)
    rw [iteratedFDeriv_two_apply, hD.fderiv]
    change ((∫ t in a..b, K (0, t)) v) v = _
    rw [ContinuousLinearMap.intervalIntegral_apply (hKc.intervalIntegrable_of_Icc hab.le),
      ContinuousLinearMap.intervalIntegral_apply (hKvc.intervalIntegrable_of_Icc hab.le)]

end


open Set Filter MeasureTheory intervalIntegral
open scoped ContDiff Topology


set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private abbrev MetricForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (MetricForm E) :=
  ContinuousLinearMap.toNormedAddCommGroup

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (MetricForm E) :=
  ContinuousLinearMap.toNormedSpace

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private abbrev MetricFormDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] MetricForm E

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (MetricFormDeriv E) :=
  ContinuousLinearMap.toNormedAddCommGroup

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (MetricFormDeriv E) :=
  ContinuousLinearMap.toNormedSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem hasDerivAt_metric_evaluation
    {A : E → MetricForm E} {x u : ℝ → E} {s : ℝ} {z w : E}
    (hA : DifferentiableAt ℝ A (x s)) (hx : HasDerivAt x z s) (hu : HasDerivAt u w s)
    (hsym : ∀ a b, A (x s) a b = A (x s) b a) :
    HasDerivAt (fun r => A (x r) (u r) (u r) / 2)
      (fderiv ℝ A (x s) z (u s) (u s) / 2 + A (x s) (u s) w) s := by
  have hA' : HasDerivAt (A ∘ x) (fderiv ℝ A (x s) z) s :=
    hA.hasFDerivAt.comp_hasDerivAt s hx
  have h := (hA'.clm_apply hu).clm_apply hu
  apply (h.div_const 2).congr_deriv
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply, hsym w (u s)]
  ring

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem second_derivative_metric_evaluation
    {A : E → MetricForm E} {U : Set ℝ} (hU : IsOpen U) {s : ℝ} (hs : s ∈ U)
    {x u dx du : ℝ → E} {ddx ddu : E}
    (hdA : ∀ r ∈ U, DifferentiableAt ℝ A (x r))
    (hddA : DifferentiableAt ℝ (fderiv ℝ A) (x s))
    (hx : ∀ r ∈ U, HasDerivAt x (dx r) r) (hdx : HasDerivAt dx ddx s)
    (hu : ∀ r ∈ U, HasDerivAt u (du r) r) (hdu : HasDerivAt du ddu s)
    (hsym : ∀ a b, A (x s) a b = A (x s) b a) :
    HasDerivAt (deriv (fun r => A (x r) (u r) (u r) / 2))
      (A (x s) (du s) (du s) +
        fderiv ℝ A (x s) (dx s) (du s) (u s) +
        fderiv ℝ A (x s) (dx s) (u s) (du s) +
        fderiv ℝ (fderiv ℝ A) (x s) (dx s) (dx s) (u s) (u s) / 2 +
        (fderiv ℝ A (x s) ddx (u s) (u s) / 2 + A (x s) (u s) ddu)) s := by
  have h₁ := second_derivative_of_bilinear_evaluation hU hs
    (A := A ∘ x) (dA := fun r => fderiv ℝ A (x r) (dx r))
    (ddA := fun _ => fderiv ℝ (fderiv ℝ A) (x s) (dx s) (dx s) + fderiv ℝ A (x s) ddx)
    (ddu := fun _ => ddu)
    (fun r hr => (hdA r hr).hasFDerivAt.comp_hasDerivAt r (hx r hr))
    ((hddA.hasFDerivAt.comp_hasDerivAt s (hx s hs)).clm_apply hdx) hu hdu
  refine ((h₁.div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, ContinuousLinearMap.add_apply, hsym ddu (u s)]
    ring
  · filter_upwards [] with r
    change deriv (fun z => A (x z) (u z) (u z) / 2) r =
      deriv (fun z => A (x z) (u z) (u z)) r / 2
    rw [deriv_div_const]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem coordinate_hessian_lower_bound
    {A : MetricForm E} {dA : MetricFormDeriv E} {ddA : E →L[ℝ] MetricFormDeriv E}
    {u v w : E} {a b c speed : ℝ}
    (hA : a * ‖w‖ ^ 2 ≤ A w w) (hdA : ‖dA‖ ≤ b) (hddA : ‖ddA‖ ≤ c)
    (hu : ‖u‖ ≤ speed) :
    a * ‖w‖ ^ 2 - (2 * b) * speed * ‖v‖ * ‖w‖ - (c / 2) * speed ^ 2 * ‖v‖ ^ 2 ≤
      A w w + dA v w u + dA v u w + ddA v v u u / 2 := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hdA
  have hc : 0 ≤ c := (norm_nonneg _).trans hddA
  have hs : 0 ≤ speed := (norm_nonneg _).trans hu
  have hm (x y : E) : ‖dA v x y‖ ≤ b * ‖v‖ * ‖x‖ * ‖y‖ := calc
    ‖dA v x y‖ ≤ ‖dA v x‖ * ‖y‖ := (dA v x).le_opNorm y
    _ ≤ (‖dA v‖ * ‖x‖) * ‖y‖ :=
      mul_le_mul_of_nonneg_right ((dA v).le_opNorm x) (norm_nonneg _)
    _ ≤ ((‖dA‖ * ‖v‖) * ‖x‖) * ‖y‖ := by
      gcongr
      exact dA.le_opNorm v
    _ ≤ _ := by gcongr
  have hm₁ : ‖dA v w u‖ ≤ b * ‖v‖ * ‖w‖ * speed := (hm w u).trans (by gcongr)
  have hm₂ : ‖dA v u w‖ ≤ b * ‖v‖ * speed * ‖w‖ := (hm u w).trans (by gcongr)
  have hn : ‖ddA v v u u‖ ≤ c * ‖v‖ ^ 2 * speed ^ 2 := calc
    ‖ddA v v u u‖ ≤ ‖ddA v v u‖ * ‖u‖ := (ddA v v u).le_opNorm u
    _ ≤ (‖ddA v v‖ * ‖u‖) * ‖u‖ := by
      gcongr
      exact (ddA v v).le_opNorm u
    _ ≤ ((‖ddA v‖ * ‖v‖) * ‖u‖) * ‖u‖ := by
      gcongr
      exact (ddA v).le_opNorm v
    _ ≤ (((‖ddA‖ * ‖v‖) * ‖v‖) * ‖u‖) * ‖u‖ := by
      gcongr
      exact ddA.le_opNorm v
    _ ≤ ((c * ‖v‖) * ‖v‖) * speed * speed := by gcongr
    _ = _ := by ring
  rw [Real.norm_eq_abs, abs_le] at hm₁ hm₂ hn
  nlinarith only [hA, hm₁.1, hm₂.1, hn.1]

end


open OMA.S_mo_386409 Set Bundle Filter
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]


set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem chart_bounds_near (g : Metric E M) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ A B D : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ y ∈ U, y ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
        let q := extChartAt 𝓘(ℝ, E) x y
        (∀ w : E, A * ‖w‖ ^ 2 ≤ chartMetric g x q w w) ∧
          ‖fderiv ℝ (chartMetric g x) q‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (chartMetric g x)) q‖ ≤ D := by
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let Bx := chartMetric g x
  have hBx : ContDiffOn ℝ ∞ Bx φ.target := contDiffOn_chartMetric g x
  have ho : IsOpen φ.target := isOpen_extChartAt_target x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) x)
  let K := Metric.closedBall (φ x) (r / 2)
  have hK : K ⊆ φ.target := (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hcm : IsCompact K := isCompact_closedBall _ _
  have hpos (q : E) (hq : q ∈ K) (w : E) (hw : w ≠ 0) : 0 < Bx q w w := by
    have hqt := hK hq
    let y := φ.symm q
    have hy : y ∈ φ.source := φ.map_target hqt
    have hqy : φ y = q := φ.right_inv hqt
    let e := trivializationAt E (TangentSpace I (M := M)) x
    have hb : y ∈ e.baseSet := by simpa [e, I, φ] using hy
    have hn : e.symmL ℝ y w ≠ 0 := by
      intro hz
      have hi := e.continuousLinearMapAt_symmL (R := ℝ) hb w
      rw [hz, map_zero] at hi
      exact hw hi.symm
    change 0 < chartMetric g x q w w
    rw [← hqy, chartMetric_apply g x hy]
    exact g.pos y _ hn
  obtain ⟨A, hA, hAb⟩ := uniform_coercivity_on_compact hcm (hBx.continuousOn.mono hK) hpos
  have hD₁ : ContDiffOn ℝ ∞ (fderiv ℝ Bx) φ.target := hBx.fderiv_of_isOpen ho (by simp)
  have hD₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ Bx)) φ.target :=
    hD₁.fderiv_of_isOpen ho (by simp)
  obtain ⟨B, hBb⟩ := hcm.exists_bound_of_continuousOn (hD₁.continuousOn.mono hK)
  obtain ⟨D, hDb⟩ := hcm.exists_bound_of_continuousOn (hD₂.continuousOn.mono hK)
  let U := φ.source ∩ φ ⁻¹' Metric.ball (φ x) (r / 2)
  have hU : IsOpen U := (continuousOn_extChartAt (I := I) x)
    |>.isOpen_inter_preimage (isOpen_extChartAt_source x) Metric.isOpen_ball
  refine ⟨U, hU, ⟨mem_extChartAt_source x, Metric.mem_ball_self (by positivity)⟩,
    A, max 0 B, max 0 D, hA, le_max_left .., le_max_left .., fun y hy => ?_⟩
  have hq : φ y ∈ K := Metric.ball_subset_closedBall hy.2
  exact ⟨hy.1, hAb _ hq, (hBb _ hq).trans (le_max_right ..), (hDb _ hq).trans (le_max_right ..)⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem positive_short_coefficient {A B D : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 0 ≤ L → L < δ →
      0 ≤ A - 2 * B * (L / Real.sqrt A) - (D / 2) * (L / Real.sqrt A) ^ 2 := by
  let R := 2 * B + D / 2 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  refine ⟨min 1 (A / R) * Real.sqrt A, by positivity, fun L hL hshort => ?_⟩
  let x := L / Real.sqrt A
  have hx : 0 ≤ x := div_nonneg hL hs.le
  have hl : x < min 1 (A / R) := (div_lt_iff₀ hs).2 hshort
  have h₁ : x ≤ 1 := hl.le.trans (min_le_left ..)
  have h₂ : R * x ≤ A := by
    rw [mul_comm, ← le_div_iff₀ hR]
    exact hl.le.trans (min_le_right ..)
  have h₃ : x ^ 2 ≤ x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h₁)]
  dsimp [R] at h₂
  change 0 ≤ A - 2 * B * x - D / 2 * x ^ 2
  nlinarith only [h₂, hx, mul_le_mul_of_nonneg_left h₃ (show 0 ≤ D / 2 by positivity)]

end


open OMA.S_mo_386409 Set Filter
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem contMDiffOn_time_slice {U : Set P} {J : Set ℝ} {V : P × ℝ → M}
    (hV : ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ J)) {p : P} (hp : p ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => V (p, t)) J :=
  hV.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun _ ht => ⟨hp, ht⟩)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem family_in_chart_near_zero {U : Set P} (hU : IsOpen U) (h0 : 0 ∈ U)
    {a b : ℝ} (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) (x : M)
    {V : P × ℝ → M}
    (hV : ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ Icc 0 1))
    (hx : ∀ t ∈ Icc a b, V (0, t) ∈ (extChartAt 𝓘(ℝ, E) x).source) :
    ∃ W : Set P, IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
      MapsTo V (W ×ˢ Icc a b) (extChartAt 𝓘(ℝ, E) x).source := by
  let S := U ×ˢ Icc (0 : ℝ) 1
  let T := (extChartAt 𝓘(ℝ, E) x).source
  have hnear : ∀ᶠ p : P in 𝓝 0, ∀ t ∈ Icc a b, (p, t) ∈ S → V (p, t) ∈ T := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact eventually_nhdsWithin_iff.mp ((hV.continuousOn (0, t) ⟨h0, hsub ht⟩)
      (isOpen_extChartAt_source x |>.mem_nhds (hx t ht)))
  obtain ⟨W, hW, hWo, hW0⟩ := mem_nhds_iff.mp (inter_mem hnear (hU.mem_nhds h0))
  exact ⟨W, hWo, hW0, fun p hp => (hW hp).2,
    fun z hz => (hW hz.1).1 z.2 hz.2 ⟨(hW hz.1).2, hsub hz.2⟩⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem speedSquared_congr_near {g : Metric E M} {γ γ' : ℝ → M}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t] γ') :
    speedSquared g γ t = speedSquared g γ' t := by
  have he := h.eq_of_nhdsWithin ht
  have hD := h.mfderivWithin_eq_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) ht
  exact congrArg₂ (fun (y : M) (w : E) => g.inner y w w) he
    (congrArg (fun L : ℝ →L[ℝ] E => L 1) hD)

end


open OMA.S_mo_386409 Set Filter MeasureTheory intervalIntegral
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem chart_test_variation {γ : ℝ → M} (x : M) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1))
    (hx : MapsTo γ (Icc a b) (extChartAt 𝓘(ℝ, E) x).source)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hsupp : tsupport η ⊆ Ioo a b) (v : E)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∃ V : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, V (0, t) = γ t) ∧
      (∀ s ∈ U, V (s, 0) = γ 0 ∧ V (s, 1) = γ 1) ∧
      (∀ s ∈ U, ∀ t ∈ Icc a b, V (s, t) ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
        extChartAt 𝓘(ℝ, E) x (V (s, t)) = extChartAt 𝓘(ℝ, E) x (γ t) + s • (η t • v)) ∧
      (∀ s t : ℝ, t ∉ tsupport η → V (s, t) = γ t) := by
  classical
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let J := Icc a b
  let q := φ ∘ γ
  let X : ℝ × ℝ → E := fun z => q z.2 + z.1 • (η z.2 • v)
  have hq : ContDiffOn ℝ ∞ q J :=
    ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := x)).comp (hγ.mono hsub)
      (show MapsTo γ (Icc a b) (chartAt E x).source by simpa using hx)).contDiffOn
  have hX : ContDiffOn ℝ ∞ X (univ ×ˢ J) :=
    (hq.comp contDiffOn_snd (fun _ hz => hz.2)).add
      (contDiffOn_fst.smul ((hη.comp contDiff_snd).contDiffOn.smul contDiffOn_const))
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ J, t ∈ J → X (s, t) ∈ φ.target := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h0 : X (0, t) ∈ φ.target := by simpa [X, q] using φ.map_source (hx ht)
    have hW := (hX.continuousOn (0, t) ⟨mem_univ _, ht⟩)
      ((isOpen_extChartAt_target x).mem_nhds h0)
    exact (eventually_nhdsWithin_iff.mp hW).mono (fun z hz hj => hz ⟨mem_univ _, hj⟩)
  obtain ⟨U, hU, hUo, hU0⟩ := mem_nhds_iff.mp hnear
  let V : ℝ × ℝ → M := fun z => if z.2 ∈ J then φ.symm (X z) else γ z.2
  have hout (s t : ℝ) (ht : t ∉ tsupport η) : V (s, t) = γ t := by
    by_cases hj : t ∈ J
    · have hz : η t = 0 := image_eq_zero_of_notMem_tsupport ht
      simp only [V, if_pos hj, X, hz, zero_smul, smul_zero, add_zero, q, Function.comp_apply]
      exact φ.left_inv (hx hj)
    · exact if_neg hj
  have hmaps : MapsTo X (U ×ˢ J) φ.target := fun _ hz => hU hz.1 _ hz.2 hz.2
  have hloc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ V (U ×ˢ J) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).comp
      (hX.mono (prod_mono (subset_univ _) Subset.rfl)).contMDiffOn hmaps).congr
        (fun z hz => if_pos hz.2)
  refine ⟨U, hUo, hU0, V, ?_, ?_, ?_, ?_, hout⟩
  · intro z hz
    by_cases hs : z.2 ∈ tsupport η
    · have ht := hsupp hs
      apply (hloc z ⟨hz.1, Ioo_subset_Icc_self ht⟩).mono_of_mem_nhdsWithin
      have ht' : Icc a b ∈ 𝓝 z.2 := Icc_mem_nhds ht.1 ht.2
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds ht')]
        with w hw hw'
      exact ⟨hw.1, hw'⟩
    · apply ((hγ.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hw => hw.2)) z hz
        ).congr_of_eventuallyEq_of_mem _ hz
      have hne : (tsupport η)ᶜ ∈ 𝓝 z.2 := (isClosed_tsupport η).isOpen_compl.mem_nhds hs
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds hne)] with w hw
      exact hout w.1 w.2 hw
  · intro t _
    by_cases hj : t ∈ J
    · simp only [V, if_pos hj, X, zero_smul, add_zero, q, Function.comp_apply]
      exact φ.left_inv (hx hj)
    · exact if_neg hj
  · exact fun s _ => ⟨hout s 0 (fun hs => (not_lt_of_ge ha) (hsupp hs).1),
      hout s 1 (fun hs => (not_lt_of_ge hb) (hsupp hs).2)⟩
  · intro s hs t ht
    have hv := hU hs t ht ht
    change (if t ∈ J then φ.symm (X (s, t)) else γ t) ∈ φ.source ∧
      φ (if t ∈ J then φ.symm (X (s, t)) else γ t) = X (s, t)
    rw [if_pos (show t ∈ J from ht)]
    exact ⟨φ.map_target hv, φ.right_inv hv⟩

end


open OMA.S_mo_386409 Set Filter MeasureTheory intervalIntegral
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private noncomputable def chartForce (A : E → MetricForm E) (q u : E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (((ContinuousLinearMap.apply ℝ ℝ u).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).comp (fderiv ℝ A q))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem chartForce_apply (A : E → MetricForm E) (q u v : E) :
    chartForce A q u v = fderiv ℝ A q v u u / 2 := by
  simp only [chartForce, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring



set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem chart_euler_lagrange (g : Metric E M) {γ : ℝ → M} (hγ : IsGeodesic g γ)
    (x : M) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : MapsTo γ (Icc a b) (extChartAt 𝓘(ℝ, E) x).source) :
    let q := extChartAt 𝓘(ℝ, E) x ∘ γ
    let u := derivWithin q (Icc a b)
    let A := chartMetric g x
    let P := fun t => A (q t) (u t)
    let G := fun t => chartForce A (q t) (u t)
    ContDiffOn ℝ ∞ P (Icc a b) ∧ ContinuousOn G (Icc a b) ∧
      EqOn (derivWithin P (Icc a b)) G (Ioo a b) := by
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let J := Icc a b
  let q := φ ∘ γ
  let u := derivWithin q J
  let A : E → MetricForm E := chartMetric g x
  let P : ℝ → E →L[ℝ] ℝ := fun t => A (q t) (u t)
  let G : ℝ → E →L[ℝ] ℝ := fun t => chartForce A (q t) (u t)
  have hsub := Icc_subset_Icc ha hb
  have hq : ContDiffOn ℝ ∞ q J :=
    ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := x)).comp (hγ.1.mono hsub)
      (show MapsTo γ (Icc a b) (chartAt E x).source by simpa using hx)).contDiffOn
  have hqt : MapsTo q J φ.target := fun _ ht => φ.map_source (hx ht)
  have hu := hq.derivWithin (m := ∞) (uniqueDiffOn_Icc hab) (by simp)
  have hA : ContDiffOn ℝ ∞ A φ.target := contDiffOn_chartMetric g x
  have hP : ContDiffOn ℝ ∞ P J := (hA.comp hq hqt).clm_apply hu
  have hA' := hA.fderiv_of_isOpen (m := ∞) (isOpen_extChartAt_target x) (by simp)
  have hG : ContinuousOn G J := by
    let ev₁ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
    let ev₂ : E →L[ℝ] MetricForm E →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _
    have hE₁ : ContinuousOn (fun t => ev₁ (u t)) J :=
      ev₁.continuous.comp_continuousOn hu.continuousOn
    have hE₂ : ContinuousOn (fun t => ev₂ (u t)) J :=
      ev₂.continuous.comp_continuousOn hu.continuousOn
    have hc : ContinuousOn (fun _ : ℝ => (1 / 2 : ℝ)) J := continuousOn_const
    exact hc.smul ((hE₁.clm_comp hE₂).clm_comp (hA'.comp hq hqt).continuousOn)
  change ContDiffOn ℝ ∞ P J ∧ ContinuousOn G J ∧ EqOn (derivWithin P J) G (Ioo a b)
  refine ⟨hP, hG, ?_⟩
  -- Test stationarity with variations supported inside the coordinate interval.
  apply derive_euler_lagrange hab hP hG
  intro η hη hηsupp v
  obtain ⟨U, hU, h0, V, hV, hbase, hend, hcoords, hout⟩ :=
    chart_test_variation x hsub hγ.1 hx hη hηsupp v ha hb
  let f : ℝ × ℝ → ℝ := fun z => speedSquared g (fun t => V (z.1, t)) z.2 / 2
  let S := U ×ˢ Icc (0 : ℝ) 1
  let F := leftFDeriv S f
  let L : ℝ → ℝ := fun t => F (0, t) 1
  have hf : ContDiffOn ℝ ∞ f S := (contDiffOn_speedSquared_family g hU hV).div_const 2
  have hF := contDiffOn_leftFDeriv (hU.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one) hf
  have hFc : ContinuousOn (fun t => F (0, t)) (Icc 0 1) :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨h0, ht⟩)
  have hLc : ContinuousOn L (Icc 0 1) := hFc.clm_apply continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (s, t)) (L t) 0 := (hasFDerivAt_leftFDeriv hU hf h0 ht).hasDerivAt
  have hD := hasFDerivAt_intervalIntegral_of_continuousOn hU h0 zero_le_one
    hf.continuousOn hF.continuousOn (fun _ hs _ ht => hasFDerivAt_leftFDeriv hU hf hs ht)
  have htotal : (∫ t in (0 : ℝ)..1, L t) = 0 := by
    have hstation := hγ.2 V ⟨U, hU, h0, hV, hbase, hend⟩
    have henergy : (fun s => ∫ t in (0 : ℝ)..1, f (s, t)) =
        (fun s => energy g (fun t => V (s, t))) := by
      funext s
      unfold energy
      change (∫ t in (0 : ℝ)..1, speedSquared g (fun t => V (s, t)) t / 2) = _
      rw [intervalIntegral.integral_div]
      ring
    rw [← henergy, hD.hasDerivAt.deriv,
      ContinuousLinearMap.intervalIntegral_apply (hFc.intervalIntegrable_of_Icc zero_le_one)] at hstation
    exact hstation
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hn : t ∉ Ioo a b) : L t = 0 := by
    have hnot : t ∉ tsupport η := fun hh => hn (hηsupp hh)
    have hnear : (tsupport η)ᶜ ∈ 𝓝[Icc (0 : ℝ) 1] t :=
      mem_nhdsWithin_of_mem_nhds ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot)
    have he (s : ℝ) : f (s, t) = speedSquared g γ t / 2 := by
      exact congrArg (fun r : ℝ => r / 2) (speedSquared_congr_near ht (by
        filter_upwards [hnear] with r hr
        exact hout s r hr))
    exact (hd t ht).unique ((hasDerivAt_const 0 (speedSquared g γ t / 2)).congr_of_eventuallyEq
      (Eventually.of_forall he))
  have hrestrict : (∫ t in a..b, L t) = 0 := by
    have h0a := hLc.mono (Icc_subset_Icc le_rfl (hab.le.trans hb))
    have habc := hLc.mono hsub
    have hb1 := hLc.mono (Icc_subset_Icc (ha.trans hab.le) le_rfl)
    have h0b := hLc.mono (Icc_subset_Icc le_rfl hb)
    have h₁ := integral_add_adjacent_intervals (h0a.intervalIntegrable_of_Icc ha)
      (habc.intervalIntegrable_of_Icc hab.le) (μ := volume)
    have h₂ := integral_add_adjacent_intervals (h0b.intervalIntegrable_of_Icc (ha.trans hab.le))
      (hb1.intervalIntegrable_of_Icc hb) (μ := volume)
    have hz₁ : (∫ t in (0 : ℝ)..a, L t) = 0 := by
      calc
        _ = ∫ t in (0 : ℝ)..a, (0 : ℝ) := by
          apply integral_congr
          intro t ht
          rw [uIcc_of_le ha] at ht
          exact hzero t ⟨ht.1, ht.2.trans (hab.le.trans hb)⟩ (fun hh => (not_lt_of_ge ht.2) hh.1)
        _ = 0 := by simp
    have hz₂ : (∫ t in b..(1 : ℝ), L t) = 0 := by
      calc
        _ = ∫ t in b..(1 : ℝ), (0 : ℝ) := by
          apply integral_congr
          intro t ht
          rw [uIcc_of_le hb] at ht
          exact hzero t ⟨ha.trans (hab.le.trans ht.1), ht.2⟩ (fun hh => (not_lt_of_ge ht.1) hh.2)
        _ = 0 := by simp
    linarith only [h₁, h₂, hz₁, hz₂, htotal]
  rw [← hrestrict]
  apply integral_congr
  intro t ht
  rw [uIcc_of_le hab.le] at ht
  let xt : ℝ → E := fun s => q t + s • (η t • v)
  let ut : ℝ → E := fun s => u t + s • (deriv η t • v)
  have hxt : HasDerivAt xt (η t • v) 0 := by
    simpa [xt] using ((hasDerivAt_id (0 : ℝ)).smul_const (η t • v)).const_add (q t)
  have hut : HasDerivAt ut (deriv η t • v) 0 := by
    simpa [ut] using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv η t • v)).const_add (u t)
  have hq₀ : xt 0 = q t := by simp [xt]
  have hA₀ : DifferentiableAt ℝ A (xt 0) := by
    rw [hq₀]
    exact ((hA (q t) (hqt ht)).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hqt ht))).differentiableAt (by simp)
  have hsym : ∀ v w : E, A (xt 0) v w = A (xt 0) w v := by
    intro v w
    rw [hq₀]
    change chartMetric g x (φ (γ t)) v w = chartMetric g x (φ (γ t)) w v
    rw [chartMetric_apply g x (hx ht), chartMetric_apply g x (hx ht)]
    exact g.symm _ _ _
  have hformula := hasDerivAt_metric_evaluation hA₀ hxt hut hsym
  have hevent : (fun s => f (s, t)) =ᶠ[𝓝 0] (fun s => A (xt s) (ut s) (ut s) / 2) := by
    filter_upwards [hU.mem_nhds h0] with s hs
    have hVs := contMDiffOn_time_slice hV hs
    have hmetric := speedSquared_in_chart_on_piece g x hab hsub ht
      ((hVs t (hsub ht)).mdifferentiableWithinAt (by simp)) (hcoords s hs t ht).1
    have heq : EqOn (φ ∘ fun r => V (s, r)) (fun r => q r + s • (η r • v)) J :=
      fun r hr => (hcoords s hs r hr).2
    have htime : HasDerivWithinAt (fun r => q r + s • (η r • v)) (ut s) J t :=
      (((hq t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).add
        ((((hη.differentiable (by simp) t).hasDerivAt.smul_const v).const_smul s).hasDerivWithinAt)
    have hv := (htime.congr heq (heq ht)).derivWithin (uniqueDiffOn_Icc hab t ht)
    change speedSquared g (fun r => V (s, r)) t / 2 = _
    rw [hmetric, hv]
    exact congrArg (fun z : E => A z (ut s) (ut s) / 2) (heq ht)
  have hident := (hformula.congr_of_eventuallyEq hevent).unique (hd t (hsub ht))
  rw [← hident]
  change chartForce A (q t) (u t) v * η t + A (q t) (u t) v * deriv η t = _
  rw [chartForce_apply]
  simp only [xt, ut, zero_smul, add_zero, map_smul, smul_apply, smul_eq_mul]
  ring

end


open Set Filter MeasureTheory intervalIntegral
open scoped ContDiff Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private noncomputable def chartAcceleration (X : ℝ × ℝ → E) (t : ℝ) : E :=
  deriv (deriv (fun s : ℝ => X (s, t))) 0

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem coordinate_piece_hessian
    {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) {a b : ℝ} (hab : a < b)
    {X : ℝ × ℝ → E} (hX : ContDiffOn ℝ ∞ X (U ×ˢ Icc a b))
    {W : Set E} (hW : IsOpen W) (hXW : MapsTo X (U ×ˢ Icc a b) W)
    {A : E → MetricForm E} (hA : ContDiffOn ℝ ∞ A W)
    (hsym : ∀ t ∈ Icc a b, ∀ v w, A (X (0, t)) v w = A (X (0, t)) w v)
    {H : ℝ → ℝ} (hHc : ContinuousOn H (Icc a b))
    (hH : ∀ t ∈ Icc a b, HasDerivAt
      (deriv (fun s => A (X (s, t))
        (directional (U ×ˢ Icc a b) (0, 1) X (s, t))
        (directional (U ×ˢ Icc a b) (0, 1) X (s, t)) / 2)) (H t) 0)
    (hza : deriv (fun s : ℝ => X (s, a)) 0 = 0)
    {μ B D speed : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hspeed : 0 ≤ speed)
    (hc : 0 ≤ μ - (2 * B) * (speed * (b - a)) - (D / 2) * (speed * (b - a)) ^ 2)
    (hμ : ∀ t ∈ Icc a b, ∀ w, μ * ‖w‖ ^ 2 ≤ A (X (0, t)) w w)
    (hB' : ∀ t ∈ Icc a b, ‖fderiv ℝ A (X (0, t))‖ ≤ B)
    (hD' : ∀ t ∈ Icc a b, ‖fderiv ℝ (fderiv ℝ A) (X (0, t))‖ ≤ D)
    (hu : ∀ t ∈ Icc a b, ‖directional (U ×ˢ Icc a b) (0, 1) X (0, t)‖ ≤ speed) :
    let u := fun t => directional (U ×ˢ Icc a b) (0, 1) X (0, t)
    let P := fun t => A (X (0, t)) (u t)
    let G := fun t => chartForce A (X (0, t)) (u t)
    ContDiffOn ℝ ∞ P (Icc a b) → ContinuousOn G (Icc a b) →
    EqOn (derivWithin P (Icc a b)) G (Ioo a b) →
    P b (chartAcceleration X b) - P a (chartAcceleration X a) ≤ ∫ t in a..b, H t := by
  intro u P G hP hG hEL
  let J := Icc a b
  let S := U ×ˢ J
  let dx := directional S (1, 0) X
  let y := directional S (0, 1) X
  let dy := directional S (1, 0) y
  let ddx := directional S (1, 0) dx
  let ddy := directional S (1, 0) dy
  let z : ℝ → E := fun t => dx (0, t)
  let dz : ℝ → E := fun t => dy (0, t)
  let w : ℝ → E := fun t => ddx (0, t)
  let dw : ℝ → E := fun t => ddy (0, t)
  have hS : UniqueDiffOn ℝ S := hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have hcl : S ⊆ closure (interior S) := rectangle_subset_closure_interior hU hab
  have hdx := contDiffOn_partial hS hX (1, 0)
  have hy := contDiffOn_partial hS hX (0, 1)
  have hdy := contDiffOn_partial hS hy (1, 0)
  have hddx := contDiffOn_partial hS hdx (1, 0)
  have hddy := contDiffOn_partial hS hdy (1, 0)
  have hslice : MapsTo (fun t : ℝ => ((0 : ℝ), t)) J S := fun _ ht => ⟨h0, ht⟩
  have hline : Continuous (fun t : ℝ => ((0 : ℝ), t)) := continuous_const.prodMk continuous_id
  have hz := hdx.continuousOn.comp hline.continuousOn hslice
  have hdz := hdy.continuousOn.comp hline.continuousOn hslice
  have hw := hddx.continuousOn.comp hline.continuousOn hslice
  have hdw := hddy.continuousOn.comp hline.continuousOn hslice
  have hm := partial_comm hS hcl hX (1, 0) (0, 1)
  have hmm := (partial_congr hS hm (1, 0)).trans (partial_comm hS hcl hdx (1, 0) (0, 1))
  have hzD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt z (dz t) t := by
    have ht' := Ioo_subset_Icc_self ht
    have hd := (hasDerivWithinAt_right_partial hdx h0 ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact hd.congr_deriv (hm (hslice ht')).symm
  have hwD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt w (dw t) t := by
    have ht' := Ioo_subset_Icc_self ht
    have hd := (hasDerivWithinAt_right_partial hddx h0 ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact hd.congr_deriv (hmm (hslice ht')).symm
  have hza' : z a = 0 := ((hasDerivAt_left_partial hU hX h0
    (left_mem_Icc.mpr hab.le)).deriv.symm.trans hza)
  have hwa (t : ℝ) (ht : t ∈ J) : chartAcceleration X t = w t := by
    apply (hasDerivAt_left_partial hU hdx h0 ht |>.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hU.mem_nhds h0] with s hs
    exact (hasDerivAt_left_partial hU hX hs ht).deriv
  let q := fun t : ℝ => X (0, t)
  let Q : ℝ → ℝ := fun t => A (q t) (dz t) (dz t) +
    fderiv ℝ A (q t) (z t) (dz t) (u t) +
    fderiv ℝ A (q t) (z t) (u t) (dz t) +
    fderiv ℝ (fderiv ℝ A) (q t) (z t) (z t) (u t) (u t) / 2
  have hR (t : ℝ) (ht : t ∈ J) : H t = Q t + (G t (w t) + P t (dw t)) := by
    have hdA (s : ℝ) (hs : s ∈ U) : DifferentiableAt ℝ A (X (s, t)) :=
      ((hA _ (hXW ⟨hs, ht⟩)).contDiffAt (hW.mem_nhds
        (hXW ⟨hs, ht⟩))).differentiableAt (by simp)
    have hA' := hA.fderiv_of_isOpen hW (m := ∞) (by simp)
    have hddA : DifferentiableAt ℝ (fderiv ℝ A) (X (0, t)) :=
      ((hA' _ (hXW ⟨h0, ht⟩)).contDiffAt (hW.mem_nhds
        (hXW ⟨h0, ht⟩))).differentiableAt (by simp)
    have hh := second_derivative_metric_evaluation hU h0 hdA hddA
      (fun s hs => hasDerivAt_left_partial hU hX hs ht)
      (hasDerivAt_left_partial hU hdx h0 ht)
      (fun s hs => hasDerivAt_left_partial hU hy hs ht)
      (hasDerivAt_left_partial hU hdy h0 ht) (hsym t ht)
    have he := (hH t ht).unique hh
    simpa [Q, q, G, P, u, z, dz, w, dw, dx, y, dy, ddx, ddy, chartForce_apply] using he
  have hRem : ContinuousOn (fun t => G t (w t) + P t (dw t)) J :=
    (hG.clm_apply hw).add (hP.continuousOn.clm_apply hdw)
  have hQc : ContinuousOn Q J := (hHc.sub hRem).congr (fun t ht => by
    change Q t = H t - (G t (w t) + P t (dw t))
    rw [hR t ht]
    ring)
  have hQ := integral_lower_bound_of_zero_endpoint hab (mul_nonneg (by norm_num) hB)
    (div_nonneg hD (by norm_num)) hspeed hz hdz hzD hza' hQc
    (fun t ht => coordinate_hessian_lower_bound (hμ t ht (dz t))
      (hB' t ht) (hD' t ht) (hu t ht))
  have hQ0 : 0 ≤ ∫ t in a..b, Q t :=
    (mul_nonneg hc (integral_nonneg hab.le fun _ _ => sq_nonneg _)).trans hQ
  have hbound := integral_euler_lagrange_boundary hab hP hG hEL hw hdw hwD
  change (∫ t in a..b, G t (w t) + P t (dw t)) = P b (w b) - P a (w a) at hbound
  have he :
      (∫ t in a..b, H t) = (∫ t in a..b, Q t) + (P b (w b) - P a (w a)) := by
    rw [← hbound, ← integral_add (hQc.intervalIntegrable_of_Icc hab.le)
      (hRem.intervalIntegrable_of_Icc hab.le)]
    exact integral_congr (fun t ht => hR t (by rwa [uIcc_of_le hab.le] at ht))
  rw [hwa _ (right_mem_Icc.mpr hab.le), hwa _ (left_mem_Icc.mpr hab.le), he]
  linarith only [hQ0]

end


open OMA.S_mo_386409 Set Filter MeasureTheory intervalIntegral
open scoped Manifold ContDiff Topology BigOperators

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem uniform_short_piece_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : Metric E M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ → M), IsGeodesic g γ →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → length g γ * (b - a) < δ →
      ∃ (x : M) (A B D : ℝ), 0 < A ∧ 0 ≤ B ∧ 0 ≤ D ∧
        0 ≤ A - 2 * B * (length g γ * (b - a) / Real.sqrt A) -
          (D / 2) * (length g γ * (b - a) / Real.sqrt A) ^ 2 ∧
        ∀ t ∈ Icc a b, γ t ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
          let q := extChartAt 𝓘(ℝ, E) x (γ t)
          (∀ w : E, A * ‖w‖ ^ 2 ≤ chartMetric g x q w w) ∧
            ‖fderiv ℝ (chartMetric g x) q‖ ≤ B ∧
            ‖fderiv ℝ (fderiv ℝ (chartMetric g x)) q‖ ≤ D := by
  classical
  choose U hUo hUx A B D hA hB hD hbound using chart_bounds_near g
  choose eps heps hcoeff using fun x : M => positive_short_coefficient (hA x) (hB x) (hD x)
  have hcover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hUx x⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hUo hcover
  have hchoose (z : M) : ∃ x ∈ T, z ∈ U x := by simpa using hT (mem_univ z)
  choose c hcT hcU using hchoose
  obtain ⟨ρ, hρ, hρgeom⟩ :=
    short_pieces_in_neighborhood (c := U ∘ c) g (fun z => (hUo _).mem_nhds (hcU z))
  have hfin (S : Finset M) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ S, η ≤ eps x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert x S _ ih =>
      obtain ⟨η, hη, hS⟩ := ih
      refine ⟨min (eps x) η, lt_min (heps x) hη, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hS z hz)
  obtain ⟨η, hη, hηT⟩ := hfin T
  refine ⟨min ρ η, lt_min hρ hη, fun γ hγ a b ha hab hb hsmall => ?_⟩
  obtain ⟨z, hz⟩ := hρgeom γ hγ.1 (fun _ ht => geodesic_length_eq_speed g hγ ht)
    a b ha hab.le hb (hsmall.trans_le (min_le_left _ _))
  have hlen : 0 ≤ length g γ :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  refine ⟨c z, A (c z), B (c z), D (c z), hA _, hB _, hD _, ?_, ?_⟩
  · apply hcoeff (c z) _ (mul_nonneg hlen (sub_nonneg.mpr hab.le))
    exact hsmall.trans_le ((min_le_right _ _).trans (hηT _ (hcT z)))
  · exact fun t ht => hbound _ _ (hz ht)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem integral_nonneg_of_piece_boundary_bounds
    {N : ℕ} {cut : ℕ → ℝ} {H boundary : ℝ → ℝ}
    (hmin : cut 0 = 0) (hmax : cut N = 1)
    (hleft : boundary 0 = 0) (hright : boundary 1 = 0)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1))
    (hcut : ∀ j < N, 0 ≤ cut j ∧ cut j ≤ cut (j + 1) ∧ cut (j + 1) ≤ 1)
    (hpiece : ∀ j < N,
      boundary (cut (j + 1)) - boundary (cut j) ≤ ∫ t in cut j..cut (j + 1), H t) :
    0 ≤ ∫ t in (0 : ℝ)..1, H t := by
  have hsum := Finset.sum_le_sum (fun j hj => hpiece j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub (fun j => boundary (cut j)),
    intervalIntegral.sum_integral_adjacent_intervals] at hsum
  · simpa [hmin, hmax, hleft, hright] using hsum
  · intro j hj
    rcases hcut j hj with ⟨ha, hab, hb⟩
    exact (hH.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab


open Set Filter Bundle
open scoped ContDiff Topology Manifold

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem second_derivative_comp_of_deriv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {q : ℝ → E}
    (hDiff : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ f (q s) ∧ DifferentiableAt ℝ q s)
    (hq : DifferentiableAt ℝ (deriv q) 0)
    (hf : DifferentiableAt ℝ (fun s => fderiv ℝ f (q s)) 0)
    (hz : deriv q 0 = 0) :
    deriv (deriv (f ∘ q)) 0 = fderiv ℝ f (q 0) (deriv (deriv q) 0) := by
  have hd :
      deriv (f ∘ q) =ᶠ[𝓝 0] fun s => fderiv ℝ f (q s) (deriv q s) := by
    filter_upwards [hDiff] with s hs
    exact (hs.1.hasFDerivAt.comp_hasDerivAt s hs.2.hasDerivAt).deriv
  have hD := hf.hasDerivAt.clm_apply hq.hasDerivAt
  rw [hd.deriv_eq, hD.deriv, hz, map_zero, zero_add]




set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem transport_stationary_parameter_jet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p : ℝ → M} (hp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ p 0)
    {x y : M} (hx : p 0 ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hy : p 0 ∈ (extChartAt 𝓘(ℝ, E) y).source)
    (hz : deriv (extChartAt 𝓘(ℝ, E) y ∘ p) 0 = 0) :
    let I := 𝓘(ℝ, E)
    let ex := trivializationAt E (TangentSpace I (M := M)) x
    let ey := trivializationAt E (TangentSpace I (M := M)) y
    let qx := extChartAt I x ∘ p
    let qy := extChartAt I y ∘ p
    deriv qx 0 = 0 ∧
      ex.symmL ℝ (p 0) (deriv (deriv qx) 0) =
        ey.symmL ℝ (p 0) (deriv (deriv qy) 0) := by
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let ψ := extChartAt I y
  let qx := φ ∘ p
  let qy := ψ ∘ p
  let F := φ ∘ ψ.symm
  let W := ψ.target ∩ ψ.symm ⁻¹' φ.source
  have hW : IsOpen W := (continuousOn_extChartAt_symm y).isOpen_inter_preimage
    (isOpen_extChartAt_target y) (isOpen_extChartAt_source x)
  have hqyW : qy 0 ∈ W := by
    refine ⟨ψ.map_source hy, ?_⟩
    change ψ.symm (ψ (p 0)) ∈ φ.source
    rw [ψ.left_inv hy]
    exact hx
  have hF : ContDiffOn ℝ ∞ F W := by
    have hFm : ContMDiffOn I I ∞ F W :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x)).comp
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) y).mono inter_subset_left)
        (fun z hz => by simpa [φ] using hz.2)
    exact hFm.contDiffOn
  have hq : ContDiffAt ℝ ∞ qy 0 := by
    have hy' : p 0 ∈ (chartAt E y).source := by simpa using hy
    have hψ : ContMDiffAt I I ∞ ψ (p 0) :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := y) _ hy').contMDiffAt
        ((chartAt E y).open_source.mem_nhds hy')
    exact (hψ.comp 0 hp).contDiffAt
  have hnear : qx =ᶠ[𝓝 0] F ∘ qy := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds hy)] with s hs
    change φ (p s) = φ (ψ.symm (ψ (p s)))
    rw [ψ.left_inv hs]
  have hF₀ := (hF _ hqyW).contDiffAt (hW.mem_nhds hqyW)
  have hderF := hF.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hderq := hq.derivWithin (m := ∞) (by simp)
  have hevent : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ F (qy s) ∧ DifferentiableAt ℝ qy s := by
    have hq1 : ContDiffAt ℝ 1 qy 0 := hq.of_le (by simp)
    have hqdiff : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ 1 qy s := hq1.eventually (by simp)
    filter_upwards [hq.continuousAt.preimage_mem_nhds (hW.mem_nhds hqyW), hqdiff] with s hs hs'
    exact ⟨((hF _ hs).contDiffAt (hW.mem_nhds hs)).differentiableAt (by simp),
      hs'.differentiableAt (by simp)⟩
  have hderFq : DifferentiableAt ℝ (fun s => fderiv ℝ F (qy s)) 0 :=
    ((((hderF _ hqyW).contDiffAt (hW.mem_nhds hqyW)).comp 0 hq).differentiableAt (by simp))
  -- At a vanishing first derivative, the chart transition acts linearly on acceleration.
  have hsecond := second_derivative_comp_of_deriv_eq_zero hevent
    (hderq.differentiableAt (by simp)) hderFq hz
  refine ⟨hnear.deriv_eq.trans ?_, ?_⟩
  · rw [(hF₀.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt _
      (hq.differentiableAt (by simp)).hasDerivAt).deriv, hz, map_zero]
  let ex := trivializationAt E (TangentSpace I (M := M)) x
  let ey := trivializationAt E (TangentSpace I (M := M)) y
  have hx' : p 0 ∈ (chartAt E x).source := by simpa using hx
  have hy' : p 0 ∈ (chartAt E y).source := by simpa using hy
  have hforward : F ∘ ψ =ᶠ[𝓝 (p 0)] φ := by
    filter_upwards [(isOpen_extChartAt_source y).mem_nhds hy] with z hz'
    change φ (ψ.symm (ψ z)) = φ z
    rw [ψ.left_inv hz']
  have hlin : (fderiv ℝ F (qy 0)).comp (ey.continuousLinearMapAt ℝ (p 0)) =
      ex.continuousLinearMapAt ℝ (p 0) := by
    have hchain : mfderiv I I (F ∘ ψ) (p 0) =
        (mfderiv I I F (ψ (p 0))).comp (mfderiv I I ψ (p 0)) :=
      mfderiv_comp (I' := I) (p 0)
        (hF₀.differentiableAt (by simp)).mdifferentiableAt
        (mdifferentiableAt_extChartAt (I := I) hy')
    have hder : mfderiv I I F (ψ (p 0)) = fderiv ℝ F (qy 0) := mfderiv_eq_fderiv
    have hcomp : mfderiv I I (F ∘ ψ) (p 0) =
        (fderiv ℝ F (qy 0)).comp (mfderiv I I ψ (p 0)) :=
      hchain.trans (congrArg (fun L : E →L[ℝ] E => L.comp (mfderiv I I ψ (p 0))) hder)
    have hcharts : mfderiv I I (F ∘ ψ) (p 0) = mfderiv I I φ (p 0) :=
      hforward.mfderiv_eq
    have hex : ex.continuousLinearMapAt ℝ (p 0) = mfderiv I I φ (p 0) :=
      TangentBundle.continuousLinearMapAt_trivializationAt hx'
    have hey : ey.continuousLinearMapAt ℝ (p 0) = mfderiv I I ψ (p 0) :=
      TangentBundle.continuousLinearMapAt_trivializationAt hy'
    rw [hex, hey, ← hcomp, hcharts]
  have hxb : p 0 ∈ ex.baseSet := by simpa [ex, I] using hx'
  have hyb : p 0 ∈ ey.baseSet := by simpa [ey, I] using hy'
  let w := deriv (deriv qy) 0
  have he := congrArg (fun L : TangentSpace I (p 0) →L[ℝ] E => L (ey.symmL ℝ (p 0) w)) hlin
  simp only [ContinuousLinearMap.comp_apply, ey.continuousLinearMapAt_symmL hyb] at he
  change ex.symmL ℝ (p 0) (deriv (deriv qx) 0) = ey.symmL ℝ (p 0) w
  rw [hnear.deriv.deriv_eq, hsecond]
  change ex.symmL ℝ (p 0) (fderiv ℝ F (qy 0) w) = _
  rw [he, ex.symmL_continuousLinearMapAt hxb]

open OMA.S_mo_386409 Set Filter Bundle
open scoped Manifold ContDiff Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def boundaryMomentum (g : Metric E M) (γ : ℝ → M)
    (V : ℝ × ℝ → M) (t : ℝ) : ℝ :=
  let I := 𝓘(ℝ, E)
  let e := trivializationAt E (TangentSpace I (M := M)) (γ t)
  g.inner (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1)
    (e.symmL ℝ (γ t) (chartAcceleration (extChartAt I (γ t) ∘ V) t))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem chart_momentum_eq_boundaryMomentum (g : Metric E M)
    {γ : ℝ → M} {V : ℝ × ℝ → M} {x : M} {a b t : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => V (s, t)) 0)
    (hbase : V (0, t) = γ t) (hx : γ t ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hz : deriv (fun s => extChartAt 𝓘(ℝ, E) (γ t) (V (s, t))) 0 = 0) :
    let q := extChartAt 𝓘(ℝ, E) x ∘ γ
    let X := extChartAt 𝓘(ℝ, E) x ∘ V
    (deriv (fun s => X (s, t)) 0 = 0) ∧
      chartMetric g x (q t) (derivWithin q (Icc a b) t) (chartAcceleration X t) =
        boundaryMomentum g γ V t := by
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let q := φ ∘ γ
  let e := trivializationAt E (TangentSpace I (M := M)) x
  let v := mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1
  have hx' : γ t ∈ (chartAt E x).source := by simpa using hx
  have hb : γ t ∈ e.baseSet := by simpa [e, I] using hx'
  have ht0 := hsub ht
  have hφ := mdifferentiableAt_extChartAt (I := I) (x := x) hx'
  have hd := mfderiv_comp_mfderivWithin t hφ hγ (uniqueDiffOn_Icc_zero_one.uniqueMDiffOn t ht0)
  rw [mfderivWithin_eq_fderivWithin] at hd
  have hv : derivWithin q (Icc a b) t = mfderiv I I φ (γ t) v := by
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab t ht)
      (hφ.comp_mdifferentiableWithinAt t hγ).differentiableWithinAt]
    exact congrArg (fun D : ℝ →L[ℝ] E => D 1) hd
  have he := e.symmL_continuousLinearMapAt (R := ℝ) hb v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx'] at he
  obtain ⟨hfirst, hacc⟩ := transport_stationary_parameter_jet hV
    (x := x) (y := γ t) (hbase ▸ hx) (by rw [hbase]; exact mem_extChartAt_source _) hz
  change deriv (fun s => φ (V (s, t))) 0 = 0 at hfirst
  refine ⟨hfirst, ?_⟩
  change e.symmL ℝ (V (0, t)) (chartAcceleration (φ ∘ V) t) =
    (trivializationAt E (TangentSpace I (M := M)) (γ t)).symmL ℝ (V (0, t))
      (chartAcceleration (extChartAt I (γ t) ∘ V) t) at hacc
  rw [hbase] at hacc
  change chartMetric g x (φ (γ t)) (derivWithin q (Icc a b) t)
    (chartAcceleration (φ ∘ V) t) = _
  rw [chartMetric_apply g x hx, hv]
  change g.inner (γ t) (e.symmL ℝ (γ t) (mfderiv I I φ (γ t) v))
    (e.symmL ℝ (γ t) (chartAcceleration (φ ∘ V) t)) = _
  change e.symmL ℝ (γ t) (mfderiv I I φ (γ t) v) = v at he
  rw [he, hacc]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem contMDiffAt_parameter_slice
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U)
    (h0 : 0 ∈ U) {V : P × ℝ → M}
    (hV : ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun p => V (p, t)) 0 := by
  have hline : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P × ℝ) ∞ (fun p : P => (p, t)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact (hV.comp hline.contMDiffOn (fun _ hp => ⟨hp, ht⟩) 0 h0).contMDiffAt (hU.mem_nhds h0)

end

open OMA.S_mo_386409 Set Filter Bundle MeasureTheory intervalIntegral
open scoped Manifold ContDiff Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem piece_hessian_bound (g : Metric E M) {γ : ℝ → M} (hγ : IsGeodesic g γ)
    {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) {V : ℝ × ℝ → M}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ Icc 0 1))
    (hbase : ∀ t ∈ Icc (0 : ℝ) 1, V (0, t) = γ t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {x : M} (hx : MapsTo γ (Icc a b) (extChartAt 𝓘(ℝ, E) x).source)
    {H : ℝ → ℝ} (hHc : ContinuousOn H (Icc (0 : ℝ) 1))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (deriv (fun s => speedSquared g (fun r => V (s, r)) t / 2)) (H t) 0)
    (hz : deriv (fun s => extChartAt 𝓘(ℝ, E) x (V (s, a))) 0 = 0)
    {μ B D : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hsmall : 0 ≤ μ - 2 * B * (length g γ * (b - a) / Real.sqrt μ) -
      (D / 2) * (length g γ * (b - a) / Real.sqrt μ) ^ 2)
    (hbound : ∀ t ∈ Icc a b,
      let q := extChartAt 𝓘(ℝ, E) x (γ t)
      (∀ w : E, μ * ‖w‖ ^ 2 ≤ chartMetric g x q w w) ∧
        ‖fderiv ℝ (chartMetric g x) q‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (chartMetric g x)) q‖ ≤ D) :
    let X := extChartAt 𝓘(ℝ, E) x ∘ V
    let q := extChartAt 𝓘(ℝ, E) x ∘ γ
    let momentum := fun t => chartMetric g x (q t) (derivWithin q (Icc a b) t)
    momentum b (chartAcceleration X b) - momentum a (chartAcceleration X a) ≤
      ∫ t in a..b, H t := by
  let I := 𝓘(ℝ, E)
  let φ := extChartAt I x
  let J := Icc a b
  let X := φ ∘ V
  let q := φ ∘ γ
  let A := chartMetric g x
  let speed := length g γ / Real.sqrt μ
  have hsub := Icc_subset_Icc ha hb
  obtain ⟨W, hW, hW0, hWU, hWV⟩ := family_in_chart_near_zero hU h0 hsub x hV
    (fun t ht => by rw [hbase t (hsub ht)]; exact hx ht)
  let S := W ×ˢ J
  have hX : ContDiffOn ℝ ∞ X S :=
    ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := x)).comp
      (hV.mono (prod_mono hWU hsub)) (fun z hz => by simpa using hWV hz)).contDiffOn
  have htarget : MapsTo X S φ.target := fun z hz => φ.map_source (hWV hz)
  have hq (t : ℝ) (ht : t ∈ J) : X (0, t) = q t :=
    congrArg φ (hbase t (hsub ht))
  let u := fun t => directional S (0, 1) X (0, t)
  have huu : EqOn u (derivWithin q J) J := by
    intro t ht
    exact ((hasDerivWithinAt_right_partial hX hW0 ht).congr
      (fun r hr => (hq r hr).symm) (hq t ht).symm).derivWithin (uniqueDiffOn_Icc hab t ht) |>.symm
  have hsym t (ht : t ∈ J) (v w : E) : A (X (0, t)) v w = A (X (0, t)) w v := by
    rw [hq t ht, show q t = φ (γ t) from rfl, chartMetric_apply g x (hx ht),
      chartMetric_apply g x (hx ht)]
    exact g.symm _ _ _
  have hdensity (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (deriv (fun s => A (X (s, t))
        (directional S (0, 1) X (s, t)) (directional S (0, 1) X (s, t)) / 2)) (H t) 0 := by
    apply (hH t (hsub ht)).congr_of_eventuallyEq
    apply Filter.EventuallyEq.deriv
    filter_upwards [hW.mem_nhds hW0] with s hs
    have hsV := contMDiffOn_time_slice hV (hWU hs)
    have hvel := (hasDerivWithinAt_right_partial hX hs ht).derivWithin
      (uniqueDiffOn_Icc hab t ht)
    change A (X (s, t)) _ _ / 2 = speedSquared g (fun r => V (s, r)) t / 2
    rw [speedSquared_in_chart_on_piece g x hab hsub ht
      ((hsV t (hsub ht)).mdifferentiableWithinAt (by simp)) (hWV ⟨hs, ht⟩)]
    rw [← hvel]
    rfl
  have hnonneg : 0 ≤ length g γ :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  have hup (t : ℝ) (ht : t ∈ J) : ‖u t‖ ≤ speed := by
    have hsq := speedSquared_in_chart_on_piece g x hab hsub ht
      ((hγ.1 t (hsub ht)).mdifferentiableWithinAt (by simp)) (hx ht)
    change speedSquared g γ t = A (q t) (derivWithin q J t) (derivWithin q J t) at hsq
    rw [← huu ht] at hsq
    have hbnd := (hbound t ht).1 (u t)
    change μ * ‖u t‖ ^ 2 ≤ A (q t) (u t) (u t) at hbnd
    rw [← hsq] at hbnd
    have hsq0 : 0 ≤ speedSquared g γ t := (by positivity : 0 ≤ μ * ‖u t‖ ^ 2).trans hbnd
    have hl := geodesic_length_eq_speed g hγ (hsub ht)
    have hlen_sq : length g γ ^ 2 = speedSquared g γ t := by rw [hl, Real.sq_sqrt hsq0]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hμ)).2
    have hsqrt_sq := Real.sq_sqrt hμ.le
    have hprod : (‖u t‖ * Real.sqrt μ) ^ 2 ≤ length g γ ^ 2 := by
      rw [mul_pow, hsqrt_sq, hlen_sq, mul_comm]
      exact hbnd
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg (u t)) (Real.sqrt_nonneg μ)) hnonneg).mp hprod
  obtain ⟨hP, hG, hEL⟩ := chart_euler_lagrange g hγ x ha hab hb hx
  let P := fun t => A (q t) (derivWithin q J t)
  let G := fun t => chartForce A (q t) (derivWithin q J t)
  let PX := fun t => A (X (0, t)) (u t)
  let GX := fun t => chartForce A (X (0, t)) (u t)
  have hp : EqOn PX P J := fun t ht => by
    change A (X (0, t)) (u t) = _
    rw [hq t ht, huu ht]
  have hg : EqOn GX G J := fun t ht => by
    change chartForce A (X (0,t)) (u t) = _
    rw [hq t ht, huu ht]
  have hELX : EqOn (derivWithin PX J) GX (Ioo a b) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    rw [derivWithin_congr hp (hp ht'), hg ht']
    exact hEL ht
  have h := coordinate_piece_hessian hW hW0 hab hX (isOpen_extChartAt_target x) htarget
    (contDiffOn_chartMetric g x) hsym (hHc.mono hsub) hdensity hz hB hD
    (div_nonneg hnonneg (Real.sqrt_nonneg μ))
    (by simpa only [speed, div_mul_eq_mul_div, mul_comm (length g γ) (b - a),
      mul_assoc] using hsmall)
    (fun t ht w => by rw [hq t ht]; exact (hbound t ht).1 w)
    (fun t ht => by rw [hq t ht]; exact (hbound t ht).2.1)
    (fun t ht => by rw [hq t ht]; exact (hbound t ht).2.2)
    hup (hP.congr hp) (hG.congr hg) hELX
  change PX b (chartAcceleration X b) - PX a (chartAcceleration X a) ≤ _ at h
  rw [hp (right_mem_Icc.mpr hab.le), hp (left_mem_Icc.mpr hab.le)] at h
  exact h

end

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private noncomputable def cutTime {k : ℕ} (i : Fin k) : ℝ :=
  ((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
private theorem shortPiecesHessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : Metric E M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ → M), IsGeodesic g γ → ∀ (k n : ℕ)
      (V : (Fin n → ℝ) × ℝ → M), IsFixedEndpointVariation (E := E) γ V →
      length g γ < δ * ((k : ℝ) + 1) → ∀ v : Fin n → ℝ,
      (∀ i : Fin k, fderiv ℝ (fun p : Fin n → ℝ =>
        extChartAt 𝓘(ℝ, E) (γ (cutTime i)) (V (p, cutTime i))) 0 v = 0) →
      0 ≤ iteratedFDeriv ℝ 2 (fun p : Fin n → ℝ => energy g (fun t => V (p, t)))
        0 (fun _ => v) := by
  obtain ⟨δ, hδ, huniform⟩ := uniform_short_piece_bounds g
  refine ⟨δ, hδ, fun γ hγ k n V hV hshort v hcuts => ?_⟩
  obtain ⟨U, hU, h0, hV, hbase, hend⟩ := hV
  let I := 𝓘(ℝ, E)
  let P := Fin n → ℝ
  let J := Icc (0 : ℝ) 1
  let f : P × ℝ → ℝ := fun z => speedSquared g (fun r => V (z.1, r)) z.2 / 2
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ J) := (contDiffOn_speedSquared_family g hU hV).div_const 2
  obtain ⟨H, hHc, hH, hHess⟩ := hessian_intervalIntegral hU h0 zero_lt_one hf v
  have henergy : (fun p => ∫ t in (0 : ℝ)..1, f (p, t)) =
      (fun p => energy g (fun t => V (p, t))) := by
    funext p
    unfold energy
    change (∫ t in (0 : ℝ)..1, speedSquared g (fun r => V (p, r)) t / 2) = _
    rw [intervalIntegral.integral_div]
    ring
  rw [← henergy, hHess]
  let W := (fun s : ℝ => s • v) ⁻¹' U
  let Y : ℝ × ℝ → M := fun z => V (z.1 • v, z.2)
  have hline : ContDiff ℝ ∞ (fun s : ℝ => s • v) := contDiff_id.smul contDiff_const
  have hW : IsOpen W := hU.preimage hline.continuous
  have hW0 : 0 ∈ W := by simpa [W] using h0
  have hY : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Y (W ×ˢ J) := by
    have hmap : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1 • v, z.2)) :=
      (hline.comp contDiff_fst).prodMk contDiff_snd
    exact hV.comp hmap.contMDiff.contMDiffOn fun z hz => ⟨hz.1, hz.2⟩
  have hYbase (t : ℝ) (ht : t ∈ J) : Y (0, t) = γ t := by
    simpa only [Y, zero_smul] using hbase t ht
  have hYH (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (deriv (fun s => speedSquared g (fun r => Y (s, r)) t / 2)) (H t) 0 :=
    hH t ht
  let cut : ℕ → ℝ := fun j => (j : ℝ) / ((k : ℝ) + 1)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hc0 : cut 0 = 0 := by simp [cut]
  have hc1 : cut (k + 1) = 1 := by simp [cut, hk.ne']
  have hcge (j : ℕ) : 0 ≤ cut j := by dsimp [cut]; positivity
  have hcle {j : ℕ} (hj : j ≤ k + 1) : cut j ≤ 1 := by
    apply (div_le_iff₀ hk).2
    norm_cast
    simpa using hj
  have hcstep (j : ℕ) : cut j < cut (j + 1) := by
    exact (div_lt_div_iff_of_pos_right hk).2 (by exact_mod_cast Nat.lt_succ_self j)
  have hclen (j : ℕ) : length g γ * (cut (j + 1) - cut j) < δ := by
    have hd : cut (j + 1) - cut j = 1 / ((k : ℝ) + 1) := by
      simp only [cut, Nat.cast_add, Nat.cast_one, ← sub_div]
      ring
    rw [hd, mul_one_div, div_lt_iff₀ hk]
    exact hshort
  have hfixL : (fun s => Y (s, 0)) =ᶠ[𝓝 0] fun _ => γ 0 := by
    filter_upwards [hW.mem_nhds hW0] with s hs
    exact (hend _ hs).1
  have hfixR : (fun s => Y (s, 1)) =ᶠ[𝓝 0] fun _ => γ 1 := by
    filter_upwards [hW.mem_nhds hW0] with s hs
    exact (hend _ hs).2
  have hfixed_chart {t : ℝ} (ht : (fun s => Y (s, t)) =ᶠ[𝓝 0] fun _ => γ t) :
      (fun s => extChartAt I (γ t) (Y (s, t))) =ᶠ[𝓝 0] fun _ => extChartAt I (γ t) (γ t) :=
    ht.fun_comp (extChartAt I (γ t))
  have hcenter (j : ℕ) (hj : j ≤ k + 1) :
      deriv (fun s => extChartAt I (γ (cut j)) (Y (s, cut j))) 0 = 0 := by
    by_cases hjmax : j = k + 1
    · rw [hjmax, hc1, (hfixed_chart hfixR).deriv_eq, deriv_const]
    cases j with
    | zero => rw [hc0, (hfixed_chart hfixL).deriv_eq, deriv_const]
    | succ j =>
      have hjk : j < k := by omega
      let i : Fin k := ⟨j, hjk⟩
      have heq : cut (j + 1) = cutTime i := by simp [cut, cutTime, i, Nat.cast_add]
      rw [heq]
      let t := cutTime i
      have ht : t ∈ J := by
        change cutTime i ∈ J
        rw [← heq]
        exact ⟨hcge _, hcle hj⟩
      have hd := contMDiffAt_parameter_slice hU h0 hV ht
      have hsrc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E _
      have hchart : MDifferentiableAt I I (extChartAt I (γ t)) (V (0, t)) := by
        rw [hbase t ht]
        exact mdifferentiableAt_extChartAt (I := I) hsrc
      have hdiff : DifferentiableAt ℝ (fun p : P => extChartAt I (γ t) (V (p, t))) 0 :=
        (hchart.comp 0 (hd.mdifferentiableAt (by simp))).differentiableAt
      have hs : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hder := (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)).deriv
      exact hder.trans (hcuts i)
  have hB (t : ℝ) (ht : (fun s => Y (s, t)) =ᶠ[𝓝 0] fun _ => γ t) :
      boundaryMomentum g γ Y t = 0 := by
    have hacc : chartAcceleration (extChartAt I (γ t) ∘ Y) t = 0 := by
      simpa only [chartAcceleration, Function.comp_apply, deriv_const'] using
        (hfixed_chart ht).deriv.deriv_eq
    change g.inner (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1)
      ((trivializationAt E (TangentSpace I (M := M)) (γ t)).symmL ℝ (γ t)
        (chartAcceleration (extChartAt I (γ t) ∘ Y) t)) = 0
    rw [hacc, map_zero, map_zero]
  -- The endpoint terms at the interior cut points cancel in the sum.
  apply integral_nonneg_of_piece_boundary_bounds hc0 hc1 (hB 0 hfixL) (hB 1 hfixR) hHc
    (fun j hj => ⟨hcge j, (hcstep j).le, hcle (by omega)⟩)
  intro j hj
  let a := cut j
  let b := cut (j + 1)
  have ha : 0 ≤ a := hcge j
  have hab : a < b := hcstep j
  have hb : b ≤ 1 := hcle (by omega)
  have hsub := Icc_subset_Icc ha hb
  obtain ⟨x, μ, B, D, hμ, hB, hD, hcoef, hbounds⟩ := huniform γ hγ a b ha hab hb (hclen j)
  have hx : MapsTo γ (Icc a b) (extChartAt I x).source := fun t ht => (hbounds t ht).1
  have hboundary (t : ℝ) (ht : t ∈ Icc a b)
      (hz : deriv (fun s => extChartAt I (γ t) (Y (s, t))) 0 = 0) :=
    chart_momentum_eq_boundaryMomentum g hab hsub ht
      ((hγ.1 t (hsub ht)).mdifferentiableWithinAt (by simp))
      (contMDiffAt_parameter_slice hW hW0 hY (hsub ht))
      (hYbase t (hsub ht)) (hx ht) hz
  have hL := hboundary a (left_mem_Icc.mpr hab.le) (hcenter j (by omega))
  have hR := hboundary b (right_mem_Icc.mpr hab.le) (hcenter (j + 1) (by omega))
  have hpiece := piece_hessian_bound g hγ hW hW0 hY hYbase ha hab hb hx hHc hYH
    hL.1 hμ hB hD hcoef (fun t ht => (hbounds t ht).2)
  simpa only [hL.2, hR.2] using hpiece

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_386409.main := by
  intro E _ _ M _ _ _ _ _ _ g
  obtain ⟨δ, hδ, hessian⟩ := shortPiecesHessian g
  refine ⟨((Module.finrank ℝ E : ℝ) + 1) / δ, by positivity, ?_⟩
  intro γ hγ
  have hlength : 0 ≤ length g γ :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)
  let k := ⌊length g γ / δ⌋₊
  have hk : (k : ℝ) ≤ length g γ / δ := Nat.floor_le (by positivity)
  have hshort : length g γ < δ * ((k : ℝ) + 1) := by
    rw [mul_comm, ← div_lt_iff₀ hδ]
    exact Nat.lt_floor_add_one _
  refine iSup_le fun n => iSup_le fun hn => ?_
  obtain ⟨V, hV, negative⟩ := hn
  let eval : (Fin n → ℝ) →ₗ[ℝ] (Fin k → E) := LinearMap.pi fun i =>
    (fderiv ℝ (fun p : Fin n → ℝ =>
      extChartAt 𝓘(ℝ, E) (γ (cutTime i)) (V (p, cutTime i))) 0).toLinearMap
  -- A negative direction cannot vanish at every cut point.
  have hinj : Function.Injective eval := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro v hv
    by_contra! hne
    have hvzero : eval v = 0 := LinearMap.mem_ker.mp hv
    have hvne : v ≠ 0 := fun he => hne (by simp [he])
    exact (not_lt_of_ge (hessian γ hγ k n V hV hshort v
      (fun i => congrFun hvzero i))) (negative v hvne)
  have hdim : n ≤ k * Module.finrank ℝ E := by
    simpa [Module.finrank_pi_fintype, Finset.sum_const] using
      LinearMap.finrank_le_finrank_of_injective hinj
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hdim' : (n : ℝ) ≤ (k : ℝ) * (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  calc
    (n : ℝ) ≤ (k : ℝ) * (Module.finrank ℝ E : ℝ) := hdim'
    _ ≤ (length g γ / δ) * (Module.finrank ℝ E : ℝ) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ (length g γ / δ) * ((Module.finrank ℝ E : ℝ) + 1) := by gcongr; linarith
    _ = ((Module.finrank ℝ E : ℝ) + 1) / δ * length g γ := by ring

end
