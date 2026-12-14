import OMAStatements.S_mo_294956

/-!
The Gaussian rotation gives a Poincare bound for Lipschitz functions. A weighted
measure on the squared radius lets us approximate the given radial vector field
by gradients. The nearest radial function in L2 then gives the required bound.
-/

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal RealInnerProductSpace Topology Interval

namespace RadialGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def q0 (t : ℝ) (w : E × E) : E × E :=
  ContinuousLinearMap.rotation t w

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem q1 : Continuous (fun q : ℝ × (E × E) => q0 q.1 q.2) := by
  simp only [q0, ContinuousLinearMap.rotation_apply]
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem q2 (w : E × E) (t : ℝ) :
    HasDerivAt (fun u => (q0 u w).1) (q0 t w).2 t := by
  simp only [q0, ContinuousLinearMap.rotation_apply]
  exact ((Real.hasDerivAt_cos t).smul_const w.1).add ((Real.hasDerivAt_sin t).smul_const w.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem q3 (w : E × E) :
    LipschitzWith (‖w.1‖₊ + ‖w.2‖₊) (fun t => (q0 t w).1) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  simp only [q0, ContinuousLinearMap.rotation_apply, dist_eq_norm, NNReal.coe_add,
    coe_nnnorm]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  have hc : ‖Real.cos t - Real.cos u‖ ≤ ‖t - u‖ := by
    simpa [dist_eq_norm] using (Real.lipschitzWith_cos.dist_le_mul t u)
  have hs : ‖Real.sin t - Real.sin u‖ ≤ ‖t - u‖ := by
    simpa [dist_eq_norm] using (Real.lipschitzWith_sin.dist_le_mul t u)
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖w.1‖ _, mul_comm ‖w.2‖ _]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg w.1))
    (mul_le_mul_of_nonneg_right hs (norm_nonneg w.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem q4 (t : ℝ) (w : E × E) :
    ‖(q0 t w).2‖ ≤ ‖w.1‖ + ‖w.2‖ := by
  simp only [q0, ContinuousLinearMap.rotation_apply]
  calc
    _ ≤ ‖(-Real.sin t) • w.1‖ + ‖Real.cos t • w.2‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg]
      have hs := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (norm_nonneg w.1)
      have hc := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (norm_nonneg w.2)
      simpa only [one_mul] using add_le_add hs hc

private noncomputable def q5 (f : E → ℝ) (t : ℝ) (w : E × E) : ℝ :=
  fderiv ℝ f (q0 t w).1 (q0 t w).2

private theorem q6 (f : E → ℝ) : Measurable (gradient f) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

private theorem q7 (f : E → ℝ) :
    Measurable (fun q : ℝ × (E × E) => q5 f q.1 q.2) := by
  simp only [q5, ← inner_gradient_left]
  exact ((q6 f).comp q1.measurable.fst).inner
    q1.measurable.snd

private theorem q8 {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (t : ℝ) (w : E × E) : ‖q5 f t w‖ ≤ (K : ℝ) * (‖w.1‖ + ‖w.2‖) := by
  unfold q5
  calc
    _ ≤ ‖fderiv ℝ f (q0 t w).1‖ * ‖(q0 t w).2‖ :=
      (fderiv ℝ f (q0 t w).1).le_opNorm _
    _ ≤ _ := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf)
      (q4 t w) (norm_nonneg _) K.coe_nonneg

private theorem q9 {f : E → ℝ} {w : E × E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (q0 t w).1) :
    HasDerivAt (fun t => f (q0 t w).1) (q5 f t w) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (q2 w t)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem q10 {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x : E) :
    ‖gradient f x‖ ≤ (K : ℝ) := by
  simpa [gradient] using (norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hf)

private theorem q11 {μ : Measure E} [IsGaussian μ]
    (hc : ∫ x, x ∂μ = 0) (t : ℝ) : MeasurePreserving (q0 t) (μ.prod μ) (μ.prod μ) :=
  ⟨(ContinuousLinearMap.rotation t).continuous.measurable, IsGaussian.map_rotation_eq_self hc t⟩

private theorem q12 {f : E → ℝ} {μ : Measure E} [IsGaussian μ]
    (hc : ∫ x, x ∂μ = 0) (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x) (η : Measure ℝ)
    [SFinite η] :
    ∀ᵐ w ∂μ.prod μ, ∀ᵐ t ∂η, DifferentiableAt ℝ f (q0 t w).1 := by
  have hmeas : MeasurableSet {q : ℝ × (E × E) | DifferentiableAt ℝ f (q0 q.1 q.2).1} :=
    q1.measurable.fst (measurableSet_of_differentiableAt ℝ f)
  have htf : ∀ t : ℝ, ∀ᵐ w ∂μ.prod μ, DifferentiableAt ℝ f (q0 t w).1 := by
    intro t
    exact (q11 hc t).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hd)
  exact (Measure.ae_ae_comm hmeas).mp (Eventually.of_forall htf)

private theorem q13 {f : E → ℝ} {K : ℝ≥0} {μ : Measure E} [IsGaussian μ]
    (hf : LipschitzWith K f) : MemLp f 2 μ := by
  have hzero : (fun x => f x - f 0) 0 = 0 := sub_self _
  have hl : LipschitzWith K (fun x => f x - f 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using (hf.dist_le_mul x y)
  have hm : MemLp (fun x => f x - f 0) 2 μ :=
    hl.comp_memLp hzero (IsGaussian.memLp_id μ _ (by simp))
  convert hm.add (memLp_const (f 0)) using 1
  ext x
  exact (sub_add_cancel _ _).symm

private theorem q14 {w : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 a))) :
    (∫ t in 0..a, w t) ^ 2 ≤ a * ∫ t in 0..a, w t ^ 2 := by
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
  let η : Measure ℝ := volume.restrict (Ioc 0 a)
  change (∫ t, w t ∂η) ^ 2 ≤ a * ∫ t, w t ^ 2 ∂η
  have : IsFiniteMeasure η := ⟨by simp [η, Measure.restrict_apply, Real.volume_Ioc]⟩
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg h₂
    (f := fun t => ‖w t‖) (g := fun _ => (1 : ℝ))
    (ae_of_all η fun _ => norm_nonneg _) (ae_of_all η fun _ => zero_le_one)
    (by simpa using hw.norm) (by simpa using (memLp_const (μ := η) (p := 2) (1 : ℝ)))
  have hmass : (∫ _ : ℝ, (1 : ℝ) ∂η) = a := by
    simp [η, integral_const, measureReal_def, Real.volume_Ioc, ha]
  have hc' : ∫ t, ‖w t‖ ∂η ≤
      Real.sqrt (∫ t, w t ^ 2 ∂η) * Real.sqrt a := by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs, hmass] using hc
  have hbound := (norm_integral_le_integral_norm (f := w) (μ := η)).trans hc'
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), Real.sq_sqrt ha] at hsq
  simpa [Real.norm_eq_abs, mul_comm] using hsq

private theorem q15 {f : E → ℝ} {K : ℝ≥0} {μ : Measure E} [IsGaussian μ]
    (hf : LipschitzWith K f) (hc : ∫ x, x ∂μ = 0)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x) :
    ∀ᵐ w ∂μ.prod μ, (f w.1 - f w.2)^2 ≤
      (Real.pi / 2) * ∫ t in 0..Real.pi/2, q5 f t w ^ 2 := by
  let L := Real.pi / 2
  have hL : 0 ≤ L := by positivity
  let η : Measure ℝ := volume.restrict (Ioc 0 L)
  have : IsFiniteMeasure η := ⟨by simp [η, Measure.restrict_apply, Real.volume_Ioc]⟩
  filter_upwards [q12 hc hd η] with w hw
  have habs : AbsolutelyContinuousOnInterval (fun t => f (q0 t w).1) 0 L :=
    (hf.comp (q3 w)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hm : MemLp (fun t => q5 f t w) 2 η := by
    refine (memLp_const ((K : ℝ) * (‖w.1‖ + ‖w.2‖))).mono' ?_ ?_
    · exact ((q7 f).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact ae_of_all η fun t => q8 hf t w
  have hae : (fun t => q5 f t w) =ᵐ[η] deriv (fun t => f (q0 t w).1) := by
    filter_upwards [hw] with t ht
    exact (q9 ht).deriv.symm
  have hI : (∫ t in 0..L, q5 f t w) = f w.2 - f w.1 := by
    calc
      _ = ∫ t in 0..L, deriv (fun t => f (q0 t w).1) t := by
        rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
        exact integral_congr_ae hae
      _ = _ := by
        rw [habs.integral_deriv_eq_sub]
        simp [q0, ContinuousLinearMap.rotation_apply, L]
  have hsq := q14 hL hm
  rw [hI] at hsq
  convert hsq using 1; ring

private theorem q16 {f : E → ℝ} {K : ℝ≥0} {μ : Measure E} [IsGaussian μ]
    (hf : LipschitzWith K f) (η : Measure ℝ) [IsFiniteMeasure η] :
    Integrable (fun z : ℝ × (E × E) => q5 f z.1 z.2 ^ 2) (η.prod (μ.prod μ)) := by
  have hnorm : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
    (IsGaussian.memLp_id μ 2 (by simp)).norm.integrable_sq
  have hr : Integrable (fun w : E × E => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) (μ.prod μ) :=
    (hnorm.comp_fst μ).add (hnorm.comp_snd μ)
  have hb : Integrable (fun z : ℝ × (E × E) =>
      ((K : ℝ) ^ 2 * 2) * (‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2)) (η.prod (μ.prod μ)) :=
    hr.const_mul _ |>.comp_snd η
  refine hb.mono' ((q7 f).pow_const _).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (norm_nonneg _) (q8 hf z.1 z.2) 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow] at h
  refine h.trans ?_
  nlinarith [mul_nonneg (sq_nonneg (K : ℝ)) (sq_nonneg (‖z.2.1‖ - ‖z.2.2‖))]

private theorem q17 {f : E → ℝ} {K : ℝ≥0} {μ : Measure E} [IsGaussian μ]
    (hf : LipschitzWith K f) (hc : ∫ x, x ∂μ = 0)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x)
    (hCov : ∀ u : E, covarianceBilin μ u u ≤ ‖u‖ ^ 2) :
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) ≤
      (Real.pi / 2)^2 * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  let L := Real.pi / 2
  have hL : 0 ≤ L := by positivity
  let η : Measure ℝ := volume.restrict (Ioc 0 L)
  have : IsFiniteMeasure η := ⟨by simp [η, Measure.restrict_apply, Real.volume_Ioc]⟩
  have hη : η.real univ = L := by
    simp [η, measureReal_def, Real.volume_Ioc, hL]
  have hga := q13 (μ := μ) hf
  have hdiff : MemLp (fun w : E × E => f w.1 - f w.2) 2 (μ.prod μ) :=
    (hga.comp_fst μ).sub (hga.comp_snd μ)
  have hI : (∫ w : E × E, f w.1 - f w.2 ∂μ.prod μ) = 0 := by
    rw [integral_sub ((hga.integrable one_le_two).comp_fst μ)
      ((hga.integrable one_le_two).comp_snd μ), integral_fun_fst, integral_fun_snd]
    simp
  have hv : (∫ w : E × E, (f w.1 - f w.2)^2 ∂μ.prod μ) =
      2 * (∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ) := by
    rw [← variance_of_integral_eq_zero hdiff.aemeasurable hI,
      ← variance_eq_integral hga.aemeasurable]
    simpa only [sub_eq_add_neg, Pi.neg_apply, variance_neg, two_mul] using
      (variance_add_prod hga hga.neg)
  have hsq := q16 (μ := μ) hf η
  have hpath : (∫ w : E × E, (f w.1 - f w.2)^2 ∂μ.prod μ) ≤
      ∫ w : E × E, L * (∫ t, q5 f t w ^ 2 ∂η) ∂μ.prod μ := by
    apply integral_mono_ae hdiff.integrable_sq (hsq.integral_prod_right.const_mul L)
    filter_upwards [q15 hf hc hd] with w hw
    simpa only [η, L, intervalIntegral.integral_of_le (show 0 ≤ Real.pi / 2 by positivity)]
      using hw
  have hkernel : Integrable (fun w : E × E => (inner ℝ (gradient f w.1) w.2)^2)
      (μ.prod μ) := by
    have hi : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
      (IsGaussian.memLp_id μ 2 (by simp)).norm.integrable_sq
    have hm : Measurable (fun w : E × E => (inner ℝ (gradient f w.1) w.2)^2) :=
      (((q6 f).comp measurable_fst).inner measurable_snd).pow_const _
    refine ((hi.comp_snd μ).const_mul ((K : ℝ)^2)).mono' hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradient f w.1) w.2) 2
    rw [sq_abs, mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (q10 hf _) 2) (sq_nonneg _))
  have hrotate (t : ℝ) : (∫ w, q5 f t w ^ 2 ∂μ.prod μ) =
      ∫ w : E × E, (inner ℝ (gradient f w.1) w.2)^2 ∂μ.prod μ := by
    have hp := q11 hc t
    have hmeas := hkernel.aestronglyMeasurable
    rw [← hp.map_eq] at hmeas
    simpa only [q5, ← inner_gradient_left] using
      (integral_map hp.measurable.aemeasurable hmeas).symm.trans
        (by rw [hp.map_eq])
  have hcovInt :
      (∫ w : E × E, (inner ℝ (gradient f w.1) w.2)^2 ∂μ.prod μ) ≤
        ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
    rw [integral_prod _ hkernel]
    have hi : Integrable (fun x => ‖gradient f x‖ ^ 2) μ := by
      refine (integrable_const ((K : ℝ)^2)).mono'
        ((q6 f).norm.pow_const 2).aestronglyMeasurable ?_
      refine ae_of_all _ fun x => ?_
      change |‖gradient f x‖ ^ 2| ≤ (K : ℝ)^2
      rw [abs_of_nonneg (sq_nonneg ‖gradient f x‖)]
      exact pow_le_pow_left₀ (norm_nonneg _) (q10 hf x) 2
    apply integral_mono_ae hkernel.integral_prod_left hi
    refine ae_of_all _ fun x => ?_
    change (∫ y, (inner ℝ (gradient f x) y)^2 ∂μ) ≤ ‖gradient f x‖ ^ 2
    rw [← show covarianceBilin μ (gradient f x) (gradient f x) =
      ∫ y, (inner ℝ (gradient f x) y)^2 ∂μ from by
        rw [covarianceBilin_apply (IsGaussian.memLp_id μ 2 (by simp))]
        simp [hc, sq] ]
    exact hCov _
  rw [integral_const_mul, ← integral_prod_symm _ hsq, integral_prod _ hsq] at hpath
  simp_rw [hrotate, integral_const, hη] at hpath
  rw [hv] at hpath
  have hnonneg : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  exact le_trans (by linarith) (hpath.trans (by
    simpa [sq, mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcovInt hL) hL))
/-- A scalar function constant on the fibres of the radius has a Borel representative
when its pullback is almost everywhere measurable. -/
private theorem q18
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {r : X → ℝ} (hr : Continuous r) (b : ℝ → ℝ)
    (hb : AEMeasurable (b ∘ r) μ) :
    ∃ a : ℝ → ℝ, Measurable a ∧ b ∘ r =ᵐ[μ] a ∘ r := by
  let g := hb.mk (b ∘ r)
  have hg : Measurable g := hb.measurable_mk
  have hn : μ {x : X | (b ∘ r) x ≠ g x} = 0 := ae_iff.mp hb.ae_eq_mk
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null hn
  let S := Nᶜ
  have hS : MeasurableSet S := hNmeas.compl
  have hSae : ∀ᵐ x ∂μ, x ∈ S := compl_mem_ae_iff.2 hNnull
  have hSsub {x : X} (hx : x ∈ S) : (b ∘ r) x = g x :=
    not_not.mp fun h => hx (hNsub h)
  let rs : S → ℝ := fun x => r x.val
  let gs : S → ℝ := fun x => g x.val
  have hadd : Measurable[MeasurableSpace.comap rs inferInstance] gs := by
    intro U hU
    let A := S ∩ g ⁻¹' U
    let B := S ∩ (g ⁻¹' U)ᶜ
    have hA : MeasurableSet A := hS.inter (hg hU)
    have hB : MeasurableSet B := hS.inter (hg hU).compl
    have hdis : Disjoint (r '' A) (r '' B) := by
      refine Set.disjoint_left.mpr ?_
      rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
      have h1 : b (r x) = g x := hSsub hx.1
      have h2 : b (r x') = g x' := hSsub hx'.1
      apply hx'.2
      change g x' ∈ U
      have hgxx : g x' = g x := by
        rw [← h2, ← h1]
        exact congrArg b hxx'
      rw [hgxx]
      exact hx.2
    obtain ⟨V, hAV, hBV, hV⟩ :=
      (hA.analyticSet.image_of_continuous hr).measurablySeparable
        (hB.analyticSet.image_of_continuous hr) hdis
    refine ⟨V, hV, ?_⟩
    ext x
    constructor
    · intro hx
      by_contra hx'
      exact Set.disjoint_left.mp hBV (mem_image_of_mem r ⟨x.property, hx'⟩) hx
    · intro hx
      exact hAV (mem_image_of_mem r ⟨x.property, hx⟩)
  obtain ⟨a, ha, hfac⟩ := hadd.exists_eq_measurable_comp
  refine ⟨a, ha, ?_⟩
  filter_upwards [hSae] with x hx
  exact (hSsub hx).trans (congrFun hfac ⟨x, hx⟩)

private noncomputable def q19 (x : E) : ℝ := ‖x‖ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem q20 : Continuous (q19 : E → ℝ) := continuous_norm.pow 2

private theorem q21 {μ : Measure E} (h : ℝ → ℝ)
    (hh : AEMeasurable (fun x : E => h ‖x‖ • x) μ) :
    ∃ a : ℝ → ℝ, Measurable a ∧
      (fun x : E => h ‖x‖ • x) =ᵐ[μ] fun x => a (q19 x) • x := by
  let b : ℝ → ℝ := fun t => if t = 0 then 0 else h (Real.sqrt t)
  have hbe : b ∘ q19 = fun x : E => inner ℝ (h ‖x‖ • x) x / q19 x := by
    funext x
    simp only [Function.comp_apply, b, q19, Real.sqrt_sq_eq_abs, abs_norm,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    split_ifs with hx
    · rw [hx, div_zero]
    · exact (mul_div_cancel_right₀ _ hx).symm
  have hb : AEMeasurable (b ∘ q19) μ := by
    rw [hbe]
    exact (hh.inner aemeasurable_id).div q20.measurable.aemeasurable
  obtain ⟨a, ha, he⟩ := q18 q20 b hb
  refine ⟨a, ha, ?_⟩
  filter_upwards [he] with x hx
  change b (q19 x) = a (q19 x) at hx
  rw [← hx]
  by_cases hzero : x = 0
  · simp [hzero]
  · have hz : q19 x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hzero)
    have hbval : b (q19 x) = h ‖x‖ := by
      change (if q19 x = 0 then 0 else h (Real.sqrt (q19 x))) = h ‖x‖
      rw [if_neg hz]
      simp [q19]
    rw [hbval]

private noncomputable def q22 (μ : Measure E) : Measure ℝ :=
  (μ.withDensity fun x : E => ‖x‖ₑ ^ 2).map q19

private theorem q23 {μ : Measure E} {a : ℝ → ℝ} (ha : Measurable a) :
    eLpNorm (fun x : E => a (q19 x) • x) 2 μ = eLpNorm a 2 (q22 μ) := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  have hm : Measurable (fun x : E => ‖a (q19 x)‖ₑ ^ 2) :=
    (ha.comp q20.measurable).enorm.pow_const _
  rw [q22, lintegral_map (by fun_prop) q20.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  congr 1
  apply lintegral_congr
  intro x
  simp [enorm_smul, mul_pow, mul_comm]

private theorem q24 {μ : Measure E} [IsGaussian μ] {a : ℝ → ℝ} (ha : Measurable a)
    (hLp : MemLp (fun x : E => a (q19 x) • x) 2 μ)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ b : ℝ → ℝ, Continuous b ∧ HasCompactSupport b ∧
      eLpNorm (fun x : E => a (q19 x) • x - b (q19 x) • x) 2 μ ≤ δ := by
  have hmem : MemLp a 2 (q22 μ) := by
    refine ⟨ha.aestronglyMeasurable, ?_⟩
    rw [← q23 ha]
    exact hLp.eLpNorm_lt_top
  have : IsFiniteMeasure (q22 μ) := by
    have h := (IsGaussian.memLp_id μ 2 (by simp)).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)] at h
    simp only [id_eq, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    have : IsFiniteMeasure (μ.withDensity fun x : E => ‖x‖ₑ ^ 2) :=
      isFiniteMeasure_withDensity h.ne
    unfold q22
    infer_instance
  obtain ⟨b, hbc, hb, hbcont, _⟩ := hmem.exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) hδ
  refine ⟨b, hbcont, hbc, ?_⟩
  simp_rw [← sub_smul]
  exact (q23 (ha.sub hbcont.measurable)).trans_le hb

private noncomputable def q25 (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in 0..r, b t)

private theorem q26 {b : ℝ → ℝ} (hb : Continuous b) (r : ℝ) :
    HasDerivAt (q25 b) ((1 / 2 : ℝ) * b r) r := by
  have hint : IntervalIntegrable b volume 0 r := hb.intervalIntegrable _ _
  have := intervalIntegral.integral_hasDerivAt_right hint hb.aestronglyMeasurable.stronglyMeasurableAtFilter
    hb.continuousAt
  exact this.const_mul _

omit [MeasurableSpace E] [BorelSpace E] in
private theorem q27 {b : ℝ → ℝ} (hb : Continuous b) (x : E) :
    HasGradientAt (q25 b ∘ q19) (b (q19 x) • x) x := by
  change HasFDerivAt (q25 b ∘ q19)
    ((InnerProductSpace.toDual ℝ E) (b (q19 x) • x)) x
  have hq := (q26 hb (q19 x)).hasFDerivAt
  have hr : HasFDerivAt (q19 : E → ℝ) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd : ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 / 2) * b (q19 x))).comp (2 • innerSL ℝ x)
      = (InnerProductSpace.toDual ℝ E) (b (q19 x) • x) := by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  rw [← hd]
  exact hq.comp x hr

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem q28 {μ : Measure E} {ν : Measure ℝ} {r : E → ℝ}
    (hr : MeasurePreserving r μ ν) (u : Lp ℝ 2 μ) :
    ∃ q : Lp ℝ 2 ν, ∀ z : Lp ℝ 2 ν,
      ‖u - Lp.compMeasurePreserving r hr q‖ ≤ ‖u - Lp.compMeasurePreserving r hr z‖ := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let lift : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ r hr
  let Z : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.range lift.toLinearMap
  have hZ : IsComplete (Z : Set (Lp ℝ 2 μ)) := lift.isometry.isUniformInducing.isComplete_range
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show (Z : Set (Lp ℝ 2 μ)).Nonempty from ⟨0, Z.zero_mem⟩) hZ Z.convex u
  obtain ⟨q, hq⟩ : ∃ q : Lp ℝ 2 ν, lift q = p := hp
  refine ⟨q, fun z => ?_⟩
  change ‖u - lift q‖ ≤ ‖u - lift z‖
  rw [hq, hmin]
  let g : Z → ℝ := fun w => ‖u - (w : Lp ℝ 2 μ)‖
  let zz : Z := ⟨lift z, ⟨z, rfl⟩⟩
  have hb : BddBelow (Set.range g) := ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  exact ciInf_le (f := g) hb zz

private theorem q29 {b : ℝ → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) :
    ∃ K : ℝ≥0, LipschitzWith K (q25 b ∘ (q19 : E → ℝ)) := by
  have hcompact := (hc.mul_left (f := fun r : ℝ => Real.sqrt r)).isCompact_range
    (Real.continuous_sqrt.mul hb)
  obtain ⟨M, hM⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨⟨max M 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (q27 hb x).differentiableAt) (fun x => ?_)⟩
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (q25 b ∘ (q19 : E → ℝ)) x‖ ≤ max M 0
  rw [(q27 hb x).hasFDerivAt.fderiv]
  have hle := hM _ (mem_range_self (q19 x))
  simpa [q19, Real.sqrt_sq_eq_abs, abs_mul, abs_norm, mul_comm, norm_smul] using
    hle.trans (le_max_left M 0)

private theorem q30 {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → G} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hg] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem q31 {f : E → ℝ} {μ : Measure E} [IsGaussian μ]
    {ε : ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfield : AEMeasurable (fun x : E => h ‖x‖ • x) μ)
    (herr : eLpNorm (fun x : E => gradient f x - h ‖x‖ • x) 2 μ ≤ ENNReal.ofReal ε) :
    ∃ a : ℝ → ℝ, Measurable a ∧ MemLp (fun x : E => a (q19 x) • x) 2 μ ∧
      eLpNorm (fun x : E => gradient f x - a (q19 x) • x) 2 μ ≤ ENNReal.ofReal ε := by
  obtain ⟨a, ha, hva⟩ := q21 h hfield
  have hg : MemLp (gradient f) 2 μ :=
    (memLp_const (K : ℝ)).mono' (q6 f).aestronglyMeasurable
      (ae_of_all μ fun x => q10 hf x)
  have he : MemLp (fun x : E => gradient f x - h ‖x‖ • x) 2 μ :=
    ⟨((q6 f).aemeasurable.sub hfield).aestronglyMeasurable,
      herr.trans_lt ENNReal.ofReal_lt_top⟩
  have hv : MemLp (fun x : E => h ‖x‖ • x) 2 μ := by
    convert hg.sub he using 1
    ext x
    exact (sub_sub_cancel _ _).symm
  refine ⟨a, ha, (memLp_congr_ae hva).1 hv, ?_⟩
  calc
    _ = eLpNorm (fun x : E => gradient f x - h ‖x‖ • x) 2 μ :=
      eLpNorm_congr_ae (hva.mono fun x hx => by
        change h ‖x‖ • x = a (q19 x) • x at hx
        simp only [← hx])
    _ ≤ _ := herr

set_option maxHeartbeats 700000 in
private theorem q32 {μ : Measure E} [IsGaussian μ] {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : ∫ x, x ∂μ = 0)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x)
    (hCov : ∀ u : E, covarianceBilin μ u u ≤ ‖u‖ ^ 2)
    {h : ℝ → ℝ} (hh : AEMeasurable (fun x : E => h ‖x‖ • x) μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (he : eLpNorm (fun x : E => gradient f x - h ‖x‖ • x) 2 μ ≤ ENNReal.ofReal ε) :
    ∃ q : ℝ → ℝ, AEMeasurable (fun x : E => q ‖x‖) μ ∧
      eLpNorm (fun x => f x - q ‖x‖) 2 μ ≤ ENNReal.ofReal ((Real.pi / 2) * ε) := by
  classical
  let L := Real.pi / 2
  have hL : 0 < L := by positivity
  let ν : Measure ℝ := μ.map (q19 : E → ℝ)
  have hmp : MeasurePreserving (q19 : E → ℝ) μ ν := ⟨q20.measurable, rfl⟩
  let fl := (q13 (μ := μ) hf).toLp f
  obtain ⟨q, hclosest⟩ := q28 hmp fl
  let p : Lp ℝ 2 μ := Lp.compMeasurePreserving q19 hmp q
  obtain ⟨a, ha, haLp, haErr⟩ := q31 hf hh he
  have hbest : ‖fl - p‖ ≤ L * ε := by
    apply le_of_forall_pos_le_add
    intro η hη
    let δ := η / L
    have hδ : 0 < δ := div_pos hη hL
    obtain ⟨b, hb, hbcomp, hbErr⟩ := q24 ha haLp
      ((ENNReal.ofReal_pos.mpr hδ).ne')
    let B : E → ℝ := q25 b ∘ q19
    let F : E → ℝ := f - B
    obtain ⟨Kb, hBL⟩ := q29 (E := E) hb hbcomp
    have hFL : LipschitzWith (K + Kb) F := hf.sub hBL
    have hFd : ∀ᵐ x ∂μ, DifferentiableAt ℝ F x := hd.mono fun x hx =>
      hx.sub (q27 hb x).differentiableAt
    have hGrad : (gradient F) =ᵐ[μ] fun x => gradient f x - b (q19 x) • x :=
      hd.mono fun x hx => by
        have hFD := hx.hasFDerivAt.sub (q27 hb x).hasFDerivAt
        apply HasGradientAt.gradient
        rw [hasGradientAt_iff_hasFDerivAt, map_sub, toDual_gradient]
        exact hFD
    have hg : MemLp (gradient F) 2 μ :=
      (memLp_const ((K + Kb : ℝ≥0) : ℝ)).mono'
        (q6 F).aestronglyMeasurable
        (ae_of_all μ fun x => q10 hFL x)
    have hgErr : eLpNorm (gradient F) 2 μ ≤ ENNReal.ofReal (ε + δ) := by
      rw [eLpNorm_congr_ae hGrad]
      have hAdd : (fun x : E => gradient f x - b (q19 x) • x) =
          (fun x : E => gradient f x - a (q19 x) • x) +
            (fun x : E => a (q19 x) • x - b (q19 x) • x) := by
        funext x
        simp only [Pi.add_apply]
        abel
      rw [hAdd, ENNReal.ofReal_add hε hδ.le]
      have hm1 : Measurable (fun x : E => gradient f x - a (q19 x) • x) :=
        (q6 f).sub ((ha.comp q20.measurable).smul measurable_id)
      have hm2 : Measurable (fun x : E => a (q19 x) • x - b (q19 x) • x) :=
        ((ha.comp q20.measurable).smul measurable_id).sub
          ((hb.measurable.comp q20.measurable).smul measurable_id)
      exact (eLpNorm_add_le hm1.aestronglyMeasurable hm2.aestronglyMeasurable
        (by norm_num)).trans (add_le_add haErr hbErr)
    have hgNorm : ‖hg.toLp _‖ ≤ ε + δ := by
      rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (add_nonneg hε hδ.le)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hgErr
    let m : ℝ := ∫ x, F x ∂μ
    let P : ℝ → ℝ := fun r => q25 b r + m
    have hPc : Continuous P := (fun r => q26 hb r |>.continuousAt)
      |> continuous_iff_continuousAt.mpr |>.add continuous_const
    have hB := q13 (μ := μ) hBL
    have hPcomp : MemLp (P ∘ q19) 2 μ := hB.add (memLp_const m)
    have hP : MemLp P 2 ν :=
      (memLp_map_measure_iff hPc.aestronglyMeasurable hmp.measurable.aemeasurable).2 hPcomp
    let r : Lp ℝ 2 μ := Lp.compMeasurePreserving q19 hmp (hP.toLp P)
    have hdist : ‖fl - r‖ ≤ L * (ε + δ) := by
      have heq : fl - r = ((q13 (μ := μ) hFL).sub (memLp_const m)).toLp
          (fun x => F x - m) := by
        change fl - Lp.compMeasurePreserving q19 hmp (hP.toLp P) = _
        rw [Lp.toLp_compMeasurePreserving, ← MemLp.toLp_sub]
        apply MemLp.toLp_congr
        exact ae_of_all _ fun x => by simp only [F, P, B, Pi.sub_apply, comp_apply]; ring
      have hpoin := q17 hFL hc hFd hCov
      apply le_of_sq_le_sq _ (by positivity)
      rw [heq, q30, mul_pow]
      rw [← q30 hg] at hpoin
      simp only [Real.norm_eq_abs, sq_abs]
      exact hpoin.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hgNorm 2) (sq_nonneg L))
    have hδL : L * δ = η := by rw [mul_comm]; exact div_mul_cancel₀ η hL.ne'
    rw [mul_add, hδL] at hdist
    exact (hclosest (hP.toLp P)).trans hdist
  let Q : ℝ → ℝ := fun t => q (t ^ 2)
  have hpq : p =ᵐ[μ] fun x => Q ‖x‖ := Lp.coeFn_compMeasurePreserving q hmp
  have hQ : AEMeasurable (fun x : E => Q ‖x‖) μ :=
    (Lp.aestronglyMeasurable p).aemeasurable.congr hpq
  have hEq : ((fl - p : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x => f x - Q ‖x‖ := by
    filter_upwards [Lp.coeFn_sub fl p, MemLp.coeFn_toLp (q13 (μ := μ) hf), hpq]
      with x h1 h2 h3
    exact h1.trans (by rw [Pi.sub_apply, h2, h3])
  refine ⟨Q, hQ, ?_⟩
  rw [← eLpNorm_congr_ae hEq]
  simpa only [Lp.norm_def] using (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top (fl - p))
    (mul_nonneg hL.le hε)).2 hbest

end RadialGaussian

open RadialGaussian

theorem OMA.solution : type_of% @OMA.S_mo_294956.main := by
  refine ⟨Real.pi / 2, by positivity, ?_⟩
  intro n μ hGaussian hCenter hCov f h ε hε hf hd hh he
  letI : IsGaussian μ := hGaussian
  exact q32 hf hCenter hd hCov hh hε he
