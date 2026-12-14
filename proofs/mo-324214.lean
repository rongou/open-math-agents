import OMAStatements.S_mo_324214

/-!
We prove the extension assertion for the test class in the statement.
For the multiplier assertion we use complex ℓ¹. We show directly that the
Fourier sign estimate fails there, then prove the half-line bound at order
1/4 and exponent 2 for every complex Banach space.
-/

open OMA.S_mo_324214 MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap

universe u

-- The top regularity index in HasTopDerivatives is analytic.
private theorem test_vanishes {n : ℕ} (hn : 0 < n) {φ : Space n → ℝ}
    (hφ : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK : IsCompact (tsupport φ) := hc
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hK.ne_univ
  exact (hφ.analyticOnNhd (s := Set.univ)).eq_of_eventuallyEq
    (g := fun _ => 0) analyticOnNhd_const (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem continuous_cost_zero {n : ℕ} (hn : 0 < n) (m : ℕ) (p : ℝ≥0∞)
    {F : Space n → ℝ} (hF : Continuous F) : homogeneousSeminorm m p F = 0 := by
  have h : HasTopDerivatives (m := m) p F 0 := by
    refine ⟨hF, fun i => ⟨MemLp.zero, ?_⟩⟩
    intro φ hs hc
    rw [test_vanishes hn hs hc, iteratedFDeriv_zero]
    simp
  apply le_bot_iff.mp
  unfold homogeneousSeminorm
  refine iInf_le_of_le 0 (iInf_le_of_le h ?_)
  simp

-- Continuous functions have zero cost. The finite-cost traces form the range
-- of restriction, which admits an algebraic linear section.
private theorem extension_proof : UniformExtension := by
  intro n m hn _ p _ _ _
  refine ⟨1, one_pos, ?_⟩
  intro E
  let R : C(Space n, ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun F x => F x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  obtain ⟨S, hS⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  refine ⟨R.range, ?_, ContinuousMap.coeFnLinearMap ℝ ∘ₗ S, ?_⟩
  · intro f
    unfold traceSeminorm
    simp only [iInf_lt_iff]
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨F, fun _ => rfl, by rw [continuous_cost_zero hn m _ F.continuous]; simp⟩
    · rintro ⟨F, hF, hfin⟩
      unfold homogeneousSeminorm at hfin
      simp only [iInf_lt_iff] at hfin
      obtain ⟨D, hD, _⟩ := hfin
      exact ⟨⟨F, hD.1⟩, funext hF⟩
  · intro f
    constructor
    · intro x
      exact congrArg (fun v : R.range => v.val x) (LinearMap.congr_fun hS f)
    · exact (continuous_cost_zero hn m (ENNReal.ofReal p) (S f).continuous).le.trans bot_le

open Filter Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private def signedFreq (f : 𝓢(ℝ, X)) (ξ : ℝ) := (Real.sign ξ : ℂ) • (𝓕 f) ξ
private def signOp (f : 𝓢(ℝ, X)) := 𝓕⁻ (signedFreq f)

omit [CompleteSpace X] in
private theorem signed_integrable (f : 𝓢(ℝ, X)) : Integrable (signedFreq f) := by
  have hs : Measurable (fun x : ℝ => (Real.sign x : ℂ)) := by
    apply Complex.continuous_ofReal.measurable.comp (f := Real.sign)
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  refine (𝓕 f).integrable.mono (hs.aestronglyMeasurable.smul
    (𝓕 f).continuous.aestronglyMeasurable) ?_
  filter_upwards with x
  unfold signedFreq
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

omit [CompleteSpace X] in
private theorem ft_cont {f : ℝ → X} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

omit [CompleteSpace X] in
private theorem sign_cont (f : 𝓢(ℝ, X)) : Continuous (signOp f) := by
  unfold signOp
  simp_rw [show 𝓕⁻ (signedFreq f) = fun x => 𝓕 (signedFreq f) (-x) from
    funext (Real.fourierInv_eq_fourier_neg _)]
  exact (ft_cont (signed_integrable f)).comp continuous_neg

-- An integrable inverse transform would give a continuous representative
-- of the signed spectrum, contradicting its two limits at the origin.
private theorem sign_not_L1 (f : 𝓢(ℝ, ℂ)) (hf : (𝓕 f) 0 ≠ 0) :
    ¬ Integrable (signOp f) := by
  intro h
  have hi : Integrable (𝓕 (signedFreq f)) := by
    have he : 𝓕 (signedFreq f) = fun x => signOp f (-x) := by
      ext x
      simp [signOp, Real.fourierInv_eq_fourier_neg]
    rw [he]
    exact h.comp_neg
  have heq (x : ℝ) (hx : x ≠ 0) : 𝓕 (signOp f) x = signedFreq f x := by
    apply (signed_integrable f).fourier_fourierInv_eq hi
    rcases hx.lt_or_gt with hn | hp
    · apply (𝓕 f).continuous.continuousAt.neg.congr
      filter_upwards [gt_mem_nhds hn] with y hy
      simp [signedFreq, Real.sign_of_neg (show y < 0 from hy)]
    · apply (𝓕 f).continuous.continuousAt.congr
      filter_upwards [lt_mem_nhds hp] with y hy
      simp [signedFreq, Real.sign_of_pos (show 0 < y from hy)]
  have hpos : 𝓕 (signOp f) 0 = (𝓕 f) 0 := by
    apply tendsto_nhds_unique ((ft_cont h).continuousWithinAt (s := Set.Ioi 0) (x := 0))
    apply ((𝓕 f).continuous.continuousWithinAt (s := Set.Ioi 0) (x := 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    simp [heq y hy'.ne', signedFreq, Real.sign_of_pos hy']
  have hneg : 𝓕 (signOp f) 0 = -(𝓕 f) 0 := by
    apply tendsto_nhds_unique ((ft_cont h).continuousWithinAt (s := Set.Iio 0) (x := 0))
    apply ((𝓕 f).continuous.neg.continuousWithinAt (s := Set.Iio 0) (x := 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y < 0 := hy
    simp [heq y hy'.ne, signedFreq, Real.sign_of_neg hy']
  exact hf (by linear_combination (hneg - hpos) / 2)

open scoped RealInnerProductSpace FourierTransform

private theorem map_ft (L : X →L[ℂ] ℂ) {g : ℝ → X} (hg : Integrable g) (x : ℝ) :
    L (𝓕 g x) = 𝓕 (fun t => L (g t)) x := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff x).mpr hg)]
  simp [Circle.smul_def]

private theorem map_sign (L : X →L[ℂ] ℂ) (f : 𝓢(ℝ, X)) (g : 𝓢(ℝ, ℂ))
    (h : ∀ x, L (f x) = g x) (x : ℝ) : L (signOp f x) = signOp g x := by
  unfold signOp
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    map_ft L (signed_integrable f)]
  have e : (fun t => L (signedFreq f t)) = signedFreq g := by
    funext t
    simp only [signedFreq, map_smul, SchwartzMap.fourier_coe, map_ft L f.integrable, h]
  rw [e]

private theorem sign_translate (f : 𝓢(ℝ, ℂ)) (a x : ℝ) :
    signOp (f.compSubConstCLM ℂ a) x = signOp f (x - a) := by
  have h (t : ℝ) : (𝓕 (f.compSubConstCLM ℂ a)) t =
      Real.fourierChar (⟪-a, t⟫) • (𝓕 f) t := by
    change 𝓕 (fun v : ℝ => f (v - a)) t = _
    simp only [sub_eq_add_neg]
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ ℝ) (⇑f) (-a)) t
  rw [signOp, signOp, Real.fourierInv_eq, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with t
  rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp only [signedFreq, h, inner_neg_left, real_inner_comm a t, Circle.smul_def,
    Circle.coe_mul, smul_eq_mul]
  ring

private abbrev Seq1 := lp (fun _ : ULift.{u} ℕ => ℂ) 1

private def indices (N : ℕ) : Finset (ULift.{u} ℕ) :=
  (Finset.range N).image ULift.up

-- Put N disjoint translates into distinct coordinates. On the output side
-- the ℓ¹ norm adds their absolute values. Integration over [-4N,4N] counts
-- the mass of the scalar transform on [-N,N] at least N times.
private def pack (f : 𝓢(ℝ, ℂ)) (N : ℕ) : 𝓢(ℝ, Seq1.{u}) :=
  ∑ i ∈ indices N, (f.compSubConstCLM ℂ (3 * i.down : ℝ)).postcompCLM
    (lp.singleContinuousLinearMap ℂ (fun _ => ℂ) 1 i)

private theorem pack_eval (f : 𝓢(ℝ, ℂ)) (N : ℕ) (x : ℝ) :
    pack.{u} f N x = ∑ i ∈ indices N,
      lp.single 1 i (f (x - 3 * i.down)) := by
  simp [pack, sum_apply]

private theorem index_bound {N : ℕ} {i : ULift.{u} ℕ} (hi : i ∈ indices N) :
    (i.down : ℝ) < N := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  exact_mod_cast Finset.mem_range.mp hk

private theorem pack_input (f : 𝓢(ℝ, ℂ)) (h : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∀ x, f x ≠ 0 → |x| < 1) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖pack.{u} f N x‖ ≤ ‖(Set.Icc (-(4 * N : ℝ)) (4 * N)).indicator (fun _ => (1 : ℝ)) x‖ := by
  rw [pack_eval]
  by_cases ha : ∃ i ∈ indices.{u} N, f (x - 3 * i.down) ≠ 0
  · obtain ⟨i, hi, hi'⟩ := ha
    obtain ⟨hl, hr⟩ := abs_lt.mp (hs _ hi')
    have hiN := index_bound hi
    have hx : x ∈ Set.Icc (-(4 * N : ℝ)) (4 * N) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.down]
    rw [Set.indicator_of_mem hx, norm_one, Finset.sum_eq_single_of_mem i hi]
    · rw [lp.norm_single zero_lt_one]
      exact h _
    · intro j _ hji
      suffices f (x - 3 * j.down) = 0 by rw [this, lp.single_zero]
      by_contra hj
      obtain ⟨hjl, hjr⟩ := abs_lt.mp (hs _ hj)
      have hne : j.down ≠ i.down := fun e => hji (by cases i; cases j; simp_all)
      rcases hne.lt_or_gt with he | he
      · have : (j.down : ℝ) + 1 ≤ i.down := by exact_mod_cast he
        linarith
      · have : (i.down : ℝ) + 1 ≤ j.down := by exact_mod_cast he
        linarith
  · push Not at ha
    rw [Finset.sum_eq_zero fun i hi => by rw [ha i hi, lp.single_zero], norm_zero]
    exact norm_nonneg _

private theorem pack_output (f : 𝓢(ℝ, ℂ)) (N : ℕ) (x : ℝ) :
    ∑ i ∈ indices.{u} N, ‖signOp f (x - 3 * i.down)‖ ≤ ‖signOp (pack.{u} f N) x‖ := by
  have hc (i : ULift.{u} ℕ) (hi : i ∈ indices N) :
      signOp (pack.{u} f N) x i = signOp f (x - 3 * i.down) := by
    let L := lp.evalCLM ℂ (fun _ : ULift.{u} ℕ => ℂ) 1 i
    rw [← sign_translate]
    apply map_sign L
    intro y
    erw [pack_eval, map_sum, Finset.sum_eq_single_of_mem i hi]
    · exact lp.single_apply_self (E := fun _ => ℂ) 1 i _
    · intro j _ hji
      exact lp.single_apply_ne (E := fun _ => ℂ) 1 j _ (Ne.symm hji)
  refine le_trans (Finset.sum_congr rfl (fun i hi => congrArg norm (hc i hi).symm)).le ?_
  simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by simp)
    (signOp (pack.{u} f N) x) (indices N)

omit [NormedSpace ℂ X] [CompleteSpace X] in
private theorem upper_L1 (C : ℝ≥0) (g : ℝ → X) (hgc : Continuous g)
    (s : Set ℝ) (hs : MeasurableSet s) (hf : volume s ≠ ∞)
    (h : eLpNorm g 2 volume ≤ (C : ℝ≥0∞) *
      eLpNorm (s.indicator fun _ => (1 : ℝ)) 2 volume) :
    ∫ x in s, ‖g x‖ ≤ (C : ℝ) * (volume s).toReal := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hf.lt_top⟩
  have hm : AEStronglyMeasurable g (volume.restrict s) := hgc.aestronglyMeasurable
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm]
  rw [eLpNorm_indicator_const hs (by norm_num) (by norm_num), enorm_one, one_mul] at h
  have hu := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hm).trans (mul_le_mul_of_nonneg_right
      ((eLpNorm_mono_measure g (Measure.restrict_le_self (s := s))).trans h) (bot_le))
  rw [Measure.restrict_apply_univ, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
    (by positivity) (by norm_num)] at hu
  norm_num at hu
  simpa using ENNReal.toReal_mono (by finiteness) hu

private theorem shift_lower (g : ℝ → ℂ) (hg : Continuous g) {N : ℕ}
    {i : ULift.{u} ℕ} (hi : i ∈ indices N) :
    ∫ x in Set.Icc (-(N : ℝ)) N, ‖g x‖ ≤
      ∫ x in Set.Icc (-(4 * N : ℝ)) (4 * N), ‖g (x - 3 * i.down)‖ := by
  have hn := index_bound hi
  have hi0 := Nat.cast_nonneg (α := ℝ) i.down
  have he : -(4 * N : ℝ) ≤ 4 * N := by linarith
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le he, intervalIntegral.integral_comp_sub_right
      (fun x => ‖g x‖), intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_mono_set
  · exact hg.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · exact ae_of_all _ (fun x => norm_nonneg _)
  · exact Eventually.of_forall (Set.Ioc_subset_Ioc (by linarith) (by linarith))

private theorem lower_L1 (f : 𝓢(ℝ, ℂ)) (N : ℕ) :
    (N : ℝ) * (∫ x in Set.Icc (-(N : ℝ)) N, ‖signOp f x‖) ≤
      ∫ x in Set.Icc (-(4 * N : ℝ)) (4 * N), ‖signOp (pack.{u} f N) x‖ := by
  let S := Set.Icc (-(4 * N : ℝ)) (4 * N)
  have hc (i : ULift.{u} ℕ) (_ : i ∈ indices N) :
      IntegrableOn (fun x => ‖signOp f (x - 3 * i.down)‖) S := by
    exact ((sign_cont f).comp (continuous_id.sub continuous_const)).norm.integrableOn_Icc
  have hl := Finset.sum_le_sum (s := indices.{u} N)
    (fun i hi => shift_lower (signOp f) (sign_cont f) hi)
  have hcard : (indices.{u} N).card = N := by
    rw [indices, Finset.card_image_of_injective _ ULift.up_injective, Finset.card_range]
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← integral_finsetSum _ hc] at hl
  exact hl.trans (integral_mono (integrable_finsetSum _ hc)
    (sign_cont (pack.{u} f N)).norm.integrableOn_Icc (pack_output f N))

private theorem not_umd : ¬ HasUMD Seq1.{u} := by
  rintro ⟨C, _, hC⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let f : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM
    Complex.ofRealCLM
  have hf (x : ℝ) : f x = (b x : ℂ) := rfl
  have hb : 0 < ∫ x, b x := by
    apply integral_pos_of_integrable_nonneg_nonzero b.continuous
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) b.nonneg' (x := 0)
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    norm_num
  have hzero : (𝓕 f) 0 ≠ 0 := by
    simp [SchwartzMap.fourier_coe, Real.fourier_eq, hf, integral_complex_ofReal, hb.ne']
  have h1 (x : ℝ) : ‖f x‖ ≤ 1 := by
    simpa [hf, Real.norm_eq_abs, abs_of_nonneg b.nonneg] using (b.le_one (x := x))
  have hs (x : ℝ) (hx : f x ≠ 0) : |x| < 1 := by
    contrapose! hx
    rw [hf, b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hx), Complex.ofReal_zero]
  apply sign_not_L1 f hzero
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply (aecover_Icc (tendsto_neg_atTop_atBot.comp ht) ht).integrable_of_integral_norm_bounded
    (8 * C) (fun _ => (sign_cont f).integrableOn_Icc)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have huv := upper_L1 C (signOp (pack.{u} f N)) (sign_cont _)
    (Set.Icc (-(4 * N : ℝ)) (4 * N)) measurableSet_Icc measure_Icc_lt_top.ne
    ((hC (pack.{u} f N)).trans (mul_le_mul_of_nonneg_left
      (eLpNorm_mono (pack_input.{u} f h1 hs hN)) bot_le))
  have hineq := (lower_L1.{u} f N).trans huv
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hineq
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by exact_mod_cast hN)
  exact hineq.trans_eq (by ring)

open Real

/-! Gaussian integral representations of the Bessel operators.

The substitution t = r z in changeK separates the kernel into two Gaussian
factors. For q = 1/4 we integrate against the function itself. For q = -1/4
we integrate against first differences to cancel the singularity at zero.
The constants cN and cP normalize the corresponding Fourier symbols.
-/

private def W (x : ℝ) := Real.exp (-π * x ^ 2)
private def A (a x : ℝ) := |x| ^ a * W x

private theorem Wpos (x : ℝ) : 0 < W x := exp_pos _
private theorem Wle (x : ℝ) : W x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) (sq_nonneg _))
private theorem Ann (a x : ℝ) : 0 ≤ A a x :=
  mul_nonneg (rpow_nonneg (abs_nonneg _) _) (Wpos _).le

private theorem Ai {a : ℝ} (ha : -1 < a) : Integrable (A a) := by
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have hp : IntegrableOn (A a) (Set.Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_sq pi_pos ha).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [A, W, abs_of_pos (show 0 < x from hx)]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  unfold A W at hp
  simpa [Function.comp_def, A, W] using hp

private theorem Wi : Integrable W := integrable_exp_neg_mul_sq pi_pos
private theorem Wint : ∫ x, W x = 1 := by
  simpa [W, pi_ne_zero] using integral_gaussian π

private def K (q t : ℝ) := ∫ z, A (-q) z * W (t/z) * |t| ^ (q-1)
private def mass (q : ℝ) := ∫ z, A (-q) z

private theorem Km (q : ℝ) : Measurable (K q) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ =>
      A (-q) p.2 * W (p.1 / p.2) * |p.1| ^ (q-1)) := by
    apply Measurable.stronglyMeasurable
    unfold A W
    fun_prop
  exact h.integral_prod_right'.measurable

private theorem Knn (q x : ℝ) : 0 ≤ K q x :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg (Ann _ _) (Wpos _).le)
    (rpow_nonneg (abs_nonneg _) _)

private theorem Kle {q : ℝ} (hq : q < 1) (t : ℝ) :
    K q t ≤ mass q * |t| ^ (q-1) := by
  unfold K mass
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (abs_nonneg _) _)
  have h := Ai (show -1 < -q by linarith)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (Ann _ _) (Wpos _).le)
    h (ae_of_all _ fun _ => mul_le_of_le_one_right (Ann _ _) (Wle _))

private theorem Wft (v : ℝ) :
    (∫ z : ℝ, W z • (Real.fourierChar (-(z*v)) : ℂ)) = (W v : ℂ) := by
  have he := congrFun (fourier_gaussian_pi (b := 1) (by simp)) v
  rw [Real.fourier_real_eq] at he
  simpa [W, Complex.ofReal_exp, Circle.smul_def, Complex.real_smul, mul_comm] using he

private def B (q z t : ℝ) := A (-q) z * W (t/z) * |t| ^ (q-1)

private theorem Bscale (q z t : ℝ) (hz : z ≠ 0) :
    B q z (t*z) = |z|⁻¹ * (W z * A (q-1) t) := by
  unfold B A
  rw [mul_div_cancel_right₀ _ hz, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have h : |z| ^ (-q) * |z| ^ (q-1) = |z|⁻¹ := by
    rw [← Real.rpow_add (abs_pos.mpr hz), show -q + (q-1) = -1 by ring, Real.rpow_neg_one]
  rw [← h]
  ring

private theorem changeK {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (q : ℝ) (H : ℝ → Y) (hm : Measurable H)
    (hi : Integrable (fun p : ℝ × ℝ => (W p.1 * A (q-1) p.2) • H (p.2*p.1))) :
    Integrable (fun t => K q t • H t) ∧
    (∫ t, K q t • H t) = ∫ r, A (q-1) r • ∫ z, W z • H (r*z) := by
  let D := fun p : ℝ × ℝ => (W p.1 * A (q-1) p.2) • H (p.2*p.1)
  let F := fun p : ℝ × ℝ => B q p.1 p.2 • H p.2
  have he (z : ℝ) (hz : z ≠ 0) (r : ℝ) : F (z,r*z) = |z|⁻¹ • D (z,r) := by
    simp only [F, D, Bscale q z r hz, mul_smul]
  have eq (z : ℝ) (hz : z ≠ 0) :
      (∫ t, ‖F (z,t)‖) = ∫ r, ‖D (z,r)‖ := by
    apply mul_left_cancel₀ (inv_ne_zero (abs_ne_zero.mpr hz))
    rw [← abs_inv, ← smul_eq_mul, ← Measure.integral_comp_mul_right (fun t => ‖F (z,t)‖)]
    simp_rw [he z hz, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, integral_const_mul]
  have hiF : Integrable F := by
    change Integrable F (volume.prod volume)
    apply (integrable_prod_iff (Measurable.aestronglyMeasurable (by unfold F B A W; fun_prop))).mpr
    constructor
    · filter_upwards [volume.ae_ne (0:ℝ), hi.prod_right_ae] with z hz h
      rw [← integrable_comp_mul_right_iff _ hz]
      simp_rw [he z hz]
      exact h.smul _
    · exact hi.integral_norm_prod_left.congr (by filter_upwards [volume.ae_ne (0:ℝ)] with z hz
                                                 exact (eq z hz).symm)
  have hk (t : ℝ) : K q t • H t = ∫ z, F (z,t) := by
    simp only [K, F, B, integral_smul_const]
  simp_rw [hk]
  refine ⟨hiF.integral_prod_right, ?_⟩
  rw [integral_integral_swap (f := fun t z => F (z,t)) hiF.swap]
  trans ∫ z, ∫ r, D (z,r)
  · apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    apply smul_right_injective Y (inv_ne_zero (abs_ne_zero.mpr hz))
    dsimp only
    rw [← abs_inv, ← Measure.integral_comp_mul_right (fun t => F (z,t))]
    simp_rw [he z hz, integral_smul, abs_inv]
  · rw [integral_integral_swap (f := fun z r => D (z,r)) hi]
    simp only [D, ← integral_smul, mul_smul, smul_comm (W _)]

private def phase (v t : ℝ) : ℂ := Real.fourierChar (-(t*v))

private theorem phnorm (v t : ℝ) : ‖phase v t‖ = 1 := Circle.norm_coe _
private theorem phdiff (v t : ℝ) : ‖1 - phase v t‖ ≤ 4 * π * |v| * |t| := by
  let z : ℂ := ↑(2 * π * -(t*v)) * Complex.I
  have hz : ‖z‖ = 2 * π * |v| * |t| := by
    simp [z, abs_of_pos pi_pos]
    ring
  rw [norm_sub_rev]
  by_cases h : ‖z‖ ≤ 1
  · rw [phase, Real.fourierChar_apply]
    exact (Complex.norm_exp_sub_one_le h).trans (by rw [hz]; linarith)
  · exact (norm_sub_le _ _).trans (by rw [phnorm, norm_one]; linarith)

private theorem kmoment : Integrable (fun t => K (-(1/4)) t * |t|) := by
  apply (changeK (-(1/4)) (fun x => |x|) (by fun_prop) ?_).1
  have h := (Ai (by norm_num : (-1 : ℝ) < 1)).mul_prod (Ai (by norm_num : (-1 : ℝ) < -(1/4)))
  refine h.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
    (volume.ae_ne (0:ℝ))] with p hp
  have he : |p.2| ^ (-(1/4:ℝ)) = |p.2| ^ (-(1/4:ℝ)-1) * |p.2| := by
    rw [← Real.rpow_add_one (abs_ne_zero.mpr hp), sub_add_cancel]
  simp only [A, he, Real.rpow_one, smul_eq_mul, abs_mul]
  ring

private theorem kint : Integrable (K (1/4)) := by
  have hi := changeK (1/4) (fun _ => (1:ℝ)) measurable_const (by
    simp only [smul_eq_mul, mul_one]
    exact Wi.mul_prod (Ai (by norm_num : (-1:ℝ) < 1/4-1)))
  simpa using hi.1

private def D (a b x : ℝ) := if |x| ≤ 1 then |x| ^ a else |x| ^ b

private theorem Di {a b : ℝ} (ha : -1 < a) (hb : b < -1) : Integrable (D a b) := by
  have hp : IntegrableOn (D a b) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1), integrableOn_union]
    constructor
    · have hi : IntegrableOn (fun x : ℝ => x ^ a) (Set.Ioc 0 1) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr ha
      apply hi.congr_fun _ measurableSet_Ioc
      intro x hx
      simp [D, abs_of_pos hx.1, hx.2]
    · apply (integrableOn_Ioi_rpow_of_lt hb one_pos).congr_fun _ measurableSet_Ioi
      intro x hx
      have hh : 1 < x := hx
      simp [D, abs_of_pos (one_pos.trans hh), hh.not_ge]
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  unfold D at hp
  simpa [Function.comp_def, D] using hp

private def R (x : ℝ) := |x| ^ (-(1/4:ℝ)-1) * (1 - W x)
private def cP := ∫ x, R x
private def cN := ∫ x, A (1/4-1) x

private theorem Ri : Integrable R := by
  apply ((Di (by norm_num : (-1:ℝ) < 3/4) (by norm_num : -(1/4:ℝ)-1 < -1)).const_mul π).mono'
  · unfold R W
    exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  rw [Real.norm_eq_abs, R, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Wle x)))]
  unfold D
  split
  · calc
      _ ≤ |x| ^ (-(1/4:ℝ)-1) * (π * |x| ^ (2:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.rpow_two, sq_abs, W]
        linarith [Real.add_one_le_exp (-π * x^2)]
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add (abs_pos.mpr hx)]
        norm_num
  · rw [mul_comm π]
    exact mul_le_mul_of_nonneg_left (by linarith [Wpos x, Real.pi_gt_three]) (by positivity)

private theorem cpos {f : ℝ → ℝ} (hf : Integrable f) (hn : 0 ≤ f)
    (hp : ∀ x : ℝ, 0 < x → 0 < f x) : 0 < ∫ x, f x := by
  apply (integral_pos_iff_support_of_nonneg hn hf).mpr
  exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi))
    (measure_mono fun x hx => (hp x hx).ne')

private theorem cp : 0 < cP := by
  apply cpos Ri (fun x => mul_nonneg (rpow_nonneg (abs_nonneg _) _) (sub_nonneg.mpr (Wle _)))
  intro x hx
  unfold R W
  exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (by positivity))))

private theorem cn : 0 < cN := by
  apply cpos (Ai (by norm_num)) (Ann _)
  intro x hx
  unfold A W
  positivity

private def M (s v : ℝ) := (1 + ‖v‖ ^ 2) ^ (s/2)
private def rad (v : ℝ) := √(1 + ‖v‖ ^ 2)
private theorem radp (v : ℝ) : 0 < rad v := by unfold rad; positivity
private theorem Wmul (r v : ℝ) : W (r * rad v) = W r * W (r*v) := by
  unfold W rad
  rw [← Real.exp_add, mul_pow, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private theorem scale (q v : ℝ) (H : ℝ → ℝ) :
    (∫ r : ℝ, |r| ^ (q-1) * H (r * rad v)) =
      (∫ r : ℝ, |r| ^ (q-1) * H r) * M (-q) v := by
  let b := rad v
  have hb : 0 < b := radp v
  have he (r : ℝ) : |r| ^ (q-1) * H (r * rad v) =
      (b ^ (q-1))⁻¹ * (|r*b| ^ (q-1) * H (r*b)) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos hb]
    change _ * H (r * b) = _
    field_simp
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_right
    (fun t => |t| ^ (q-1) * H t), smul_eq_mul, abs_of_pos (inv_pos.mpr hb)]
  have h : M (-q) v = (b ^ q)⁻¹ := by
    unfold M b rad
    rw [sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [h, Real.rpow_sub_one hb.ne']
  field_simp

private theorem phm (v : ℝ) : Measurable (phase v) := by
  unfold phase
  simp only [Real.fourierChar_apply]
  fun_prop

private theorem innerph (r v : ℝ) :
    (∫ z, W z • phase v (r*z)) = (W (r*v) : ℂ) := by
  simpa only [phase, mul_left_comm r, mul_assoc] using Wft (r*v)

private theorem symN (v : ℝ) :
    (∫ t, K (1/4) t • phase v t) = ((cN * M (-(1/4)) v : ℝ) : ℂ) := by
  have hi : Integrable (fun p : ℝ × ℝ => (W p.1 * A (1/4-1) p.2) • phase v (p.2*p.1)) := by
    apply (Wi.mul_prod (Ai (by norm_num : (-1:ℝ) < 1/4-1))).mono
    · apply Measurable.aestronglyMeasurable
      have := phm v
      unfold A W
      fun_prop
    filter_upwards with p
    simp [phnorm]
  rw [(changeK _ _ (phm v) hi).2]
  simp_rw [innerph, Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, cN]
  unfold A
  rw [← scale (1/4) v W]
  simp only [Wmul, mul_assoc]

private theorem innerdiff (r v : ℝ) :
    (∫ z, W z • (1 - phase v (r*z))) = ((1 - W (r*v) : ℝ) : ℂ) := by
  have hi : Integrable (fun z => W z • phase v (r*z)) := by
    apply Wi.mono
    · apply Measurable.aestronglyMeasurable
      have := phm v
      unfold W
      fun_prop
    filter_upwards with z
    simp [phnorm]
  simp_rw [smul_sub]
  rw [integral_sub (Wi.smul_const _) hi, integral_smul_const, Wint, one_smul, innerph]
  simp

private theorem symP (v : ℝ) :
    (∫ t, K (-(1/4)) t • (1 - phase v t)) = ((cP * M (1/4) v - cP : ℝ) : ℂ) := by
  have hm : Measurable (fun t => 1 - phase v t) := (measurable_const (a := (1:ℂ))).sub (phm v)
  have hi : Integrable (fun p : ℝ × ℝ =>
      (W p.1 * A (-(1/4)-1) p.2) • (1 - phase v (p.2*p.1))) := by
    apply (((Ai (by norm_num : (-1 : ℝ) < 1)).mul_prod
      (Ai (by norm_num : (-1 : ℝ) < -(1/4)))).const_mul (4 * π * |v|)).mono'
    · apply Measurable.aestronglyMeasurable
      have := phm v
      unfold A W
      fun_prop
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
      (volume.ae_ne (0:ℝ))] with p hp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Wpos _).le (Ann _ _))]
    refine (mul_le_mul_of_nonneg_left (phdiff _ _) (mul_nonneg (Wpos _).le (Ann _ _))).trans_eq ?_
    have he : |p.2| ^ (-(1/4:ℝ)) = |p.2| ^ (-(1/4:ℝ)-1) * |p.2| := by
      rw [← Real.rpow_add_one (abs_ne_zero.mpr hp), sub_add_cancel]
    simp only [A, he, Real.rpow_one, abs_mul]
    ring
  rw [(changeK _ _ hm hi).2]
  simp_rw [innerdiff, Complex.real_smul, ← Complex.ofReal_mul]
  have he (r : ℝ) : A (-(1/4)-1) r * (1 - W (r*v)) =
      |r| ^ (-(1/4:ℝ)-1) * (1 - W (r * rad v)) - R r := by
    rw [Wmul, A, R]
    ring
  simp_rw [he]
  have hh : Integrable (fun r : ℝ => |r| ^ (-(1/4:ℝ)-1) * (1 - W (r * rad v))) := by
    have h := (integrable_comp_mul_right_iff R (radp v).ne').mpr Ri
    apply (h.const_mul ((rad v ^ (-(1/4:ℝ)-1))⁻¹)).congr
    filter_upwards with r
    rw [R, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (radp v)]
    have := radp v
    field_simp
  rw [integral_complex_ofReal, integral_sub hh Ri,
    scale (-(1/4)) v (fun r => 1 - W r), neg_neg]
  rfl

private def MC (s : ℝ) (v : ℝ) : ℂ := M s v
private theorem MCt (s : ℝ) : (MC s).HasTemperateGrowth := by
  unfold MC M
  fun_prop

private def J (s : ℝ) (f : 𝓢(ℝ, X)) := 𝓕 (SchwartzMap.smulLeftCLM X (MC s) (𝓕⁻ f))

omit [CompleteSpace X] in
private theorem Jeq (s : ℝ) (f : 𝓢(ℝ, X)) :
    J s f = SchwartzMap.fourierMultiplierCLM X (MC s) f := by
  ext x
  rw [J, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_comp_neg, SchwartzMap.fourier_coe]
  simp only [SchwartzMap.smulLeftCLM_apply (MCt _), SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_comp_neg, SchwartzMap.fourier_coe]
  apply congrArg (fun g : ℝ → X => 𝓕 g x)
  funext v
  rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg]
  simp [MC, M]

private theorem Jinv (s : ℝ) (f : 𝓢(ℝ, X)) : J (-s) (J s f) = f := by
  unfold J
  rw [FourierTransform.fourierInv_fourier_eq]
  have he : SchwartzMap.smulLeftCLM X (MC (-s))
      (SchwartzMap.smulLeftCLM X (MC s) (𝓕⁻ f)) = 𝓕⁻ f := by
    ext v
    simp only [SchwartzMap.smulLeftCLM_apply_apply (MCt _), smul_smul, MC, M,
      neg_div, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 1 + ‖v‖ ^ 2)]
    simp
  rw [he, FourierTransform.fourier_fourierInv_eq]

private def wave (x : ℝ) (g : 𝓢(ℝ, X)) (v : ℝ) := phase v x • g v

omit [CompleteSpace X] in
private theorem wave_norm (x : ℝ) (g : 𝓢(ℝ, X)) (v : ℝ) : ‖wave x g v‖ = ‖g v‖ := by
  rw [wave, norm_smul, phnorm, one_mul]

omit [CompleteSpace X] in
private theorem wi (x : ℝ) (g : 𝓢(ℝ, X)) : Integrable (wave x g) := by
  unfold wave phase
  simpa only [Real.inner_apply, Circle.smul_def, mul_comm]
    using (Real.fourierIntegral_convergent_iff (μ := volume) x).mpr g.integrable

omit [CompleteSpace X] in
private theorem wave_add (x t v : ℝ) (g : 𝓢(ℝ, X)) :
    wave (x+t) g v = phase v t • wave x g v := by
  simp only [wave, phase, add_mul, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, smul_smul]
  rw [mul_comm]

private theorem reprF (x : ℝ) (f : 𝓢(ℝ, X)) : (∫ v, wave x (𝓕⁻ f) v) = f x := by
  have he := DFunLike.congr_fun (show 𝓕 (𝓕⁻ f) = f by rw [FourierTransform.fourier_fourierInv_eq]) x
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq] at he
  simpa only [wave, phase, mul_comm, Circle.smul_def] using he

omit [CompleteSpace X] in
private theorem reprJ (s x : ℝ) (f : 𝓢(ℝ, X)) :
    (∫ v, MC s v • wave x (𝓕⁻ f) v) = J s f x := by
  rw [J, SchwartzMap.fourier_coe, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with v
  simp only [SchwartzMap.smulLeftCLM_apply_apply (MCt _), wave, phase, Circle.smul_def]
  rw [mul_comm v, smul_comm]

omit [CompleteSpace X] in
private theorem wavem (x : ℝ) (g : 𝓢(ℝ, X)) :
    StronglyMeasurable (fun p : ℝ × ℝ => wave x g p.2) := by
  unfold wave phase
  simp_rw [Real.fourierChar_apply]
  exact Continuous.stronglyMeasurable (by fun_prop)

private theorem repN (f : 𝓢(ℝ, X)) (x : ℝ) :
    (∫ t, K (1/4) t • f (x+t)) = cN • J (-(1/4)) f x := by
  let g := 𝓕⁻ f
  let F := fun t v => K (1/4) t • (phase v t • wave x g v)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (kint.mul_prod ((g.integrable (μ := volume)).norm)).mono
    · have hp : Measurable (fun p : ℝ × ℝ => phase p.2 p.1) := by
        simp only [phase, Real.fourierChar_apply]; fun_prop
      exact (((Km _).comp measurable_fst).stronglyMeasurable.smul
        (hp.stronglyMeasurable.smul (wavem x g))).aestronglyMeasurable
    filter_upwards with p
    simp [Function.uncurry, F, norm_smul, phnorm, wave_norm]
  have e (t : ℝ) : K (1/4) t • f (x+t) = ∫ v, F t v := by
    rw [← reprF, ← integral_smul]
    simp only [F, g, wave_add]
  simp_rw [e]
  rw [integral_integral_swap hi, ← reprJ, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [F, ← smul_assoc, integral_smul_const, symN, Complex.ofReal_mul, MC, g,
    mul_smul, Complex.coe_smul]

private theorem repP (f : 𝓢(ℝ, X)) (x : ℝ) :
    (∫ t, K (-(1/4)) t • (f x - f (x+t))) = cP • J (1/4) f x - cP • f x := by
  let g := 𝓕⁻ f
  let F := fun t v => K (-(1/4)) t • ((1 - phase v t) • wave x g v)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (kmoment.mul_prod ((g.integrable_pow_mul volume 1).const_mul (4*π))).mono'
    · have hp : Measurable (fun p : ℝ × ℝ => 1 - phase p.2 p.1) := by
        simp only [phase, Real.fourierChar_apply]; fun_prop
      exact (((Km _).comp measurable_fst).stronglyMeasurable.smul
        (hp.stronglyMeasurable.smul (wavem x g))).aestronglyMeasurable
    filter_upwards with p
    simp only [Function.uncurry, F, norm_smul, wave_norm, pow_one, Real.norm_eq_abs,
      abs_of_nonneg (Knn _ _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (phdiff _ _)
      (norm_nonneg _)) (Knn _ _)).trans_eq ?_
    ring
  have e (t : ℝ) : K (-(1/4)) t • (f x - f (x+t)) = ∫ v, F t v := by
    rw [← reprF x f, ← reprF (x+t) f, ← integral_sub (wi _ _) (wi _ _), ← integral_smul]
    simp only [F, g, wave_add, sub_smul, one_smul]
  simp_rw [e]
  have hi2 : Integrable (fun v => MC (1/4) v • wave x g v) := by
    have h := wi x (SchwartzMap.smulLeftCLM X (MC (1/4)) g)
    unfold wave at *
    simpa only [SchwartzMap.smulLeftCLM_apply_apply (MCt _), smul_comm (phase _ _)] using h
  rw [integral_integral_swap hi, ← reprJ, ← reprF x f, ← integral_smul, ← integral_smul,
    ← integral_sub (f := fun v => cP • MC (1/4) v • wave x g v) (g := fun v => cP • wave x g v) (hi2.smul _) ((wi x g).smul _)]
  apply integral_congr_ae
  filter_upwards with v
  simp only [F, ← smul_assoc, integral_smul_const, symP]
  simp only [Complex.ofReal_sub, sub_smul,
    Complex.ofReal_mul, MC, g, mul_smul, Complex.coe_smul]
  rw [smul_assoc, Complex.coe_smul]

open Real

/-! Weighted dilation estimates.

After setting y = x t, the map g ↦ √|t| g(x t) preserves the L² norm for
nonzero t. Apply weighted Cauchy-Schwarz in t and integrate in x. The same
integrable weight controls the inverse potential and the cutoff error.
-/

private def L (w : ℝ → ℝ) := 1 + ∫ t, w t
private theorem Lpos {w : ℝ → ℝ} (hw : 0 ≤ w) : 0 < L w :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg hw)

omit [NormedSpace ℂ X] [CompleteSpace X] in
private theorem sqLp {g : ℝ → X} (hg : MemLp g 2) :
    lpNorm g 2 volume ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hg.1]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem localCS {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (w v : ℝ → ℝ) (F : ℝ → Y) (hw : 0 ≤ w) (hi : Integrable w)
    (hv : Integrable (fun t => w t * v t ^ 2)) (hm : AEStronglyMeasurable F volume)
    (hb : ∀ᵐ t, ‖F t‖ ≤ w t * v t) :
    Integrable F ∧ ‖∫ t, F t‖ ^ 2 ≤ L w * ∫ t, w t * v t ^ 2 := by
  have hF : Integrable F := by
    apply (hi.add hv).mono' hm
    filter_upwards [hb] with t ht
    exact ht.trans (by
      simp only [Pi.add_apply]
      linarith [show 0 ≤ w t from hw t, mul_nonneg (show 0 ≤ w t from hw t) (sq_nonneg (2 * v t - 1))])
  refine ⟨hF, ?_⟩
  let a := ‖∫ t, F t‖
  have hL := Lpos hw
  have he : 2 * L w * a * a ≤ a^2 * (∫ t, w t) + L w ^ 2 * ∫ t, w t * v t ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F)
      (show 0 ≤ 2 * L w * a by unfold a; positivity)).trans ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi.const_mul _) (hv.const_mul _)]
    apply integral_mono_ae (hF.norm.const_mul _) ((hi.const_mul _).add (hv.const_mul _))
    filter_upwards [hb] with t ht
    refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * L w * a by unfold a; positivity)).trans ?_
    simp only [Pi.add_apply]
    linarith [mul_nonneg (show 0 ≤ w t from hw t) (sq_nonneg (a - L w * v t))]
  change a ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ hL
  have hh : L w = 1 + ∫ t, w t := rfl
  nlinarith [congrArg (fun r : ℝ => r * a ^ 2) hh, sq_nonneg a]

private theorem dilation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : ℝ → Y} (hg : MemLp g 2) (gm : Measurable (fun x => ‖g x‖))
    {w : ℝ → ℝ} (wm : Measurable w) (hw : 0 ≤ w) (hi : Integrable w)
    (F : ℝ → ℝ → Y) (fm : StronglyMeasurable (Function.uncurry F))
    (hb : ∀ᵐ x, ∀ᵐ t, ‖F x t‖ ≤ w t * (√|t| * ‖g (x*t)‖)) :
    (∀ᵐ x, Integrable (F x)) ∧ MemLp (fun x => ∫ t, F x t) 2 ∧
    lpNorm (fun x => ∫ t, F x t) 2 volume ≤ L w * lpNorm g 2 volume := by
  let V := fun x t : ℝ => w t * (√|t| * ‖g (x*t)‖)^2
  let Y := fun x => ∫ t, F x t
  have hy : AEStronglyMeasurable Y volume := fm.integral_prod_right'.aestronglyMeasurable
  have hsq := (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  have ve (x t : ℝ) : V x t = (w t * |t|) * ‖g (x*t)‖^2 := by
    unfold V
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), mul_assoc]
  have he (t : ℝ) (ht : t ≠ 0) : (∫ x, V x t) = w t * lpNorm g 2 volume ^ 2 := by
    simp_rw [ve]
    rw [integral_const_mul, Measure.integral_comp_mul_right (fun x => ‖g x‖^2),
      smul_eq_mul, abs_inv, sqLp hg]
    field_simp
  have hv : Integrable (Function.uncurry V) (volume.prod volume) := by
    have hm : Measurable (Function.uncurry V) := by
      change Measurable (fun p : ℝ × ℝ => V p.1 p.2)
      simp only [ve]
      exact (wm.comp measurable_snd |>.mul measurable_snd.abs).mul ((gm.comp (measurable_fst.mul measurable_snd)).pow_const 2)
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [volume.ae_ne (0:ℝ)] with t ht
      simp only [Function.uncurry, ve]
      exact ((integrable_comp_mul_right_iff _ ht).mpr hsq).const_mul _
    · apply (hi.mul_const (lpNorm g 2 volume ^ 2)).congr
      filter_upwards [volume.ae_ne (0:ℝ)] with t ht
      rw [← he t ht]
      exact integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg
        (mul_nonneg (show 0 ≤ w t from hw t) (sq_nonneg _))).symm)
  have hs : ∀ᵐ x, Integrable (F x) ∧ ‖Y x‖ ^ 2 ≤ L w * ∫ t, V x t := by
    filter_upwards [hb, hv.prod_right_ae] with x hx hxi
    exact localCS w (fun t => √|t| * ‖g (x*t)‖) (F x) hw hi hxi
      (fm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx
  have hm := hv.integral_prod_left.const_mul (L w)
  have hl := hs.mono (fun x h => h.2)
  have hy2 : MemLp Y 2 := (memLp_two_iff_integrable_sq_norm hy).mpr
    (hm.mono' ((hy.norm.aemeasurable.pow_const 2).aestronglyMeasurable) (by simpa only [Real.norm_eq_abs, abs_pow,
      abs_norm, Function.uncurry] using hl))
  refine ⟨hs.mono (fun _ h => h.1), hy2, ?_⟩
  have hL := Lpos hw
  apply le_of_sq_le_sq _ (mul_nonneg hL.le lpNorm_nonneg)
  rw [sqLp hy2]
  refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hy).mp hy2) hm hl).trans ?_
  simp only [Function.uncurry]
  rw [integral_const_mul, integral_integral_swap hv, mul_pow]
  have e : (∫ t, ∫ x, V x t) = (∫ t, w t) * lpNorm g 2 volume ^ 2 := by
    rw [← integral_mul_const]
    exact integral_congr_ae ((volume.ae_ne (0:ℝ)).mono he)
  rw [e, ← mul_assoc, sq (L w)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by unfold L; linarith) hL.le) (sq_nonneg _)

private def weight (q t : ℝ) :=
  mass q * (|t - 1| ^ (-(3/4:ℝ)) * |t| ^ (-(1/2:ℝ)))

private theorem massnn (q : ℝ) : 0 ≤ mass q := integral_nonneg (Ann _)
private theorem wnn (q : ℝ) : 0 ≤ weight q := fun _ => mul_nonneg (massnn _) (by positivity)
private theorem wm (q : ℝ) : Measurable (weight q) := by unfold weight; fun_prop

private theorem splitPow (a b x y : ℝ) (_ha : -1 < a) (_ha' : a < 0) (hb : -1 < b)
    (hb' : b < 0) (he : a + b = -(5/4)) (hx : 0 < |x|) (h : |x| ≤ |y|) (hy : 1/2 ≤ |y|) :
    |x| ^ a * |y| ^ b ≤ 2 * D a (-(5/4)) x := by
  unfold D
  split
  · have hu : |y| ^ b ≤ 2 := by
      calc
        _ ≤ (1/2:ℝ) ^ b := Real.rpow_le_rpow_of_nonpos (by norm_num) hy hb'.le
        _ ≤ (1/2:ℝ) ^ (-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb.le
        _ = _ := by rw [rpow_neg_one]; norm_num
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx h hb'.le)
      (rpow_nonneg (abs_nonneg x) a)).trans ?_
    rw [← Real.rpow_add hx, he]
    linarith [rpow_nonneg (abs_nonneg x) (-(5/4:ℝ))]

private theorem weightInt (q : ℝ) : Integrable (weight q) := by
  have h := Di (by norm_num : (-1:ℝ) < -(3/4)) (by norm_num : -(5/4:ℝ) < -1)
  have h' := Di (by norm_num : (-1:ℝ) < -(1/2)) (by norm_num : -(5/4:ℝ) < -1)
  apply ((((h.comp_sub_right 1).add h').const_mul 2).const_mul (mass q)).mono'
    (wm q).aestronglyMeasurable
  filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne (1:ℝ)] with t ht ht'
  rw [Real.norm_of_nonneg (show 0 ≤ weight q t from wnn q t), weight]
  apply mul_le_mul_of_nonneg_left _ (massnn q)
  simp only [Pi.add_apply, mul_add]
  have hn (a x : ℝ) : 0 ≤ D a (-(5/4)) x := by unfold D; split <;> positivity
  have hsum : 1 ≤ |t-1| + |t| := by
    linarith [neg_le_abs (t-1), le_abs_self t]
  rcases le_total |t-1| |t| with hle | hle
  · exact (splitPow (-(3/4)) (-(1/2)) (t-1) t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr ht')) hle (by linarith)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hn _ _)))
  · rw [mul_comm (|t-1| ^ _)]
    exact (splitPow (-(1/2)) (-(3/4)) t (t-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (abs_pos.mpr ht) hle (by linarith)).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hn _ _)))

private theorem weighted {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : ℝ → Y} (hg : MemLp g 2) (gm : Measurable (fun x => ‖g x‖))
    (q : ℝ) (F : ℝ → ℝ → Y) (fm : StronglyMeasurable (Function.uncurry F))
    (hb : ∀ x t : ℝ, x ≠ 0 → t ≠ 0 → t ≠ 1 →
      |x| * ‖F x (x*t)‖ ≤ weight q t * (√|t| * ‖g (x*t)‖))
    (H : ℝ → Y) (he : ∀ x : ℝ, x ≠ 0 → (∫ y, F x y) = H x) :
    (∀ᵐ x, Integrable (F x)) ∧ MemLp H 2 ∧ lpNorm H 2 volume ≤ L (weight q) * lpNorm g 2 volume := by
  let G := fun x t : ℝ => |x| • F x (x*t)
  have hG : StronglyMeasurable (Function.uncurry G) :=
    measurable_fst.abs.stronglyMeasurable.smul (fm.comp_measurable
      (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))
  obtain ⟨hi, h2, hl⟩ := dilation hg gm (wm q) (wnn q) (weightInt q) G hG (by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne (1:ℝ)] with t ht ht'
    unfold G
    rw [norm_smul, Real.norm_eq_abs, abs_abs]
    exact hb x t hx ht ht')
  have heq : (fun x => ∫ t, G x t) =ᵐ[volume] H := by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    unfold G
    rw [integral_smul, Measure.integral_comp_mul_left (F x), abs_inv,
      smul_inv_smul₀ (abs_ne_zero.mpr hx), he x hx]
  have hH := (memLp_congr_ae heq).mp h2
  refine ⟨?_, hH, ?_⟩
  · filter_upwards [hi, volume.ae_ne (0:ℝ)] with x hi' hx
    rw [← integrable_comp_mul_left_iff _ hx]
    simpa [G, inv_smul_smul₀ (abs_ne_zero.mpr hx), Pi.smul_def] using hi'.smul |x|⁻¹
  · rw [← toReal_eLpNorm hH.1, ← eLpNorm_congr_ae heq, toReal_eLpNorm h2.1]
    exact hl

private theorem weight_cancel (q t : ℝ) (ht : t ≠ 0) :
    weight q t * √|t| = mass q * |t-1| ^ (-(3/4:ℝ)) := by
  rw [weight, sqrt_eq_rpow, mul_assoc, mul_assoc, ← Real.rpow_add (abs_pos.mpr ht),
    neg_add_cancel, Real.rpow_zero, mul_one]

private theorem scaledK {q : ℝ} (hq : q < 1) (x t : ℝ) (hx : x ≠ 0) :
    |x| * K q (x*t-x) ≤ mass q * |x| ^ q * |t-1| ^ (q-1) := by
  refine (mul_le_mul_of_nonneg_left (Kle hq _) (abs_nonneg _)).trans_eq ?_
  rw [show x*t-x = x*(t-1) by ring, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.rpow_sub_one (abs_ne_zero.mpr hx)]
  field_simp

-- Apply the negative-order representation to J of f to get a Hardy estimate.
private def hard (f : 𝓢(ℝ, X)) (x : ℝ) := |x| ^ (-(1/4:ℝ)) • f x

private theorem hard_est (f : 𝓢(ℝ, X)) :
    MemLp (hard f) 2 ∧ cN * lpNorm (hard f) 2 volume ≤
      L (weight (1/4)) * lpNorm (⇑(J (1/4) f)) 2 volume := by
  let g := J (1/4) f
  let F := fun x y : ℝ => |x| ^ (-(1/4:ℝ)) • K (1/4) (y-x) • g y
  have hm : StronglyMeasurable (Function.uncurry F) :=
    (measurable_fst.abs.pow_const _).stronglyMeasurable.smul
      (((Km _).comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.smul
        (g.continuous.comp continuous_snd).stronglyMeasurable)
  have hb (x t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) (_ : t ≠ 1) :
      |x| * ‖F x (x*t)‖ ≤ weight (1/4) t * (√|t| * ‖g (x*t)‖) := by
    simp only [F, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Knn _ _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [← mul_assoc (weight _ _), weight_cancel _ _ ht]
    calc
      _ = |x| * K (1/4) (x*t-x) * |x| ^ (-(1/4:ℝ)) * ‖g (x*t)‖ := by ring
      _ ≤ mass (1/4) * |x| ^ (1/4:ℝ) * |t-1| ^ (1/4-1:ℝ) * |x| ^ (-(1/4:ℝ)) *
          ‖g (x*t)‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (scaledK (q := 1/4) (by norm_num) x t hx) (by positivity)) (norm_nonneg _)
      _ = _ := by
        rw [Real.rpow_neg (abs_nonneg _), show (1/4-1:ℝ) = -(3/4) by norm_num]
        field_simp
  have he (x : ℝ) (_ : x ≠ 0) : (∫ y, F x y) = (cN • hard f) x := by
    rw [← integral_add_left_eq_self (F x) x]
    simp only [F, add_sub_cancel_left, integral_smul, repN, Pi.smul_apply, hard]
    unfold g
    rw [Jinv, smul_comm]
  obtain ⟨_, hi, hl⟩ := weighted (g.memLp 2 volume) g.continuous.norm.measurable
    (1/4) F hm hb (cN • hard f) he
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg cn.le] at hl
  exact ⟨by simpa [inv_smul_smul₀ cn.ne'] using hi.const_smul cN⁻¹, hl⟩

private def P (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

private theorem Pm : Measurable P :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem Pbound (x : ℝ) : ‖P x‖ ≤ 1 := by unfold P; split <;> simp

-- Only pairs on opposite sides of zero can contribute to this commutator.
private def cross (f : 𝓢(ℝ, X)) (x y : ℝ) :=
  K (-(1/4)) (y-x) • ((P x - P y) • f y)

private def err (f : 𝓢(ℝ, X)) (x : ℝ) := ∫ y, cross f x y

private theorem crossPow (t : ℝ) (ht : t < 0) :
    |t-1| ^ (-(1/4:ℝ)-1) ≤ |t-1| ^ (-(3/4:ℝ)) * |t| ^ (-(1/4:ℝ)) := by
  have h : |t| ≤ |t-1| := by
    rw [abs_of_neg ht, abs_of_neg (by linarith : t-1 < 0)]
    linarith
  have h1 : 1 ≤ |t-1| := by linarith [neg_le_abs (t-1)]
  calc
    _ ≤ |t-1| ^ (-(3/4:ℝ) + -(1/4:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add (by linarith : 0 < |t-1|)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht.ne) h (by norm_num)) (by positivity)

omit [CompleteSpace X] in
private theorem cross_meas (f : 𝓢(ℝ, X)) : StronglyMeasurable (Function.uncurry (cross f)) :=
    ((Km _).comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.smul
      (((Pm.comp measurable_fst).sub (Pm.comp measurable_snd)).stronglyMeasurable.smul
        (f.continuous.comp continuous_snd).stronglyMeasurable)

omit [CompleteSpace X] in
private theorem cross_pt (f : 𝓢(ℝ, X)) (x t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) (_ : t ≠ 1) :
    |x| * ‖cross f x (x*t)‖ ≤ weight (-(1/4)) t * (√|t| * ‖hard f (x*t)‖) := by
  by_cases h : P x = P (x*t)
  · rw [cross, h, sub_self, zero_smul, smul_zero, norm_zero, mul_zero]
    exact mul_nonneg (wnn _ _) (by positivity)
  have ht' : t < 0 := by
    by_contra! hh
    apply h
    rcases hx.lt_or_gt with hx | hx
    · simp [P, hx.not_ge, (mul_neg_of_neg_of_pos hx (lt_of_le_of_ne hh ht.symm)).not_ge]
    · simp [P, hx.le, mul_nonneg hx.le hh]
  have hp : ‖P x - P (x*t)‖ = 1 := by
    unfold P at *
    split_ifs at * <;> simp_all
  rw [cross, norm_smul, norm_smul, hp, one_mul, Real.norm_of_nonneg (Knn _ _),
    ← mul_assoc, ← mul_assoc, weight_cancel _ _ ht]
  refine (mul_le_mul_of_nonneg_right (scaledK (q := -(1/4)) (by norm_num) x t hx)
    (norm_nonneg _)).trans ?_
  rw [hard, norm_smul, Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _), abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (crossPow t ht')
    (mul_nonneg (massnn _) (by positivity))) (norm_nonneg _)).trans_eq ?_
  ring

private theorem cross_est (f : 𝓢(ℝ, X)) :
    (∀ᵐ x, Integrable (cross f x)) ∧ MemLp (err f) 2 ∧
    lpNorm (err f) 2 volume ≤ L (weight (-(1/4))) * lpNorm (hard f) 2 volume := by
  have hm : Measurable (fun x => ‖hard f x‖) := by
    simp only [hard, norm_smul]
    exact (measurable_id'.abs.pow_const _).norm.mul f.continuous.norm.measurable
  exact weighted (hard_est f).1 hm (-(1/4)) (cross f) (cross_meas f) (cross_pt f)
    (err f) (fun _ _ => rfl)

private theorem cross_abs (f : 𝓢(ℝ, X)) : MemLp (fun x => ∫ y, ‖cross f x y‖) 2 := by
  have hm : Measurable (fun x => ‖hard f x‖) := by
    simp only [hard, norm_smul]
    exact (measurable_id'.abs.pow_const _).norm.mul f.continuous.norm.measurable
  exact (weighted (hard_est f).1.norm hm.norm (-(1/4)) (fun x y => ‖cross f x y‖)
    (cross_meas f).norm (fun x t hx ht h1 => by simpa using cross_pt f x t hx ht h1)
    (fun x => ∫ y, ‖cross f x y‖) (fun _ _ => rfl)).2.1

/-! Identification in tempered distributions.

Move the positive-order operator onto a Schwartz test function. Subtracting
the proposed representative produces an integrable antisymmetric function
of x and y, so Fubini gives zero without differentiating the cutoff.
-/

private def delta (f : 𝓢(ℝ, X)) (x y : ℝ) := K (-(1/4)) (y-x) • (f x - f y)

omit [CompleteSpace X] in
private theorem deltaMeas (f : 𝓢(ℝ, X)) : StronglyMeasurable (Function.uncurry (delta f)) :=
  ((Km _).comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.smul
    ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).stronglyMeasurable

omit [CompleteSpace X] in
private theorem deltaBound (f : 𝓢(ℝ, X)) (x y : ℝ) :
    ‖delta f x y‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * (K (-(1/4)) (y-x) * |y-x|) := by
  have hb (z : ℝ) (_ : z ∈ Set.univ) :
      ‖fderiv ℝ (⇑f) z‖ ≤ SchwartzMap.seminorm ℝ 0 1 f := by
    simpa using f.norm_iteratedFDeriv_le_seminorm ℝ 1 z
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => f.differentiable z) hb (Set.mem_univ x) (Set.mem_univ y)
  rw [delta, norm_smul, Real.norm_of_nonneg (Knn _ _), norm_sub_rev, mul_left_comm]
  rw [Real.norm_eq_abs (y-x)] at h
  exact mul_le_mul_of_nonneg_left h (Knn _ _)

omit [CompleteSpace X] in
private theorem deltaInt (f : 𝓢(ℝ, X)) (x : ℝ) : Integrable (delta f x) := by
  apply ((kmoment.comp_sub_right x).const_mul (SchwartzMap.seminorm ℝ 0 1 f)).mono'
  · exact ((deltaMeas f).comp_measurable (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ (deltaBound f x)

private theorem deltaEq (f : 𝓢(ℝ, X)) (x : ℝ) :
    ∫ y, delta f x y = cP • J (1/4) f x - cP • f x := by
  rw [← integral_add_left_eq_self (delta f x) x]
  simp only [delta, add_sub_cancel_left, repP]

omit [CompleteSpace X] in
private theorem deltaProd (f : 𝓢(ℝ, X)) {b : ℝ → ℝ} (hb : Integrable b) :
    Integrable (fun p : ℝ × ℝ => b p.1 * ‖delta f p.1 p.2‖) (volume.prod volume) := by
  apply (integrable_prod_iff ((hb.1.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul (deltaMeas f).norm.aestronglyMeasurable)).mpr
  constructor
  · exact ae_of_all _ (fun x => (deltaInt f x).norm.const_mul (b x))
  · apply (hb.norm.mul_const (SchwartzMap.seminorm ℝ 0 1 f *
      ∫ t, K (-(1/4)) t * |t|)).mono'
    · exact ((hb.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (deltaMeas f).norm.aestronglyMeasurable).norm.integral_prod_right'
    filter_upwards with x
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul, norm_norm, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rw [← integral_sub_right_eq_self (fun t => K (-(1/4)) t * |t|) x, ← integral_const_mul]
    exact integral_mono (deltaInt f x).norm ((kmoment.comp_sub_right x).const_mul _)
      (deltaBound f x)

private def cutF (f : 𝓢(ℝ, X)) (x : ℝ) := P x • f x

omit [CompleteSpace X] in
private theorem cutMeas (f : 𝓢(ℝ, X)) : StronglyMeasurable (cutF f) :=
  Pm.stronglyMeasurable.smul f.continuous.stronglyMeasurable

omit [CompleteSpace X] in
private theorem cutLe (f : 𝓢(ℝ, X)) (x : ℝ) : ‖cutF f x‖ ≤ ‖f x‖ := by
  rw [cutF, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Pbound x)

omit [CompleteSpace X] in
private theorem cutLp (f : 𝓢(ℝ, X)) : MemLp (cutF f) 2 :=
  (f.memLp 2 volume).mono (cutMeas f).aestronglyMeasurable (ae_of_all _ (cutLe f))

private def skew (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) (x y : ℝ) :=
  delta φ x y • cutF f x - φ x • (P x • delta f x y + cross f x y)

private theorem crossProd (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ => φ p.1 • cross f p.1 p.2) (volume.prod volume) := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => φ p.1 • cross f p.1 p.2) := ((φ.continuous.comp continuous_fst).stronglyMeasurable.smul
    (cross_meas f))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [(cross_est f).1] with x hx
    exact hx.smul (φ x)
  · simp only [norm_smul, integral_const_mul]
    exact (φ.memLp 2 volume).norm.integrable_mul (cross_abs f)

private theorem skewInt (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (Function.uncurry (skew f φ)) (volume.prod volume) := by
  have h1 : Integrable (fun p : ℝ × ℝ => delta φ p.1 p.2 • cutF f p.1) (volume.prod volume) := by
    apply (deltaProd φ (f.integrable (μ := volume)).norm).mono'
      ((deltaMeas φ).smul ((cutMeas f).comp_measurable measurable_fst)).aestronglyMeasurable
    filter_upwards with p
    change ‖delta φ p.1 p.2 • cutF f p.1‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (cutLe f _) (norm_nonneg _)
  have h2 : Integrable (fun p : ℝ × ℝ => φ p.1 • P p.1 • delta f p.1 p.2)
      (volume.prod volume) := by
    apply (deltaProd f (φ.integrable (μ := volume)).norm).mono'
      ((φ.continuous.comp continuous_fst).stronglyMeasurable.smul
        ((Pm.comp measurable_fst).stronglyMeasurable.smul (deltaMeas f))).aestronglyMeasurable
    filter_upwards with p
    change ‖φ p.1 • P p.1 • delta f p.1 p.2‖ ≤ _
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (Pbound _)) (norm_nonneg _)
  change Integrable (fun p : ℝ × ℝ => skew f φ p.1 p.2) _
  simp only [skew, smul_add]
  exact h1.sub (h2.add (crossProd f φ))

private theorem Keven (q t : ℝ) : K q (-t) = K q t := by
  simp [K, W, neg_div]

omit [CompleteSpace X] in
private theorem skewFlip (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    skew f φ x y + skew f φ y x = 0 := by
  have he : K (-(1/4)) (x-y) = K (-(1/4)) (y-x) := by rw [← neg_sub y x, Keven]
  simp only [skew, delta, cutF, cross, he, Complex.real_smul]
  module

private theorem skewZero (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, ∫ y, skew f φ x y = 0 := by
  have hi := skewInt f φ
  have he := integral_integral_swap hi
  have e : (∫ x, ∫ y, skew f φ y x) = -(∫ x, ∫ y, skew f φ x y) := by
    simp_rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ (fun x => integral_congr_ae
      (ae_of_all _ fun y => eq_neg_of_add_eq_zero_left (skewFlip f φ y x))))
  have h := he.trans e
  apply smul_right_injective X (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [two_smul ℝ, smul_zero]
  exact add_eq_zero_iff_eq_neg.mpr h

private def out (f : 𝓢(ℝ, X)) := cutF (J (1/4) f) + cP⁻¹ • err f

private theorem outLp (f : 𝓢(ℝ, X)) : MemLp (out f) 2 :=
  (cutLp (J (1/4) f)).add ((cross_est f).2.1.const_smul cP⁻¹)

private theorem skewInner (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) (hx : Integrable (cross f x)) :
    (∫ y, skew f φ x y) = cP • (J (1/4) φ x • cutF f x - φ x • out f x) := by
  have hd : Integrable (fun y => P x • delta f x y) := (deltaInt f x).smul _
  have he : Integrable (fun y => P x • delta f x y + cross f x y) := hd.add hx
  unfold skew
  rw [integral_sub ((deltaInt φ x).smul_const _) (show
      Integrable (fun y => φ x • (P x • delta f x y + cross f x y)) from he.smul _),
    integral_smul_const, integral_smul, integral_add hd hx, integral_smul, deltaEq, deltaEq]
  rw [out, Pi.add_apply, Pi.smul_apply, smul_sub cP, smul_comm cP (φ x), smul_add cP,
    smul_inv_smul₀ cp.ne']
  simp only [err, cutF, Complex.real_smul]
  module

private theorem pairEq (f : 𝓢(ℝ, X)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, J (1/4) φ x • cutF f x) = ∫ x, φ x • out f x := by
  have hi : Integrable (fun x => J (1/4) φ x • cutF f x) :=
    memLp_one_iff_integrable.mp ((cutLp f).smul ((J (1/4) φ).memLp 2 volume))
  have hj : Integrable (fun x => φ x • out f x) :=
    memLp_one_iff_integrable.mp ((outLp f).smul (φ.memLp 2 volume))
  apply sub_eq_zero.mp
  apply smul_right_injective X cp.ne'
  dsimp only
  rw [smul_zero, ← integral_sub hi hj, ← integral_smul, ← skewZero f φ]
  apply integral_congr_ae
  filter_upwards [(cross_est f).1] with x hx
  exact (skewInner f φ x hx).symm

private theorem repLp {g : ℝ → X} (hg : MemLp g 2) (φ : 𝓢(ℝ, ℂ)) :
    (hg.toLp g : 𝓢'(ℝ, X)) φ = ∫ x, φ x • g x := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private theorem cutRep (f : 𝓢(ℝ, X)) :
    TemperedDistribution.besselPotential ℝ X (1/4)
      ((cutLp f).toLp _ : 𝓢'(ℝ, X)) = ((outLp f).toLp _ : 𝓢'(ℝ, X)) := by
  ext φ
  change ((cutLp f).toLp _ : 𝓢'(ℝ, X)) (J (1/4) φ) = _
  rw [repLp, repLp, pairEq]

private theorem fullRep (f : 𝓢(ℝ, X)) :
    TemperedDistribution.besselPotential ℝ X (1/4) (f : 𝓢'(ℝ, X)) =
      (((J (1/4) f).memLp 2 volume).toLp _ : 𝓢'(ℝ, X)) := by
  change TemperedDistribution.fourierMultiplierCLM X (MC (1/4)) (f : 𝓢'(ℝ, X)) = _
  rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (MCt _), ← Jeq]
  ext φ
  rw [repLp, SchwartzMap.coe_apply]

private def boundC := 1 + cP⁻¹ * (L (weight (-(1/4))) * (cN⁻¹ * L (weight (1/4))))

private theorem outNorm (f : 𝓢(ℝ, X)) :
    lpNorm (out f) 2 volume ≤ boundC * lpNorm (⇑(J (1/4) f)) 2 volume := by
  have hcut : lpNorm (cutF (J (1/4) f)) 2 volume ≤ lpNorm (⇑(J (1/4) f)) 2 volume := by
    rw [← toReal_eLpNorm (cutLp _).1, ← toReal_eLpNorm (J (1/4) f).continuous.aestronglyMeasurable]
    exact ENNReal.toReal_mono ((J (1/4) f).memLp 2 volume).2.ne (eLpNorm_mono (cutLe _))
  have hh := (hard_est f).2
  have hh' := mul_le_mul_of_nonneg_left hh (inv_pos.mpr cn).le
  rw [inv_mul_cancel_left₀ cn.ne'] at hh'
  unfold out
  refine (lpNorm_add_le (cutLp _) (by norm_num)).trans ?_
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_pos.mpr cp).le]
  have hc := (cross_est f).2.2.trans
    (mul_le_mul_of_nonneg_left hh' (Lpos (wnn _)).le)
  refine (add_le_add hcut (mul_le_mul_of_nonneg_left hc (inv_pos.mpr cp).le)).trans_eq ?_
  unfold boundC
  ring

private theorem halfBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    HalfLineBound X (1/4) 2 := by
  have hC : 0 < boundC := by
    unfold boundC
    exact add_pos one_pos (mul_pos (inv_pos.mpr cp)
      (mul_pos (Lpos (wnn _)) (mul_pos (inv_pos.mpr cn) (Lpos (wnn _)))))
  refine ⟨boundC, hC, ?_⟩
  intro f
  refine ⟨(cutLp f).toLp _, ((J (1/4) f).memLp 2 volume).toLp _, (outLp f).toLp _,
    ?_, fullRep f, cutRep f, ?_⟩
  · refine (cutLp f).coeFn_toLp.trans (ae_of_all _ ?_)
    intro x
    by_cases h : 0 ≤ x <;> simp [cutF, P, Set.indicator, h]
  · rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm (outLp f).1,
      toReal_eLpNorm (J (1/4) f).continuous.aestronglyMeasurable]
    exact outNorm f

private theorem multiplier_counterexample : ¬ MultiplierForcesUMD.{u} := by
  intro h
  exact not_umd.{u} (h Seq1.{u}
    ⟨1/4, 2, by norm_num, by norm_num, by norm_num, halfBound _⟩)

theorem OMA.solution : type_of% @OMA.S_mo_324214.main := by
  exact ⟨multiplier_counterexample, extension_proof⟩
