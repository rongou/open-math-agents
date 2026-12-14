import OMAStatements.S_mo_435422

/-!
# An explicit heat-smoothing estimate

Average the directional derivative along each Gaussian segment. After translating
the base point, the second moment of a Gaussian evaluated by a covector is the
squared operator norm of that covector. Jensen and Hölder then give a
dimension-independent estimate at equal exponents up to 2.

For the three-dimensional high endpoint, apply the coordinate W¹,¹ Sobolev
inequality to f² and use Hölder. Gaussian averaging contracts the L³ norm.
Interpolation with the L³ᐟ² segment estimate gives constant 2 at time t.
Finally the estimate passes to the homogeneous Sobolev completion by convergence
in measure and lower semicontinuity.

Submitted by jh005479-sudo. Source question by LL 3.14 on MathOverflow.
-/

open MeasureTheory
open scoped ENNReal

namespace GaussianApproximation

theorem interpolate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEMeasurable f μ) :
    eLpNorm' f (5 / 3) μ ≤
      (eLpNorm' f (3 / 2) μ) ^ (4 / 5 : ℝ) * (eLpNorm' f 3 μ) ^ (1 / 5 : ℝ) := by
  have low : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ (3 / 2 : ℝ)) μ := hf.enorm.pow_const _
  have high : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ (3 : ℝ)) μ := hf.enorm.pow_const _
  have h := ENNReal.lintegral_mul_norm_pow_le low high
    (p := (8 / 9 : ℝ)) (q := (1 / 9 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [← ENNReal.rpow_mul] at h
  have expand (x : α) :
      ‖f x‖ₑ ^ (3 / 2 * (8 / 9) : ℝ) * ‖f x‖ₑ ^ (3 * (1 / 9) : ℝ) =
        ‖f x‖ₑ ^ (5 / 3 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [expand] at h
  have bound := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 3 / 5 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at bound
  simp only [eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul] at bound ⊢
  convert bound using 1 <;> norm_num

end GaussianApproximation

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussianApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_second_moment (L : StrongDual ℝ E) :
    (∫⁻ y, ‖L y‖ₑ ^ 2 ∂stdGaussian E) = ‖L‖ₑ ^ 2 := by
  have hL : MemLp (fun y ↦ L y) 2 (stdGaussian E) :=
    L.lipschitz.comp_memLp (map_zero L) IsGaussian.memLp_two_id
  have h := ofReal_variance hL
  rw [variance_dual_stdGaussian, evariance, integral_strongDual_stdGaussian] at h
  simp only [sub_zero] at h
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  exact h.symm

theorem gaussian_direction (L : StrongDual ℝ E) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) :
    (∫⁻ y, ‖L y‖ₑ ^ q ∂stdGaussian E) ≤ ‖L‖ₑ ^ q := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le
    (μ := stdGaussian E) (f := fun y ↦ L y) hq hq' L.continuous.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm] at h
  simp only [ENNReal.rpow_two, gaussian_second_moment] at h
  have cancel (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [cancel] at h
  have h' := ENNReal.rpow_le_rpow h hq.le
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] using h'

end GaussianApproximation

open MeasureTheory
open scoped ENNReal

namespace GaussianApproximation

theorem average_power {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {q : ℝ} (hq : 1 ≤ q) :
    ‖∫ x, f x ∂μ‖ₑ ^ q ≤ ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have hpos : 0 < q := zero_lt_one.trans_le hq
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le (f := f) zero_lt_one hq μ hf
  simp only [eLpNorm'_eq_lintegral_enorm, ENNReal.rpow_one, div_one] at h
  have b := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm f).trans h) hpos.le
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpos.ne', ENNReal.rpow_one] using b

end GaussianApproximation

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussianApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shifted_gradient_moment (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {G : E → StrongDual ℝ E} (hG : Continuous G) (s : ℝ)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) :
    (∫⁻ x, ∫⁻ y, ‖G (x + s • y) y‖ₑ ^ q ∂stdGaussian E ∂μ) ≤
      ∫⁻ x, ‖G x‖ₑ ^ q ∂μ := by
  have h1 : Continuous (fun z : E × E ↦ G (z.1 + s • z.2) z.2) :=
    (hG.comp (continuous_fst.add (continuous_const.smul continuous_snd))).clm_apply continuous_snd
  have h2 : Continuous (fun z : E × E ↦ G z.2 z.1) :=
    (hG.comp continuous_snd).clm_apply continuous_fst
  calc
    _ = ∫⁻ y, ∫⁻ x, ‖G (x + s • y) y‖ₑ ^ q ∂μ ∂stdGaussian E :=
      lintegral_lintegral_swap (h1.measurable.enorm.pow_const q).aemeasurable
    _ = ∫⁻ y, ∫⁻ x, ‖G x y‖ₑ ^ q ∂μ ∂stdGaussian E := by
      apply lintegral_congr
      intro y
      exact lintegral_add_right_eq_self (fun x ↦ ‖G x y‖ₑ ^ q) (s • y)
    _ = ∫⁻ x, ∫⁻ y, ‖G x y‖ₑ ^ q ∂stdGaussian E ∂μ :=
      lintegral_lintegral_swap (h2.measurable.enorm.pow_const q).aemeasurable
    _ ≤ _ := lintegral_mono fun x ↦ gaussian_direction (G x) hq hq'

end GaussianApproximation

open MeasureTheory Set
open scoped ENNReal

namespace GaussianApproximation

noncomputable def segmentTime : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure segmentTime where
  measure_univ := by simp [segmentTime, Real.volume_Ioc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem segment_increment {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x v : E) :
    f (x + v) - f x = ∫ s, fderiv ℝ f (x + s • v) v ∂segmentTime := by
  have hg : Continuous (fun s : ℝ ↦ fderiv ℝ f (x + s • v) v) :=
    (hf.continuous_fderiv (by norm_num) |>.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hpath (s : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
    simpa only [Pi.add_def, id_eq, one_smul, zero_add] using (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const v)
  have hdiff (s : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x + t • v))
      (fderiv ℝ f (x + s • v) v) s :=
    ((hf.differentiable one_ne_zero (x + s • v)).hasFDerivAt).comp_hasDerivAt s (hpath s)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun s _ ↦ hdiff s) (hg.intervalIntegrable _ _)
  simpa [segmentTime, intervalIntegral.integral_of_le zero_le_one] using he.symm

theorem increment_power {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x y : E) (r q : ℝ)
    (hq : 1 ≤ q) :
    ‖f (x + r • y) - f x‖ₑ ^ q ≤ ‖r‖ₑ ^ q *
      ∫⁻ s, ‖fderiv ℝ f (x + (s * r) • y) y‖ₑ ^ q ∂segmentTime := by
  rw [segment_increment hf]
  have hc : Continuous (fun s : ℝ ↦ fderiv ℝ f (x + s • r • y) (r • y)) :=
    (hf.continuous_fderiv (by norm_num) |>.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  refine (average_power hc.aestronglyMeasurable hq).trans_eq ?_
  simp_rw [smul_smul, map_smul, smul_eq_mul, enorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans_le hq).le]
  apply lintegral_const_mul'
  exact ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans_le hq).le (by simp)

end GaussianApproximation

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace GaussianApproximation

private theorem switch_third {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] (μ : Measure X) (ν : Measure Y) (ρ : Measure S)
    [SFinite μ] [SFinite ν] [SFinite ρ] (F : (X × Y) → S → ℝ≥0∞)
    (hF : Measurable (uncurry F)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ s, F (x,y) s ∂ρ ∂ν ∂μ) =
      ∫⁻ s, ∫⁻ x, ∫⁻ y, F (x,y) s ∂ν ∂μ ∂ρ := by
  calc
    _ = ∫⁻ z, ∫⁻ s, F z s ∂ρ ∂μ.prod ν :=
      (lintegral_prod _ hF.lintegral_prod_right.aemeasurable).symm
    _ = ∫⁻ s, ∫⁻ z, F z s ∂μ.prod ν ∂ρ := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      exact lintegral_prod _ ((hF.comp (measurable_id.prodMk measurable_const)).aemeasurable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrated_increment (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (r q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    (∫⁻ x, ∫⁻ y, ‖f (x + r • y) - f x‖ₑ ^ q ∂stdGaussian E ∂μ) ≤
      ‖r‖ₑ ^ q * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂μ := by
  let G := fderiv ℝ f
  have hG : Continuous G := hf.continuous_fderiv (by norm_num)
  let F (z : E × E) (s : ℝ) := ‖G (z.1 + (s * r) • z.2) z.2‖ₑ ^ q
  have hF : Measurable (uncurry F) := by
    have hpt : Continuous (fun z : (E × E) × ℝ ↦ z.1.1 + (z.2 * r) • z.1.2) := by fun_prop
    exact (((hG.comp hpt).clm_apply (continuous_snd.comp continuous_fst)).measurable.enorm.pow_const q)
  have hfinite : ‖r‖ₑ ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans_le hq).le (by simp)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖r‖ₑ ^ q * ∫⁻ s, F (x,y) s ∂segmentTime ∂stdGaussian E ∂μ :=
      lintegral_mono fun x ↦ lintegral_mono fun y ↦ increment_power hf x y r q hq
    _ = ‖r‖ₑ ^ q * ∫⁻ x, ∫⁻ y, ∫⁻ s, F (x,y) s ∂segmentTime ∂stdGaussian E ∂μ := by
      simp_rw [lintegral_const_mul' _ _ hfinite]
    _ = ‖r‖ₑ ^ q * ∫⁻ s, ∫⁻ x, ∫⁻ y, F (x,y) s ∂stdGaussian E ∂μ ∂segmentTime := by
      rw [switch_third μ (stdGaussian E) segmentTime F hF]
    _ ≤ ‖r‖ₑ ^ q * ∫⁻ _s : ℝ, ∫⁻ x, ‖G x‖ₑ ^ q ∂μ ∂segmentTime :=
      by
        gcongr 1
        exact lintegral_mono fun s ↦ shifted_gradient_moment μ hG (s*r)
          (zero_lt_one.trans_le hq) hq'
    _ = _ := by simp [G]

end GaussianApproximation

open MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal

namespace GaussianApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def smoothAtScale (r : ℝ) (f : E → ℝ) (x : E) :=
  ∫ y, f (x + r • y) ∂stdGaussian E

theorem smoothing_measurable {f : E → ℝ} (hf : Continuous f) (r : ℝ) :
    StronglyMeasurable (smoothAtScale r f) := by
  have h : Continuous (fun z : E × E ↦ f (z.1 + r • z.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'

theorem contraction (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : Continuous f) (r q : ℝ) (hq : 1 ≤ q) :
    eLpNorm' (smoothAtScale r f) q μ ≤ eLpNorm' f q μ := by
  have h : Continuous (fun z : E × E ↦ f (z.1 + r • z.2)) := by fun_prop
  have m : (∫⁻ x, ‖smoothAtScale r f x‖ₑ ^ q ∂μ) ≤
      (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) := calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f (x + r • y)‖ₑ ^ q ∂stdGaussian E ∂μ :=
      lintegral_mono fun x ↦ average_power (hf.comp
        (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable hq
    _ = ∫⁻ y, ∫⁻ x, ‖f (x + r • y)‖ₑ ^ q ∂μ ∂stdGaussian E :=
      lintegral_lintegral_swap (h.measurable.enorm.pow_const q).aemeasurable
    _ = _ := by
      simp_rw [lintegral_add_right_eq_self (μ := μ) (fun x ↦ ‖f x‖ₑ ^ q)]
      simp
  exact ENNReal.rpow_le_rpow m (by positivity : 0 ≤ 1 / q)

theorem smoothing_difference (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (r q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    eLpNorm' (smoothAtScale r f - f) q μ ≤ ‖r‖ₑ * eLpNorm' (fderiv ℝ f) q μ := by
  have hpos : 0 < q := zero_lt_one.trans_le hq
  let B := ofCompactSupport f hf.continuous hc
  have int (x : E) : Integrable (fun y ↦ f (x + r • y)) (stdGaussian E) := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (hf.continuous.comp
      (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable ‖B‖
      (Eventually.of_forall fun y ↦ B.norm_coe_le_norm (x + r • y))
  have same (x : E) : (smoothAtScale r f - f) x =
      ∫ y, f (x + r • y) - f x ∂stdGaussian E := by
    simp [smoothAtScale, integral_sub (int x) (integrable_const (f x))]
  have h : (∫⁻ x, ‖(smoothAtScale r f - f) x‖ₑ ^ q ∂μ) ≤
      ‖r‖ₑ ^ q * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂μ := by
    refine le_trans (lintegral_mono fun x ↦ ?_) (integrated_increment μ hf r q hq hq')
    rw [same]
    exact average_power (((hf.continuous.comp (continuous_const.add
      (continuous_const.smul continuous_id))).sub continuous_const).aestronglyMeasurable) hq
  have b := ENNReal.rpow_le_rpow h (show 0 ≤ 1 / q by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hpos.ne', ENNReal.rpow_one] at b
  exact b

end GaussianApproximation

open MeasureTheory WithLp
open scoped ENNReal

namespace GaussianApproximation

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Coordinates := Fin 3 → ℝ
noncomputable def toSpace : Coordinates ≃L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

theorem coordinate_norm : ‖(toSpace : Coordinates →L[ℝ] Space)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  change ‖toLp 2 v‖ ≤ 2 * ‖v‖
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hb (i : Fin 3) : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
  have hs : (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ ∑ _i : Fin 3, ‖v‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  simpa using hs.trans (by simp; nlinarith [sq_nonneg ‖v‖])

theorem coordinate_volume : MeasurePreserving toSpace volume volume :=
  PiLp.volume_preserving_toLp (Fin 3)

theorem sobolev_one (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫⁻ x, ‖f x‖ₑ ^ (3 / 2 : ℝ)) ≤
      (2 * ∫⁻ x, ‖fderiv ℝ f x‖ₑ) ^ (3 / 2 : ℝ) := by
  let u := f ∘ toSpace
  have hu : ContDiff ℝ 1 u := hf.comp toSpace.contDiff
  have hcu : HasCompactSupport u := hc.comp_isClosedEmbedding toSpace.toHomeomorph.isClosedEmbedding
  have hp : Real.HolderConjugate ((Finset.univ : Finset (Fin 3)).card : ℝ) (3 / 2) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hd (x : Coordinates) : ‖fderiv ℝ u x‖ₑ ≤ 2 * ‖fderiv ℝ f (toSpace x)‖ₑ := by
    rw [show fderiv ℝ u x = (fderiv ℝ f (toSpace x)).comp (toSpace : Coordinates →L[ℝ] Space) from by
      exact ((hf.differentiable one_ne_zero (toSpace x)).hasFDerivAt.comp x
        (toSpace : Coordinates →L[ℝ] Space).hasFDerivAt).fderiv]
    have h := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ f (toSpace x)) (toSpace : Coordinates →L[ℝ] Space)).trans
      (mul_le_mul_of_nonneg_left coordinate_norm (norm_nonneg _))
    rw [mul_comm] at h
    simpa only [← ofReal_norm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal h
  have hG : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  calc
    _ = ∫⁻ x, ‖u x‖ₑ ^ (3 / 2 : ℝ) :=
      (coordinate_volume.lintegral_comp (hf.continuous.measurable.enorm.pow_const _)).symm
    _ ≤ (∫⁻ x, ‖fderiv ℝ u x‖ₑ) ^ (3 / 2 : ℝ) :=
      lintegral_pow_le_pow_lintegral_fderiv_aux hp hu hcu
    _ ≤ (∫⁻ x, 2 * ‖fderiv ℝ f (toSpace x)‖ₑ) ^ (3 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono hd) (by norm_num)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      rw [coordinate_volume.lintegral_comp hG.measurable.enorm]

end GaussianApproximation

open MeasureTheory
open scoped ENNReal

namespace GaussianApproximation

theorem sobolev_three (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    eLpNorm' f 3 volume ≤ 4 * eLpNorm' (fderiv ℝ f) (3 / 2) volume := by
  let A := eLpNorm' f 3 volume
  let B := eLpNorm' (fderiv ℝ f) (3 / 2) volume
  have hG : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space)
    (p := 3) (q := 3 / 2) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    hf.continuous.measurable.enorm.aemeasurable hG.measurable.enorm.aemeasurable
  change (∫⁻ x, ‖f x‖ₑ * ‖fderiv ℝ f x‖ₑ) ≤ A * B at hH
  have hd (x : Space) : ‖fderiv ℝ (f ^ 2) x‖ₑ = 2 * (‖f x‖ₑ * ‖fderiv ℝ f x‖ₑ) := by
    rw [fderiv_pow 2 (hf.differentiable one_ne_zero x)]
    simp [nsmul_eq_mul, enorm_smul, enorm_mul, mul_assoc, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hint : (∫⁻ x, ‖fderiv ℝ (f ^ 2) x‖ₑ) ≤ 2 * (A * B) := by
    simp_rw [hd, lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    gcongr 1
  have power (x : Space) : ‖(f ^ 2) x‖ₑ ^ (3 / 2 : ℝ) = ‖f x‖ₑ ^ (3 : ℝ) := by
    simp only [Pi.pow_apply, enorm_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have raw := sobolev_one (f ^ 2) (hf.pow 2) (by simpa only [pow_two] using hc.mul_right (f := f))
  simp only [power] at raw
  have integ : (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ)) = A ^ (3 : ℝ) :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)
  rw [integ] at raw
  have t := ENNReal.rpow_le_rpow raw (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  simp only [← ENNReal.rpow_mul] at t
  norm_num at t
  have b : A * A ≤ A * (4 * B) := calc
    A * A = A ^ 2 := (pow_two A).symm
    _ ≤ 2 * ∫⁻ x, ‖fderiv ℝ (f ^ 2) x‖ₑ := t
    _ ≤ 2 * (2 * (A * B)) := by gcongr 1
    _ = A * (4 * B) := by ring
  by_cases h0 : A = 0
  · change A ≤ _
    simp [h0]
  have hfin := (hf.continuous.memLp_of_hasCompactSupport (p := 3) (μ := volume) hc).eLpNorm_lt_top.ne
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)] at hfin
  have htop : A ≠ ⊤ := by simpa [A] using hfin
  exact (ENNReal.mul_le_mul_iff_right h0 htop).mp b

end GaussianApproximation

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussianApproximation

theorem high_endpoint (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (r : ℝ) :
    eLpNorm' (smoothAtScale r f - f) 3 volume ≤ 8 * eLpNorm' (fderiv ℝ f) (3/2) volume := by
  have h := eLpNorm'_add_le (μ := (volume : Measure Space))
    (smoothing_measurable hf.continuous r).aestronglyMeasurable hf.continuous.neg.aestronglyMeasurable
    (by norm_num : (1 : ℝ) ≤ 3)
  have hneg : eLpNorm' (-f) 3 volume = eLpNorm' f 3 volume := by
    simp [eLpNorm'_eq_lintegral_enorm]
  rw [hneg] at h
  rw [sub_eq_add_neg]
  refine h.trans ?_
  have h1 := contraction volume hf.continuous r 3 (by norm_num)
  have h2 := sobolev_three f hf hc
  calc
    _ ≤ 4 * eLpNorm' (fderiv ℝ f) (3/2) volume +
        4 * eLpNorm' (fderiv ℝ f) (3/2) volume := add_le_add (h1.trans h2) h2
    _ = _ := by ring

theorem estimate_at_scale (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (r : ℝ) :
    eLpNorm' (smoothAtScale r f - f) (5/3) volume ≤
      (8 : ℝ≥0∞) ^ (1/5 : ℝ) * ‖r‖ₑ ^ (4/5 : ℝ) * eLpNorm' (fderiv ℝ f) (3/2) volume := by
  let D := eLpNorm' (fderiv ℝ f) (3/2) volume
  have hmeas := ((smoothing_measurable hf.continuous r).sub hf.continuous.stronglyMeasurable).measurable
  refine (interpolate hmeas.aemeasurable).trans ?_
  have hl := smoothing_difference volume hf hc r (3/2) (by norm_num) (by norm_num)
  have hh := high_endpoint f hf hc r
  calc
    _ ≤ (‖r‖ₑ * D) ^ (4/5 : ℝ) * (8 * D) ^ (1/5 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hl (by norm_num)) (ENNReal.rpow_le_rpow hh (by norm_num))
    _ = (8 : ℝ≥0∞) ^ (1/5 : ℝ) * ‖r‖ₑ ^ (4/5 : ℝ) * (D ^ (4/5 : ℝ) * D ^ (1/5 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      ring
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num [D]

end GaussianApproximation

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussianApproximation

noncomputable def heat (t : ℝ) (f : Space → ℝ) := smoothAtScale (Real.sqrt (2*t)) f

theorem sharp_scale_factor {t : ℝ} (ht : 0 ≤ t) :
    (8 : ℝ≥0∞) ^ (1/5 : ℝ) * ‖Real.sqrt (2*t)‖ₑ ^ (4/5 : ℝ) =
      (32 : ℝ≥0∞) ^ (1/5 : ℝ) * (ENNReal.ofReal t) ^ (2/5 : ℝ) := by
  rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) ht) (by norm_num : (0 : ℝ) ≤ 1/2), ← ENNReal.rpow_mul,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [show (1/2 : ℝ) * (4/5) = 2/5 by norm_num, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rw [← mul_assoc]
  congr 1
  rw [show (2/5 : ℝ) = 2*(1/5) by ring, ENNReal.rpow_mul, ENNReal.rpow_two,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  norm_num

theorem heat_bound (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm' (heat t f - f) (5/3) volume ≤
      (32 : ℝ≥0∞) ^ (1/5 : ℝ) * (ENNReal.ofReal t) ^ (2/5 : ℝ) *
      eLpNorm' (fderiv ℝ f) (3/2) volume := by
  simpa only [heat, sharp_scale_factor ht] using estimate_at_scale f hf hc (Real.sqrt (2*t))

theorem constant_value : (32 : ℝ≥0∞) ^ (1/5 : ℝ) = 2 := by
  rw [show (32 : ℝ≥0∞) = 2 ^ (5 : ℕ) by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem heat_multiplier (t : ℝ) (ht : 0 ≤ t) (ξ : Space) :
    charFun ((stdGaussian Space).map (Real.sqrt (2*t) • ·)) ξ =
      Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ)^2) := by
  rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  push_cast
  have sq : ((Real.sqrt (2*t) : ℝ) : ℂ)^2 = 2 * (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2*t by positivity)
  linear_combination -(‖ξ‖ : ℂ)^2 / 2 * sq

end GaussianApproximation

open MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Topology

namespace GaussianApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_smoothing {f : E → ℝ} (hf : Measurable f) (r : ℝ) :
    StronglyMeasurable (smoothAtScale r f) := by
  have h : Measurable (fun z : E × E ↦ f (z.1 + r • z.2)) :=
    hf.comp (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  exact h.stronglyMeasurable.integral_prod_right'

theorem total_translated (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : Measurable f) (r q : ℝ) :
    (∫⁻ x, ∫⁻ y, ‖f (x + r • y)‖ₑ ^ q ∂stdGaussian E ∂μ) =
      ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have h : Measurable (fun z : E × E ↦ f (z.1 + r • z.2)) := hf.comp (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  rw [lintegral_lintegral_swap (h.enorm.pow_const q).aemeasurable]
  simp_rw [lintegral_add_right_eq_self (μ := μ) (fun x ↦ ‖f x‖ₑ ^ q)]
  simp

theorem contraction_three (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : Measurable f) (r : ℝ) :
    eLpNorm (smoothAtScale r f) 3 μ ≤ eLpNorm f 3 μ := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1/3)
  rw [← total_translated μ hf r 3]
  apply lintegral_mono
  intro x
  exact average_power (hf.comp (continuous_const.add
    (continuous_const.smul continuous_id)).measurable).aestronglyMeasurable (by norm_num)

theorem slices_integrable (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : Measurable f) (hm : MemLp f 3 μ) (r : ℝ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x + r • y)) (stdGaussian E) := by
  have hj : Measurable (fun z : E × E ↦ ‖f (z.1 + r • z.2)‖ₑ ^ (3 : ℝ)) :=
    ((hf.comp (continuous_fst.add (continuous_const.smul continuous_snd)).measurable).enorm.pow_const _)
  have ht := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hm.eLpNorm_lt_top
  norm_num only [ENNReal.toReal_ofNat] at ht
  rw [← total_translated μ hf r 3] at ht
  filter_upwards [ae_lt_top hj.lintegral_prod_right' ht.ne] with x hx
  have hfm : MemLp (fun y ↦ f (x + r • y)) 3 (stdGaussian E) := by
    constructor
    · exact (hf.comp (continuous_const.add (continuous_const.smul continuous_id)).measurable).aestronglyMeasurable
    · apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mpr
      simpa only [ENNReal.toReal_ofNat] using hx
  exact hfm.integrable (by norm_num)

theorem residual_diff (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfm : MemLp f 3 μ) (hgm : MemLp g 3 μ) (r : ℝ) :
    eLpNorm ((smoothAtScale r f - f) - (smoothAtScale r g - g)) 3 μ ≤
      2 * eLpNorm (f - g) 3 μ := by
  let d := f - g
  have he : (smoothAtScale r f - f) - (smoothAtScale r g - g) =ᵐ[μ]
      (smoothAtScale r d - d) := by
    filter_upwards [slices_integrable μ hf hfm r, slices_integrable μ hg hgm r] with x hx hy
    simp only [Pi.sub_apply, smoothAtScale, d, integral_sub hx hy]
    ring
  rw [eLpNorm_congr_ae he, two_mul]
  exact (eLpNorm_sub_le (measurable_smoothing (hf.sub hg) r).aestronglyMeasurable
    (hf.sub hg).aestronglyMeasurable (by norm_num)).trans
    (add_le_add (contraction_three μ (hf.sub hg) r) le_rfl)

end GaussianApproximation

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace GaussianApproximation

/-- The homogeneous Sobolev space, in its L³ realization. A representative and its gradient
are approximated together by compactly supported C¹ functions in the two indicated norms. -/
def homogeneousGradient (f : Space → ℝ) (G : Space → StrongDual ℝ Space) : Prop :=
  Measurable f ∧ Measurable G ∧ MemLp f 3 volume ∧ MemLp G (3/2) volume ∧
  ∃ u : ℕ → Space → ℝ, (∀ n, ContDiff ℝ 1 (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
    Tendsto (fun n ↦ eLpNorm (u n - f) 3 volume) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm' (fderiv ℝ (u n) - G) (3/2) volume) atTop (𝓝 0)

theorem full_bound {f : Space → ℝ} {G : Space → StrongDual ℝ Space}
    (h : homogeneousGradient f G) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm' (heat t f - f) (5/3) volume ≤
      (32 : ℝ≥0∞) ^ (1/5 : ℝ) * (ENNReal.ofReal t) ^ (2/5 : ℝ) *
      eLpNorm' G (3/2) volume := by
  obtain ⟨hf,hG,hfm,_,u,hu,huc,hv,hg⟩ := h
  let r := Real.sqrt (2*t)
  let T (w : Space → ℝ) := smoothAtScale r w - w
  let K := (32 : ℝ≥0∞) ^ (1/5 : ℝ) * (ENNReal.ofReal t) ^ (2/5 : ℝ)
  let B := eLpNorm' G (3/2) volume
  let err n := eLpNorm' (fderiv ℝ (u n) - G) (3/2) volume
  have hT {w : Space → ℝ} (hw : Measurable w) : Measurable (T w) :=
    (measurable_smoothing hw _).measurable.sub hw
  have hbd n : eLpNorm (T (u n) - T f) 3 volume ≤ 2 * eLpNorm (u n - f) 3 volume :=
    residual_diff volume (hu n).continuous.measurable hf
      ((hu n).continuous.memLp_of_hasCompactSupport (huc n)) hfm r
  have hz : Tendsto (fun n ↦ eLpNorm (T (u n) - T f) 3 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ ↦ bot_le) hbd
    simpa using (ENNReal.Tendsto.const_mul (a := 2) hv (Or.inr (by norm_num)))
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (fun n ↦ (hT (hu n).continuous.measurable).aestronglyMeasurable) (hT hf).aestronglyMeasurable hz
  obtain ⟨v,hv',hlim⟩ := hm.exists_seq_tendsto_ae
  have hfat := Lp.eLpNorm'_lim_le_liminf_eLpNorm' (by norm_num : (0 : ℝ) < 5/3)
    (fun n ↦ (hT (hu (v n)).continuous.measurable).aestronglyMeasurable) hlim
  have each n : eLpNorm' (T (u n)) (5/3) volume ≤ K * (err n + B) := by
    refine (heat_bound _ (hu n) (huc n) ht).trans ?_
    have grad := (hu n).continuous_fderiv (by norm_num)
    have tri := eLpNorm'_add_le (μ := volume) (grad.measurable.sub hG).aestronglyMeasurable
      hG.aestronglyMeasurable (by norm_num : (1 : ℝ) ≤ 3/2)
    rw [sub_add_cancel] at tri
    gcongr 1
  have hfin : K ≠ ⊤ := by dsimp [K]; finiteness
  have hconv : Tendsto (fun n ↦ K * (err (v n) + B)) atTop (𝓝 (K * B)) := by
    have hadd := (hg.comp hv'.tendsto_atTop).add (tendsto_const_nhds (x := B))
    simpa [err] using ENNReal.Tendsto.const_mul (a := K) hadd (Or.inr hfin)
  exact hfat.trans ((Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ each (v n))).trans_eq
    hconv.liminf_eq)

end GaussianApproximation

private theorem heat_agrees (t : ℝ) (f : OMA.S_mo_435422.Space → ℝ) :
    OMA.S_mo_435422.heat t f = GaussianApproximation.heat t f := by
  funext x
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_435422.main := by
  refine ⟨GaussianApproximation.heat_multiplier, ?_, ?_⟩
  · intro f hf hc t ht
    rw [heat_agrees]
    simpa only [GaussianApproximation.constant_value] using GaussianApproximation.heat_bound f hf hc ht
  · intro f G h t ht
    rw [heat_agrees]
    simpa only [GaussianApproximation.constant_value] using
      GaussianApproximation.full_bound (f := f) (G := G) h ht
