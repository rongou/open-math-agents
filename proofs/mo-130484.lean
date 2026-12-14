import OMAStatements.S_mo_130484

open Set MeasureTheory Filter
open scoped Interval ENNReal InnerProductSpace
open OMA.S_mo_130484

namespace OMA.GaussianPotential

private noncomputable def paramProfile (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, Complex.exp (-(z * (t : ℂ) ^ n))

private theorem paramProfile_differentiable (n : ℕ) : Differentiable ℂ (paramProfile n) := by
  intro z
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let f := fun (w : ℂ) (t : ℝ) => Complex.exp (-(w * (t : ℂ) ^ n))
  let f' := fun (w : ℂ) (t : ℝ) => -((t : ℂ) ^ n) * f w t
  have hf (w : ℂ) : Continuous (f w) := by unfold f; fun_prop
  have hf' (w : ℂ) : Continuous (f' w) := by unfold f' f; fun_prop
  have hderiv (w : ℂ) (t : ℝ) : HasDerivAt (f · t) (f' w t) w := by
    simpa [f, f', mul_comm, Function.comp_def, Pi.neg_apply] using
      (Complex.hasDerivAt_exp (-(w * (t : ℂ) ^ n))).comp w
        (((hasDerivAt_id w).mul_const ((t : ℂ) ^ n)).neg)
  have hb : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z 1, ‖f' w t‖ ≤ Real.exp (‖z‖ + 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
      with t ht w hw
    have ht' : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have h := (norm_sub_norm_le w z).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      linarith
    have hwt : ‖-(w * (t : ℂ) ^ n)‖ ≤ ‖z‖ + 1 := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht').trans hw'
    have hex : Real.exp (-(w * (t : ℂ) ^ n)).re ≤ Real.exp (‖z‖ + 1) :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hwt)
    rw [show f' w t = -((t : ℂ) ^ n) * Complex.exp (-(w * (t : ℂ) ^ n)) by rfl,
      norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      Complex.norm_exp]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le ht').trans hex
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f) (F' := f')
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (hf w).aestronglyMeasurable)
    ((hf z).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hf' z).aestronglyMeasurable hb (integrable_const _)
    (Eventually.of_forall fun t w _ => hderiv w t)
  change DifferentiableAt ℂ (fun w => ∫ t : ℝ in 0..1, f w t) z
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hd.2.differentiableAt

private noncomputable def profile := paramProfile 2

private theorem profile_differentiable : Differentiable ℂ profile := paramProfile_differentiable 2

private noncomputable def extension (z : ℂ) : ℂ := profile (z ^ 2)

private theorem extension_real_integral (r : ℝ) : extension r =
    (((∫ t : ℝ in 0..1, Real.exp (-(r ^ 2 * t ^ 2))) : ℝ) : ℂ) := by
  unfold extension profile paramProfile
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  rfl

private theorem extension_real (r : ℝ) : extension r = (realProfile r : ℂ) := by
  rw [extension_real_integral]
  apply congrArg Complex.ofReal
  by_cases hr : r = 0
  · simp [hr, realProfile]
  rw [realProfile, if_neg hr]
  have h := intervalIntegral.integral_comp_mul_right
    (f := fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := 1) hr
  simp only [zero_mul, one_mul, smul_eq_mul] at h
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro t _
    change Real.exp (-(r ^ 2 * t ^ 2)) = Real.exp (-((t * r) ^ 2))
    rw [mul_pow, mul_comm (t ^ 2)]
  · ring

private theorem extension_imag (s : ℝ) : extension ((s : ℂ) * Complex.I) =
    (((∫ t : ℝ in 0..1, Real.exp (s ^ 2 * t ^ 2)) : ℝ) : ℂ) := by
  unfold extension profile paramProfile
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t _
  change Complex.exp (-(((s : ℂ) * Complex.I) ^ 2 * (t : ℂ) ^ 2)) =
    ((Real.exp (s ^ 2 * t ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, mul_pow, Complex.I_sq]
  push_cast
  ring_nf

private theorem integral_upper (q : ℝ) :
    (∫ t : ℝ in 0..1, Real.exp (q * t ^ 2)) ≤ Real.exp (max q 0) := by
  have hc : Continuous (fun t : ℝ => Real.exp (q * t ^ 2)) := by fun_prop
  calc
    _ ≤ ∫ _ : ℝ in 0..1, Real.exp (max q 0) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
      intro t ht
      have ht' : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
      exact Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
          (mul_le_of_le_one_right (le_max_right _ _) ht')
    _ = _ := by simp

private theorem integral_tail (q u : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1 - u) * Real.exp (q * u ^ 2) ≤ ∫ t : ℝ in 0..1, Real.exp (q * t ^ 2) := by
  have hc : Continuous (fun t : ℝ => Real.exp (q * t ^ 2)) := by fun_prop
  calc
    _ = ∫ _ : ℝ in u..1, Real.exp (q * u ^ 2) := by simp
    _ ≤ ∫ t : ℝ in u..1, Real.exp (q * t ^ 2) := by
      apply intervalIntegral.integral_mono_on hu' (continuous_const.intervalIntegrable u 1)
        (hc.intervalIntegrable u 1)
      intro t ht
      exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu ht.1 2) hq
    _ ≤ _ := intervalIntegral.integral_mono_interval hu hu' le_rfl
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (hc.intervalIntegrable 0 1)

private theorem extension_growth (s : ℝ) (hs : 1 ≤ s) :
    Real.exp (s ^ 2 - 2) / s ^ 2 ≤ (extension (s * Complex.I)).re ∧
      (extension (s * Complex.I)).re ≤ Real.exp (s ^ 2) := by
  rw [extension_imag, Complex.ofReal_re]
  have hup := integral_upper (s ^ 2)
  rw [max_eq_left (sq_nonneg s)] at hup
  refine ⟨?_, hup⟩
  have hs' : 0 < s ^ 2 := by positivity
  have hinv : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have htail := integral_tail (s ^ 2) (1 - (s ^ 2)⁻¹) hs'.le (by linarith)
    (by have := inv_nonneg.mpr hs'.le; linarith)
  have he : s ^ 2 - 2 ≤ s ^ 2 * (1 - (s ^ 2)⁻¹) ^ 2 := by
    have heq : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hs'.ne'
    nlinarith [mul_nonneg hs'.le (sq_nonneg (s ^ 2)⁻¹)]
  calc
    _ ≤ (1 - (1 - (s ^ 2)⁻¹)) * Real.exp (s ^ 2 * (1 - (s ^ 2)⁻¹) ^ 2) := by
      rw [sub_sub_cancel, div_eq_mul_inv, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (inv_nonneg.mpr hs'.le)
    _ ≤ _ := htail

private noncomputable def gaussian (t : ℝ) : ℝ := Real.exp (-(t ^ 2))

private noncomputable def weight (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (gaussian p.1.1 * gaussian p.1.2) * (gaussian p.2 * (√|p.2|)⁻¹)

private theorem weight_integrable : Integrable weight := by
  have hg : Integrable gaussian := by
    unfold gaussian
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hw : IntegrableOn (fun t : ℝ => gaussian t * (√|t|)⁻¹) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
      (s := -(1 / 2 : ℝ)) (by norm_num)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [gaussian, abs_of_pos ht, Real.sqrt_eq_rpow, Real.rpow_neg ht.le, neg_one_mul, mul_comm]
  have hwal : Integrable (fun t : ℝ => gaussian t * (√|t|)⁻¹) := by
    rw [← integrableOn_univ, ← (show Iio (0 : ℝ) ∪ Ici (0 : ℝ) = univ from Iio_union_Ici), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, hw⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, gaussian, neg_preimage, neg_Iio] using hw
  exact (hg.mul_prod hg).mul_prod hwal

private theorem sqrt_norm (z : ℂ) :
    ‖z ^ ((1 : ℂ) / 2)‖ = √‖z‖ := by
  have hsq : (z ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) = z := by
    rw [← Complex.cpow_mul_nat, show (1 : ℂ) / 2 * (2 : ℕ) = 1 by norm_num,
      Complex.cpow_one]
  calc
    _ = √(‖z ^ ((1 : ℂ) / 2)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [← norm_pow, hsq]

private theorem kernel_bound (s : ℝ) (hs : 0 < s) (p : (ℝ × ℝ) × ℝ) (hp : p.2 ≠ 0) :
    ‖insertedKernel s p‖ ≤ ((2 * Real.pi)⁻¹ * (√(2 * s))⁻¹) * weight p := by
  have him : (radicand s p).im = -(2 * s * p.2) := by
    simp [radicand, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hq : 2 * s * |p.2| ≤ ‖radicand s p‖ := by
    simpa [him, abs_mul, abs_of_pos hs] using Complex.abs_im_le_norm (radicand s p)
  have hden : 0 < √(2 * s * |p.2|) := Real.sqrt_pos.mpr (by positivity)
  have hi : (√‖radicand s p‖)⁻¹ ≤ (√(2 * s * |p.2|))⁻¹ :=
    inv_anti₀ hden (Real.sqrt_le_sqrt hq)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * s), mul_inv] at hi
  have hg : Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)) =
      gaussian p.1.1 * gaussian p.1.2 * gaussian p.2 := by
    rw [gaussian, gaussian, gaussian, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [insertedKernel, norm_div, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), sqrt_norm, hg, div_eq_mul_inv,
    mul_inv]
  calc
    _ ≤ gaussian p.1.1 * gaussian p.1.2 * gaussian p.2 *
      ((2 * Real.pi)⁻¹ * ((√(2 * s))⁻¹ * (√|p.2|)⁻¹)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity))
          (by unfold gaussian; positivity)
    _ = _ := by unfold weight; ring

private theorem kernel_bound_ae (s : ℝ) (hs : 0 < s) :
    ∀ᵐ p : (ℝ × ℝ) × ℝ, ‖insertedKernel s p‖ ≤
      ((2 * Real.pi)⁻¹ * (√(2 * s))⁻¹) * weight p := by
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (ℝ × ℝ)))).ae hn] with p hp
  exact kernel_bound s hs p hp

private theorem kernel_integrable (s : ℝ) (hs : 0 < s) : Integrable (insertedKernel s) := by
  refine (weight_integrable.const_mul _).mono' ?_ (kernel_bound_ae s hs)
  apply Measurable.aestronglyMeasurable
  unfold insertedKernel radicand
  fun_prop

private theorem kernel_limit :
    Tendsto (fun s => ∫ p, insertedKernel s p) atTop (nhds 0) := by
  have hx : Tendsto (fun s : ℝ => 2 * s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hx)
  have hlim : Tendsto (fun s : ℝ => ((2 * Real.pi)⁻¹ * (√(2 * s))⁻¹) *
      ∫ p, weight p) atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds.mul hi).mul
      (tendsto_const_nhds (x := ∫ p, weight p))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (weight_integrable.const_mul _) (kernel_bound_ae s hs)

private theorem coordinates_norm (w : ℂ) (t : ℝ) :
    ‖WithLp.toLp 2 (w, t)‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
  rfl

private theorem coordinates_dist (w : ℂ) (t R : ℝ) :
    ‖point 0 0 R - WithLp.toLp 2 (w, t)‖ =
      √(‖w‖ ^ 2 + (t - R) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (_ : Space))]
  change √(‖WithLp.toLp 2 ((0 : ℂ) - w, R - t)‖ ^ 2) = _
  rw [coordinates_norm, zero_sub, norm_neg, ← neg_sub t R, neg_sq]

private theorem shell_angle (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hne : r ≠ R) :
    (∫ θ in 0..Real.pi, Real.sin θ / √(r^2 + R^2 - 2*r*R*Real.cos θ)) =
      2 / max r R := by
  have hd (θ : ℝ) : 0 < r^2 + R^2 - 2*r*R*Real.cos θ := by
    have h := mul_nonneg (by positivity : 0 ≤ 2*r*R) (sub_nonneg.mpr (Real.cos_le_one θ))
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  have hc : Continuous (fun θ : ℝ => Real.sin θ /
      √(r^2 + R^2 - 2*r*R*Real.cos θ)) := by
    apply Real.continuous_sin.div (by fun_prop)
    exact fun θ => (Real.sqrt_pos.mpr (hd θ)).ne'
  by_cases h0 : R = 0
  · subst R
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, sub_zero,
      Real.sqrt_sq hr.le, max_eq_left hr.le, div_eq_mul_inv, intervalIntegral.integral_mul_const,
      integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have hp : 0 < R := lt_of_le_of_ne hR (Ne.symm h0)
  have hh (θ : ℝ) : HasDerivAt
      (fun u : ℝ => √(r^2 + R^2 - 2*r*R*Real.cos u))
      ((r*R) * (Real.sin θ / √(r^2 + R^2 - 2*r*R*Real.cos θ))) θ := by
    convert (((Real.hasDerivAt_cos θ).const_mul (2*r*R)).const_sub (r^2+R^2)).sqrt
      (hd θ).ne' using 1
    have hs := (Real.sqrt_pos.mpr (hd θ)).ne'
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi) (fun θ _ => hh θ)
    ((continuous_const.mul hc).intervalIntegrable 0 Real.pi)
  rw [intervalIntegral.integral_const_mul, Real.cos_pi, Real.cos_zero,
    show r^2 + R^2 - 2*r*R*(-1) = (r+R)^2 by ring,
    show r^2 + R^2 - 2*r*R*1 = (r-R)^2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ r + R), Real.sqrt_sq_eq_abs] at he
  rcases le_total r R with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    rw [max_eq_right h]
    apply (eq_div_iff hp.ne').mpr
    nlinarith [mul_lt_mul_of_pos_left (show 0 < r by exact hr) hp]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    rw [max_eq_left h]
    apply (eq_div_iff hr.ne').mpr
    apply (mul_left_cancel₀ hp.ne')
    nlinarith

private theorem shell_angle_lintegral (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hne : r ≠ R) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal
      (Real.sin θ / √(r^2 + R^2 - 2*r*R*Real.cos θ))) = ENNReal.ofReal (2 / max r R) := by
  have hd (θ : ℝ) : 0 < r^2 + R^2 - 2*r*R*Real.cos θ := by
    have h := mul_nonneg (by positivity : 0 ≤ 2*r*R) (sub_nonneg.mpr (Real.cos_le_one θ))
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hc : Continuous (fun θ : ℝ => Real.sin θ /
      √(r^2 + R^2 - 2*r*R*Real.cos θ)) :=
    Real.continuous_sin.div (by fun_prop) fun θ => (Real.sqrt_pos.mpr (hd θ)).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      shell_angle r R hr hR hne]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) (Real.sqrt_nonneg _)

private noncomputable def planarShell (d : ℝ → ℝ) (R : ℝ) (v : ℝ × ℝ) : ℝ :=
  v.2 * d (√(v.1 ^ 2 + v.2 ^ 2)) / √((v.1 - R) ^ 2 + v.2 ^ 2)

private theorem planar_shell (d : ℝ → ℝ) (hd : Continuous d)
    (hpos : ∀ r, 0 ≤ d r) (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ t : ℝ, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (planarShell d R (t, u))) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * d r * (2 / max r R)) := by
  let S : Set (ℝ × ℝ) := {v | 0 < v.2}
  have hmS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  let f : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun v => ENNReal.ofReal (planarShell d R v))
  have hf : Measurable f := by
    apply Measurable.indicator _ hmS
    unfold planarShell
    fun_prop
  have hpolar : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • f (polarCoord.symm p)) := by
    exact (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
      (hf.comp continuous_polarCoord_symm.measurable)
  have hleft : (∫⁻ t : ℝ, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (planarShell d R (t, u))) =
      ∫⁻ v, f v := by
    rw [MeasureTheory.Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
    apply lintegral_congr
    intro t
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  rw [hleft, ← lintegral_comp_polarCoord_symm f]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 • f (polarCoord.symm p)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hpolar.aemeasurable]
  apply lintegral_congr_ae
  have ha : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi 0)), r ≠ R :=
    ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ r : ℝ, r ≠ R)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))), ha]
    with r hr hn
  have hrc : 0 ≤ r ^ 2 * d r := mul_nonneg (sq_nonneg _) (hpos _)
  let j : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal
    (Real.sin θ / √(r^2 + R^2 - 2*r*R*Real.cos θ))
  have hj : Measurable j := by dsimp [j]; fun_prop
  calc
    _ = ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (r^2 * d r) * j θ := by
      trans ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        (Ioo (0 : ℝ) Real.pi).indicator (fun θ => ENNReal.ofReal (r^2 * d r) * j θ) θ
      · apply setLIntegral_congr_fun measurableSet_Ioo
        intro θ hθ
        have hc : (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 := by
          calc
            _ = r^2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
            _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
        change ENNReal.ofReal r * S.indicator _ (r * Real.cos θ, r * Real.sin θ) = _
        by_cases ht : 0 < θ
        · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi ht hθ.2
          rw [indicator_of_mem (show (r * Real.cos θ, r * Real.sin θ) ∈ S from mul_pos hr hs),
            indicator_of_mem (show θ ∈ Ioo (0 : ℝ) Real.pi from ⟨ht, hθ.2⟩)]
          unfold planarShell j
          dsimp
          rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hrc, hc, Real.sqrt_sq hr.le]
          congr 1
          rw [show (r * Real.cos θ - R)^2 + (r * Real.sin θ)^2 =
            r^2 + R^2 - 2*r*R*Real.cos θ by nlinarith [hc] ]
          ring
        · have hsin : Real.sin θ ≤ 0 := by
            have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith) (by linarith [hθ.1])
            rwa [Real.sin_neg, neg_nonneg] at hs
          rw [indicator_of_notMem (show (r * Real.cos θ, r * Real.sin θ) ∉ S from
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hsin)),
            indicator_of_notMem (show θ ∉ Ioo (0 : ℝ) Real.pi from fun h => ht h.1), mul_zero]
      · rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr]
        exact fun θ hθ => ⟨lt_trans (by linarith [Real.pi_pos]) hθ.1, hθ.2⟩
    _ = _ := by
      rw [lintegral_const_mul _ hj, shell_angle_lintegral r R hr hR hn, ← ENNReal.ofReal_mul hrc]

private theorem axis_shell (d : ℝ → ℝ) (hd : Continuous d)
    (hpos : ∀ r, 0 ≤ d r) (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ p : Space, ENNReal.ofReal (d ‖p‖ / ‖point 0 0 R - p‖)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (4 * Real.pi * (r ^ 2 * d r / max r R)) := by
  let f : ℂ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (d (√(‖p.1‖ ^ 2 + p.2 ^ 2)) / √(‖p.1‖ ^ 2 + (p.2 - R) ^ 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hcoord : (∫⁻ p : Space, ENNReal.ofReal (d ‖p‖ / ‖point 0 0 R - p‖)) = ∫⁻ p, f p := by
    rw [← (WithLp.volume_preserving_toLp ℂ ℝ).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (ℂ × ℝ)).measurableEmbedding]
    apply lintegral_congr
    rintro ⟨w, t⟩
    rw [coordinates_dist, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (w, t))), coordinates_norm]
  rw [hcoord, MeasureTheory.Measure.volume_eq_prod, lintegral_prod_symm _ hf.aemeasurable]
  have hpolar (t : ℝ) : (∫⁻ w : ℂ, f (w, t)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (planarShell d R (t, u)) := by
    rw [← Complex.lintegral_comp_polarCoord_symm (fun w => f (w, t))]
    change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 •
      f (Complex.polarCoord.symm p, t)) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p, t)) := by
      exact (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
        (hf.comp ((show Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) from by
        simp only [Complex.polarCoord_symm_apply]; fun_prop).measurable.prodMk measurable_const))
    rw [lintegral_prod _ hm.aemeasurable]
    have he : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal u • f (Complex.polarCoord.symm (u, θ), t)) =
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (planarShell d R (t, u)) := by
      intro u hu
      have hu' : 0 ≤ u := hu.out.le
      simp only [f, Complex.norm_polarCoord_symm, abs_of_nonneg hu', smul_eq_mul,
        ← ENNReal.ofReal_mul hu', lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
      congr 2
      unfold planarShell
      dsimp
      rw [add_comm (u ^ 2), add_comm (u ^ 2), mul_div_assoc]
    rw [setLIntegral_congr_fun measurableSet_Ioi he]
    rw [lintegral_const_mul _ (by unfold planarShell; fun_prop)]
  simp_rw [hpolar]
  rw [lintegral_const_mul _ (by
    exact Measurable.lintegral_prod_right (by unfold planarShell; fun_prop)),
    planar_shell d hd hpos R hR, ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro r
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1
  ring

private theorem radial_shell (d : ℝ → ℝ) (hc : Continuous d)
    (hp : ∀ r, 0 ≤ d r) (hi : IntegrableOn (fun r => r * d r) (Ioi 0)) (x : Space) :
    Integrable (fun p : Space => d ‖p‖ / ‖x - p‖) ∧
      potential (fun p => d ‖p‖) x =
        4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * d r / max r ‖x‖ := by
  let R := ‖x‖
  let y := point 0 0 R
  have hy : ‖y‖ = R := by
    change ‖WithLp.toLp 2 ((0 : ℂ), R)‖ = R
    rw [WithLp.prod_norm_eq_of_L2]
    change √(‖(0 : ℂ)‖ ^ 2 + ‖R‖ ^ 2) = R
    simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_sq (show 0 ≤ R from norm_nonneg x)
  let e := (ℝ ∙ (y - x))ᗮ.reflection
  have he : e y = x := Submodule.reflection_sub hy
  let f : Space → ℝ := fun p => d ‖p‖ / ‖x - p‖
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hpos (p : Space) : 0 ≤ f p := div_nonneg (hp _) (norm_nonneg _)
  have heq : (∫⁻ p, ENNReal.ofReal (f p)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (4 * Real.pi * (r ^ 2 * d r / max r R)) := by
    rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding,
      ← axis_shell d hc hp R (norm_nonneg x)]
    apply lintegral_congr
    intro p
    dsimp [f, Function.comp_def]
    rw [e.norm_map, ← he, ← map_sub, e.norm_map]
  have hrad : IntegrableOn (fun r : ℝ => r ^ 2 * d r / max r R) (Ioi 0) := by
    refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with r hr
    have hr' : 0 < r := hr
    have hmax := hr'.trans_le (le_max_left r R)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (hp _)) hmax.le)]
    apply (div_le_iff₀ hmax).mpr
    calc
      r ^ 2 * d r = (r * d r) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hr'.le (hp _))
  have hradpos : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi 0)),
      0 ≤ 4 * Real.pi * (r ^ 2 * d r / max r R) :=
    Eventually.of_forall fun r => by
      have h := hp r
      have hm := (norm_nonneg x).trans (le_max_right r R)
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hrad.const_mul _) hradpos,
    integral_const_mul] at heq
  have hint : Integrable f := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (hpos _), heq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hpos)] at heq
  apply_fun ENNReal.toReal at heq
  rw [ENNReal.toReal_ofReal (integral_nonneg hpos),
    ENNReal.toReal_ofReal (by rw [← integral_const_mul]; exact integral_nonneg_of_ae hradpos)] at heq
  exact heq

private theorem split_shell (d : ℝ → ℝ) (hc : Continuous d)
    (hi : IntegrableOn (fun r => r * d r) (Ioi 0)) (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * d r / max r R) =
      (∫ r : ℝ in 0..R, r ^ 2 * d r) / R + ∫ r in Ioi R, r * d r := by
  have hf : Continuous (fun r : ℝ => r ^ 2 * d r) := by fun_prop
  have h₁ : (fun r => r ^ 2 * d r / max r R) =ᵐ[volume.restrict (Ioc 0 R)]
      (fun r => r ^ 2 * d r / R) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc :
      MeasurableSet (Ioc (0 : ℝ) R))] with r hr
    rw [max_eq_right hr.2]
  have h₂ : (fun r => r ^ 2 * d r / max r R) =ᵐ[volume.restrict (Ioi R)]
      (fun r => r * d r) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi :
      MeasurableSet (Ioi R))] with r hr
    have hr' : 0 < r := hR.trans_lt hr
    rw [max_eq_left hr.le]
    field_simp
  rw [← Ioc_union_Ioi_eq_Ioi hR, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (((hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).div_const R).congr h₁.symm)
    ((hi.mono_set (Ioi_subset_Ioi hR)).congr h₂.symm),
    integral_congr_ae h₁, integral_congr_ae h₂, integral_div,
    intervalIntegral.integral_of_le hR]

private noncomputable def gaussianRadial (a r : ℝ) : ℝ := Real.exp (-(a ^ 2 * r ^ 2))

private theorem gaussian_eval (a : ℝ) (ha : 0 < a) (x : Space) :
    Integrable (fun p : Space => gaussianRadial a ‖p‖ / ‖x-p‖) ∧
    potential (gaussianCharge 1 a) x =
      2 * Real.pi / a ^ 2 * (∫ t : ℝ in 0..1, Real.exp (-(a ^ 2 * ‖x‖ ^ 2 * t ^ 2))) := by
  let R := ‖x‖
  let d := gaussianRadial a
  have hb : 0 < a ^ 2 := by positivity
  have hc : Continuous d := by unfold d gaussianRadial; fun_prop
  have hp (r : ℝ) : 0 ≤ d r := Real.exp_nonneg _
  have hi : IntegrableOn (fun r => r * d r) (Ioi 0) := by
    simpa [d, gaussianRadial, neg_mul] using (integrable_mul_exp_neg_mul_sq hb).integrableOn
  obtain ⟨hInt, hF⟩ := radial_shell d hc hp hi x
  refine ⟨hInt, ?_⟩
  have hR : 0 ≤ R := norm_nonneg _
  have htail : (∫ r in Ioi R, r * d r) = d R / (2 * a ^ 2) := by
    have hDeriv (r : ℝ) : HasDerivAt (fun u => -(d u / (2 * a ^ 2))) (r * d r) r := by
      have hex : HasDerivAt d (d r * (-(a^2) * (2*r))) r := by
        change HasDerivAt (fun u => Real.exp (-(a ^ 2 * u ^ 2)))
          (Real.exp (-(a ^ 2 * r ^ 2)) * (-(a^2) * (2*r))) r
        simpa [neg_mul] using (((hasDerivAt_id r).pow 2).const_mul (-(a^2))).exp
      have hh : HasDerivAt (fun u => -(d u / (2 * a ^ 2))) (-((d r * (-(a^2) * (2*r))) / (2*a^2))) r :=
        (hex.div_const (2*a^2)).neg
      convert hh using 1
      field_simp
    have hlim : Tendsto (fun u => -(d u / (2 * a^2))) atTop (nhds 0) := by
      have hs : Tendsto (fun u : ℝ => a^2 * u^2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hb
      have ht : Tendsto d atTop (nhds 0) := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp hs)
      simpa using (ht.div_const (2*a^2)).neg
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hDeriv r)
      (hi.mono_set (Ioi_subset_Ioi hR)) hlim
  have hG : potential (gaussianCharge 1 a) x = potential (fun p => d ‖p‖) x := by
    unfold potential gaussianCharge; simp [d, gaussianRadial]
  rw [hG, hF, split_shell d hc hi R hR, htail]
  change 4 * Real.pi * _ = _
  by_cases hz : R = 0
  · change _ = 2 * Real.pi / a^2 * (∫ t : ℝ in 0..1, Real.exp (-(a^2 * R^2 * t^2)))
    simp [hz, d, gaussianRadial]
    ring
  have hfront : (∫ r : ℝ in 0..R, r ^ 2 * d r) =
      ((∫ r : ℝ in 0..R, d r) - R * d R) / (2 * a ^ 2) := by
    have hder (r : ℝ) : HasDerivAt (fun u => ((∫ t : ℝ in 0..u, d t) - u*d u)/(2*a^2))
        (r^2*d r) r := by
      have hh := intervalIntegral.integral_hasDerivAt_right
        (hc.intervalIntegrable 0 r) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      have hex : HasDerivAt d (d r * (-(a^2) * (2*r))) r := by
        change HasDerivAt (fun u => Real.exp (-(a ^ 2 * u ^ 2)))
          (Real.exp (-(a ^ 2 * r ^ 2)) * (-(a^2) * (2*r))) r
        simpa [neg_mul] using (((hasDerivAt_id r).pow 2).const_mul (-(a^2))).exp
      have hprod : HasDerivAt (fun u => u*d u) (d r + r * (d r * (-(a^2) * (2*r)))) r := by
        simpa only [Pi.mul_def, id_eq, one_mul] using (hasDerivAt_id r).mul hex
      have hm : HasDerivAt (fun u => ((∫ t : ℝ in 0..u, d t) - u*d u)/(2*a^2))
        ((d r - (d r + r * (d r * (-(a^2) * (2*r)))))/(2*a^2)) r :=
        (hh.fun_sub hprod).div_const _
      convert hm using 1
      field_simp
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r)
      ((continuous_id.pow 2 |>.mul hc).intervalIntegrable 0 R)
  have hscale := intervalIntegral.integral_comp_mul_right (f := d) (a := 0) (b := 1) hz
  simp only [zero_mul, one_mul, smul_eq_mul] at hscale
  have hscale' : (∫ t : ℝ in 0..1, Real.exp (-(a ^ 2 * R ^ 2 * t ^ 2))) =
      R⁻¹ * ∫ r : ℝ in 0..R, d r := by
    rw [← hscale]
    apply intervalIntegral.integral_congr
    intro t _
    unfold d gaussianRadial
    ring_nf
  change _ = 2 * Real.pi / a^2 * (∫ t : ℝ in 0..1, Real.exp (-(a^2 * R^2 * t^2)))
  rw [hfront, hscale']
  field_simp
  ring

private theorem exp_differentiable : Differentiable ℂ expRadius := by
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp (-z)) := by fun_prop
  have h : expRadius = fun z => Complex.exp (-z) - 2 * paramProfile 1 z := by
    funext z
    simp only [expRadius, paramProfile, pow_one]
  rw [h]
  exact he.fun_sub ((paramProfile_differentiable 1).const_mul 2)

private theorem exp_formula (z : ℂ) (hz : z ≠ 0) :
    expRadius z = Complex.exp (-z) * (1 + 2 / z) - 2 / z := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (-(z * (u : ℂ))))
      (-z * Complex.exp (-(z * (t : ℂ)))) t := by
    have h := (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp
      (t : ℂ) (((hasDerivAt_id (t : ℂ)).const_mul z).neg)
    simpa [Function.comp_def, mul_comm, mul_left_comm] using h.comp_ofReal
  have hc : Continuous (fun u : ℝ => -z * Complex.exp (-(z * (u : ℂ)))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, neg_zero,
    Complex.exp_zero] at h
  unfold expRadius
  field_simp
  linear_combination 2 * h

private theorem exp_bounded (z : ℂ) (hz : 0 ≤ z.re) : ‖expRadius z‖ ≤ 3 := by
  have he : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hi : ‖∫ t : ℝ in 0..1, Complex.exp (-(z * (t : ℂ)))‖ ≤ 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hbound : (∫ _ : ℝ in Ioc 0 1, (1 : ℝ)) = 1 := by norm_num [Real.volume_real_Ioc]
    apply le_trans (norm_integral_le_of_norm_le (g := fun _ => (1 : ℝ)) (integrable_const _) ?_)
      hbound.le
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc :
      MeasurableSet (Ioc (0 : ℝ) 1))] with t ht
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz ht.1.le))
  calc
    _ ≤ ‖Complex.exp (-z)‖ + ‖2 * ∫ t : ℝ in 0..1, Complex.exp (-(z * (t : ℂ)))‖ :=
      norm_sub_le _ _
    _ ≤ 3 := by rw [norm_mul, Complex.norm_two]; linarith

private theorem exp_principal_bounded (w : ℂ) : ‖expRadius (w ^ ((1 : ℂ) / 2))‖ ≤ 3 := by
  apply exp_bounded
  by_cases hw : w = 0
  · simp [hw]
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re,
    show ((1 : ℂ) / 2) = (((1 / 2 : ℝ)) : ℂ) by push_cast; rfl,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im]
  apply mul_nonneg (Real.exp_nonneg _)
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith [Complex.neg_pi_lt_arg w]
  · linarith [Complex.arg_le_pi w]

private theorem exp_second_unbounded :
    Tendsto (fun r : ℝ => (expRadius (-(r : ℂ))).re) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr
  have h : 0 < r := by linarith
  have h₂ : 2 / r ≤ 1/2 := by apply (div_le_iff₀ h).mpr; linarith
  rw [exp_formula _ (by exact_mod_cast (neg_ne_zero.mpr h.ne' : -r ≠ 0))]
  simp only [neg_neg, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [div_neg]
  nlinarith [Real.exp_pos r, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos r).le,
    div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.le]

private theorem exponential_eval (x : Space) :
    (potential exponentialCharge x : ℂ) = -((4 * Real.pi : ℝ) : ℂ) * expRadius (‖x‖ : ℂ) := by
  let d := fun r : ℝ => Real.exp (-r)
  let R := ‖x‖
  have hR : 0 ≤ R := norm_nonneg _
  have hc : Continuous d := by dsimp [d]; fun_prop
  have hp (r : ℝ) : 0 ≤ d r := Real.exp_nonneg _
  have hDeriv (r : ℝ) : HasDerivAt (fun u => -(u + 1) * d u) (r * d r) r := by
    have hex : HasDerivAt d (-d r) r := by
      have hn : HasDerivAt (fun t : ℝ => -t) (-1) r := (hasDerivAt_id r).neg
      simpa only [d, mul_neg, mul_one] using hn.exp
    have hp : HasDerivAt (fun u : ℝ => -(u + 1)) (-1) r :=
      ((hasDerivAt_id r).add_const 1).neg
    have hh : HasDerivAt (fun u => -(u+1)*d u) ((-1 : ℝ)*d r + -(r+1)*(-d r)) r :=
      hp.fun_mul hex
    rw [show (-1 : ℝ)*d r + -(r+1)*(-d r) = r*d r by ring] at hh
    exact hh
  have hlim : Tendsto (fun u => -(u + 1) * d u) atTop (nhds 0) := by
    have h₁ : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h₂ : Tendsto d atTop (nhds 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    convert (h₁.add h₂).neg using 1
    · ext u
      simp [d]
      ring
    · simp
  have htail (s : ℝ) (hs : 0 ≤ s) : (∫ r in Ioi s, r * d r) = (s+1) * d s := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hDeriv r)
      (fun r hr => mul_nonneg (hs.trans hr.le) (hp _)) hlim, zero_sub, neg_mul, neg_neg]
  have hi : IntegrableOn (fun r => r * d r) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hDeriv r)
      (fun r hr => mul_nonneg hr.le (hp _)) hlim
  obtain ⟨_, hF⟩ := radial_shell d hc hp hi x
  change (potential (fun p => d ‖p‖) x : ℂ) = _
  rw [hF, split_shell d hc hi R hR, htail R hR]
  change _ = -((4 * Real.pi : ℝ) : ℂ) * expRadius (R : ℂ)
  by_cases hz : R = 0
  · simp [hz, d, expRadius]
    ring
  have hfront : (∫ r : ℝ in 0..R, r^2 * d r) = 2 - (R^2+2*R+2)*d R := by
    have hf (r : ℝ) : HasDerivAt (fun u => -(u^2 + 2*u + 2) * d u) (r^2 * d r) r := by
      have h₁ : HasDerivAt (fun u : ℝ => u^2) (2*r) r := by
        simpa using hasDerivAt_pow 2 r
      have h₂ : HasDerivAt (fun u : ℝ => 2*u) 2 r := by
        simpa using (hasDerivAt_id r).const_mul 2
      have h₃ : HasDerivAt (fun u : ℝ => u^2 + 2*u + 2) (2*r+2) r :=
        (h₁.fun_add h₂).add_const 2
      have hex : HasDerivAt d (-d r) r := by
        have hn : HasDerivAt (fun t : ℝ => -t) (-1) r := (hasDerivAt_id r).neg
        simpa only [d, mul_neg, mul_one] using hn.exp
      have hh : HasDerivAt (fun u => -(u^2+2*u+2)*d u)
          (-(2*r+2)*d r + -(r^2+2*r+2)*(-d r)) r := h₃.neg.fun_mul hex
      rw [show -(2*r+2)*d r + -(r^2+2*r+2)*(-d r) = r^2*d r by ring] at hh
      exact hh
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf r)
      ((continuous_id.pow 2 |>.mul hc).intervalIntegrable 0 R)
    rw [hh]
    simp [d]
    ring
  rw [hfront, exp_formula _ (by exact_mod_cast hz)]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub]
  congr 1
  unfold d
  field_simp
  ring

private theorem real_exp_not_even_germ (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0)
    (heven : ∀ r, g (-r) = g r)
    (hmatch : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), g r = (expRadius r).re) : False := by
  let h : ℝ → ℝ := fun r => (expRadius r).re
  have hA (r : ℝ) : AnalyticAt ℝ h r := (exp_differentiable.analyticAt _).re_ofReal
  have hle : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 ({0}ᶜ) :=
    nhdsWithin_mono _ (fun r hr => hr.ne')
  have hloc : g =ᶠ[nhds 0] h :=
    (hg.frequently_eq_iff_eventually_eq (hA 0)).mp (hmatch.frequently.filter_mono hle)
  have hneg : Tendsto (fun r : ℝ => -r) (nhds 0) (nhds 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hf : h =ᶠ[nhds 0] (fun r => h (-r)) := by
    filter_upwards [hloc, hneg.eventually hloc] with r hr hr'
    exact hr.symm.trans ((heven r).symm.trans hr')
  have hEq : h = (fun r => h (-r)) := by
    apply AnalyticOnNhd.eq_of_frequently_eq (fun r _ => hA r)
      (fun r _ => by exact (hA (-r)).comp (analyticAt_id.neg))
    exact (hf.filter_mono nhdsWithin_le_nhds).frequently
  have hc := congrFun hEq (3 : ℝ)
  simp only [h] at hc
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_neg] at hc
  rw [exp_formula _ (by norm_num), exp_formula _ (by norm_num)] at hc
  have h3 : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have he : Real.exp (-3) < 2/5 := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 h3 |>.trans_lt (by norm_num)
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re] at hc
  norm_num at hc
  linarith

private theorem exp_not_real_analytic : ¬AnalyticAt ℝ (potential exponentialCharge) 0 := by
  intro h
  let g : ℝ → ℝ := fun r => potential exponentialCharge (point 0 0 r) / (-(4*Real.pi))
  have hf (r : ℝ) : ‖point 0 0 r‖ = |r| := by
    unfold point
    rw [WithLp.prod_norm_eq_of_L2]
    change √(‖(0 : ℂ)‖ ^ 2 + ‖r‖ ^ 2) = |r|
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have gB (r : ℝ) : g r = (expRadius (|r| : ℝ)).re := by
    have hh := congrArg Complex.re (exponential_eval (point 0 0 r))
    rw [hf, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hh
    exact (div_eq_iff (neg_ne_zero.mpr (by positivity) : (-(4*Real.pi)) ≠ 0)).mpr (by linarith)
  have hline : AnalyticAt ℝ (fun r : ℝ => point 0 0 r) 0 := by
    have hh : AnalyticAt ℝ (fun r : ℝ => r • point 0 0 1) 0 := analyticAt_id.smul analyticAt_const
    convert hh using 1
    ext r
    change WithLp.toLp 2 ((0 : ℂ), r) = WithLp.toLp 2 (r • (0 : ℂ), r * 1)
    simp
  have hh : AnalyticAt ℝ (potential exponentialCharge) (point 0 0 0) := h
  refine real_exp_not_even_germ g ((hh.comp hline).div
    analyticAt_const (neg_ne_zero.mpr (by positivity))) (fun r => by rw [gB, gB, abs_neg]) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  rw [gB, abs_of_pos hr]

private theorem complex_sqrt_real {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  push_cast
  rfl

private theorem exp_branches (c : ℝ) (z : ℂ) (hz : squaredSlice c z ∈ principalDomain) :
    AnalyticAt ℂ (fun w => expRadius (squaredSlice c w ^ ((1 : ℂ) / 2))) z ∧
    AnalyticAt ℂ (fun w => expRadius (-(squaredSlice c w ^ ((1 : ℂ) / 2)))) z := by
  have hq : AnalyticAt ℂ (squaredSlice c) z := by unfold squaredSlice; fun_prop
  have ha := hq.cpow (g := fun _ => (1 : ℂ) / 2) analyticAt_const
    (show squaredSlice c z ∈ Complex.slitPlane from hz)
  exact ⟨(exp_differentiable.analyticAt _).comp ha, (exp_differentiable.analyticAt _).comp ha.neg⟩

private theorem zero_transverse_radius (z r : ℂ) :
    r ^ 2 = squaredSlice 0 z ↔ r = z ∨ r = -z := by
  simp only [squaredSlice, Complex.ofReal_zero, zero_add]
  constructor
  · intro h
    have hp : (r-z)*(r+z) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hp with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · right
      linear_combination he
  · rintro (rfl | rfl) <;> ring

private theorem exp_branch_points (c : ℝ) (hc : 0 < c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ¬∃ g : ℂ → ℂ, AnalyticAt ℂ g ((σ * Real.sqrt c : ℝ) * Complex.I) ∧
      ∀ᶠ z in nhds ((σ * Real.sqrt c : ℝ) * Complex.I),
        squaredSlice c z ∈ principalDomain →
        g z = expRadius (squaredSlice c z ^ ((1 : ℂ) / 2)) := by
  rintro ⟨g, hg, he⟩
  let φ : ℂ → ℂ := fun z => (σ : ℂ) * (((c : ℂ)- z^2) ^ ((1 : ℂ)/2)) * Complex.I
  have hφ : φ 0 = ((σ * Real.sqrt c : ℝ) * Complex.I) := by
    change (σ : ℂ) * (((c : ℂ)-(0 : ℂ)^2) ^ ((1 : ℂ)/2)) * Complex.I = _
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero, complex_sqrt_real hc.le, Complex.ofReal_mul]
  have ha : AnalyticAt ℂ φ 0 := by
    have hk : AnalyticAt ℂ (fun z : ℂ => (c : ℂ)- z^2) 0 := by fun_prop
    have hh := hk.cpow (g := fun _ => ((1 : ℂ)/2)) analyticAt_const
      (by simpa [Complex.slitPlane] using hc :
        (fun z : ℂ => (c : ℂ)- z^2) 0 ∈ Complex.slitPlane)
    exact (analyticAt_const.mul hh).mul analyticAt_const
  rw [← hφ] at hg he
  let k : ℝ → ℝ := fun r => (g (φ r)).re
  have hk : AnalyticAt ℝ k 0 := by
    exact (show AnalyticAt ℂ (g ∘ φ) ((0 : ℝ) : ℂ) from hg.comp ha).re_ofReal
  refine real_exp_not_even_germ k hk (fun r => by simp [k, φ]) ?_
  have ht : Tendsto (fun r : ℝ => φ r) (nhdsWithin 0 (Ioi 0)) (nhds (φ 0)) := by
    exact ((ha.continuousAt.tendsto).comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ r : ℝ in nhds 0, 0 < c-r^2 := by
    exact (continuous_const.sub (continuous_id.pow 2)).continuousAt.eventually
      (Ioi_mem_nhds (by simpa using hc))
  filter_upwards [ht.eventually he, hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr hs hrp
  have hq : squaredSlice c (φ r) = ((r ^ 2 : ℝ) : ℂ) := by
    have hσ' : (σ : ℂ)^2 = 1 := by rcases hσ with h | h <;> simp [h]
    unfold squaredSlice φ
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, complex_sqrt_real hs.le,
      mul_pow, mul_pow, Complex.I_sq, hσ', ← Complex.ofReal_pow, Real.sq_sqrt hs.le]
    push_cast
    ring
  have hdom : squaredSlice c (φ r) ∈ principalDomain := by
    rw [hq]
    exact Or.inl (by rw [Complex.ofReal_re]; exact sq_pos_of_pos hrp.out)
  rw [show k r = (g (φ r)).re from rfl, hr hdom, hq, complex_sqrt_real (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ r from hrp.out.le)]

private theorem point_sq (x y z : ℝ) :
    ‖point x y z‖ ^ 2 = x^2 + y^2 + z^2 := by
  rw [point, coordinates_norm, Complex.sq_norm, Complex.normSq_apply]
  change x*x + y*y + z^2 = _
  ring

private theorem point_sub (x y z u v w : ℝ) :
    point x y z - point u v w = point (x-u) (y-v) (z-w) := rfl

private theorem profile_cast (q : ℝ) : profile (q : ℂ) =
    Complex.ofReal (∫ t : ℝ in 0..1, Real.exp (-(q * t^2))) := by
  unfold profile paramProfile
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  rfl

private theorem gaussian_scaled (b a : ℝ) (ha : 0 < a) (c x : Space) :
    Integrable (fun p => gaussianCharge b a (p-c) / ‖x-p‖) ∧
    (potential (fun p => gaussianCharge b a (p-c)) x : ℂ) =
      ((2 * Real.pi * b / a^2 : ℝ) : ℂ) * profile ((a^2*‖x-c‖^2 : ℝ) : ℂ) := by
  let f : Space → ℝ := fun p => gaussianCharge b a p / ‖(x-c)-p‖
  obtain ⟨hi, hv⟩ := gaussian_eval a ha (x-c)
  have hf : Integrable f := by
    convert hi.const_mul b using 1
    ext p
    unfold f gaussianCharge gaussianRadial
    ring
  have hsub : (fun p : Space => gaussianCharge b a (p-c) / ‖x-p‖) =
      f ∘ (fun p => p + -c) := by
    ext p
    simp only [Function.comp_apply, ← sub_eq_add_neg, f, sub_sub_sub_cancel_right]
  have hm := measurePreserving_add_right (volume : Measure Space) (-c)
  refine ⟨?_, ?_⟩
  · rw [hsub]
    exact (hm.integrable_comp hf.aestronglyMeasurable).2 hf
  unfold potential
  have hiComp : (∫ p, (f ∘ fun p => p + -c) p) = ∫ p, f p :=
    hm.integral_comp (Homeomorph.addRight (-c)).measurableEmbedding _
  rw [hsub, hiComp]
  have hff : (∫ p, f p) = b * potential (gaussianCharge 1 a) (x-c) := by
    unfold potential f gaussianCharge
    simp only [one_mul, mul_div_assoc, integral_const_mul]
  rw [hff, hv, profile_cast]
  push_cast
  ring

private theorem shifted_sq_analytic (a : ℂ) (u v z : ℝ) (w : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun t : (ℂ × ℂ) × ℂ => a *
      ((t.1.1 - u)^2 + (t.1.2 - v)^2 + (t.2 - z)^2)) w := by
  have h₁ := (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ).analyticAt w
  have h₂ := (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).analyticAt w
  have h₁₁ := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w.1).comp h₁
  have h₁₂ := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w.1).comp h₁
  exact analyticAt_const.mul ((((h₁₁.sub analyticAt_const).pow 2).add
    ((h₁₂.sub analyticAt_const).pow 2)).add ((h₂.sub analyticAt_const).pow 2))

private theorem gaussian_mixture (n : ℕ) (b a : Fin n → ℝ) (center : Fin n → (ℝ × ℝ) × ℝ)
    (ha : ∀ i, 0 < a i) :
    ∃ G : ((ℂ × ℂ) × ℂ) → ℂ,
      (∀ w, AnalyticAt ℂ G w) ∧
      (∀ w, G w = ∑ i, ((2 * Real.pi * b i / a i ^ 2 : ℝ) : ℂ) *
        profile ((a i : ℂ)^2 * ((w.1.1 - (center i).1.1)^2 +
          (w.1.2 - (center i).1.2)^2 + (w.2 - (center i).2)^2))) ∧
      (∀ x y z : ℝ, G ((x, y), z) = (potential
        (fun p => ∑ i, gaussianCharge (b i) (a i)
          (p - point (center i).1.1 (center i).1.2 (center i).2)) (point x y z) : ℂ)) := by
  refine ⟨_, ?_, fun _ => rfl, ?_⟩
  · intro w
    let f (i : Fin n) (z : (ℂ × ℂ) × ℂ) := ((2 * Real.pi * b i / a i ^ 2 : ℝ) : ℂ) *
      profile ((a i : ℂ)^2 * ((z.1.1 - (center i).1.1)^2 +
        (z.1.2 - (center i).1.2)^2 + (z.2 - (center i).2)^2))
    have hf (i : Fin n) : AnalyticAt ℂ (f i) w :=
      analyticAt_const.mul ((profile_differentiable.analyticAt _).comp (shifted_sq_analytic _ _ _ _ _))
    have hh (T : Finset (Fin n)) : AnalyticAt ℂ (fun z => ∑ i ∈ T, f i z) w := by
      induction T using Finset.induction_on with
      | empty => simpa using (analyticAt_const (v := (0 : ℂ)) : AnalyticAt ℂ (fun _ => (0 : ℂ)) w)
      | @insert i T hi hT => simpa only [Finset.sum_insert hi] using (hf i).fun_add hT
    exact hh Finset.univ
  · intro x y z
    unfold potential
    simp_rw [Finset.sum_div]
    rw [integral_finsetSum]
    · push_cast
      apply Finset.sum_congr rfl
      intro i _
      change _ = (potential (fun p => gaussianCharge (b i) (a i)
        (p - point (center i).1.1 (center i).1.2 (center i).2)) (point x y z) : ℂ)
      rw [(gaussian_scaled (b i) (a i) (ha i) _ _).2, point_sub, point_sq]
      push_cast
      rfl
    · intro i _
      exact (gaussian_scaled (b i) (a i) (ha i) _ _).1

private theorem gaussian_instability (ε M s : ℝ) (hε : 0 < ε) (_hM : 0 < M) (hs : 0 < s) :
    ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
      (∀ p : Space, |gaussianCharge b a p| ≤ ε) ∧
      (∀ p : Space, |potential (gaussianCharge b a) p| ≤ ε) ∧
      M < ‖((2 * Real.pi * b / a ^ 2 : ℝ) : ℂ) *
        profile (-(((a * s : ℝ) : ℂ)^2))‖ := by
  let b := min ε (ε / (2 * Real.pi))
  have hb : 0 < b := lt_min hε (by positivity)
  have hbε : 2 * Real.pi * b ≤ ε := by
    have h := min_le_right ε (ε/(2*Real.pi))
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h
    simpa [b, mul_comm] using hh
  let C := Real.pi*b*s^2/4
  have hC : 0 < C := by dsimp [C]; positivity
  have harglim : Tendsto (fun a : ℝ => s^2*a^2/4) atTop atTop := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (show 0 < s^2/4 by positivity)
  have ht := ((Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop hC).comp harglim
  have hevent : ∀ᶠ a : ℝ in atTop, M < C *
      (Real.exp (s^2*a^2/4) / (s^2*a^2/4)) := by
    simpa [Function.comp_def, pow_one] using (tendsto_atTop.1 ht (M+1)).mono
      (fun a h => lt_of_lt_of_le (lt_add_one M) h)
  obtain ⟨a, ha, hbig⟩ := ((eventually_ge_atTop (1 : ℝ)).and hevent).exists
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have ha2 : 1 ≤ a^2 := by nlinarith
  refine ⟨b, a, hb, ha', ?_, ?_, ?_⟩
  · intro p
    rw [gaussianCharge, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (min_le_left _ _)
  · intro p
    have h := (gaussian_scaled b a ha' 0 p).2
    simp only [sub_zero] at h
    have hf : potential (gaussianCharge b a) p = (2*Real.pi*b/a^2) *
        (∫ t : ℝ in 0..1, Real.exp (-(a^2*‖p‖^2*t^2))) := by
      rw [profile_cast, ← Complex.ofReal_mul] at h
      exact_mod_cast h
    have hn : 0 ≤ ∫ t : ℝ in 0..1, Real.exp (-(a^2*‖p‖^2*t^2)) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.exp_nonneg _)
    rw [hf, abs_of_nonneg (mul_nonneg (by positivity) hn)]
    have hup := integral_upper (-(a^2*‖p‖^2))
    rw [max_eq_right (neg_nonpos.mpr (by positivity) : -(a^2*‖p‖^2) ≤ 0), Real.exp_zero] at hup
    simp only [neg_mul] at hup
    exact (mul_le_of_le_one_right (by positivity) hup).trans
      ((div_le_self (by positivity) ha2).trans hbε)
  · have he := extension_imag (a*s)
    simp only [extension, mul_pow, Complex.I_sq, mul_neg, mul_one] at he
    have hn : 0 ≤ ∫ t : ℝ in 0..1, Real.exp (a^2*s^2*t^2) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.exp_nonneg _)
    rw [he, ← Complex.ofReal_mul, Complex.norm_of_nonneg (mul_nonneg (by positivity) hn)]
    have htail := integral_tail ((a*s)^2) (1/2) (sq_nonneg _) (by norm_num) (by norm_num)
    have harg : (a*s)^2 * (1/2:ℝ)^2 = s^2*a^2/4 := by ring
    rw [harg] at htail
    simp only [mul_pow] at htail
    calc
      M < C * (Real.exp (s^2*a^2/4) / (s^2*a^2/4)) := hbig
      _ = (2*Real.pi*b/a^2) * ((1 - (1/2:ℝ)) * Real.exp (s^2*a^2/4)) := by
        unfold C
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)

private theorem profile_quadrature (q : ℂ) (n : ℕ) (hn : 0 < n) :
    ‖profile q - gaussianQuadrature q n‖ ≤ 2 * ‖q‖ * Real.exp ‖q‖ / (n : ℝ) := by
  let f : ℝ → ℂ := fun t => Complex.exp (-(q * (t : ℂ)^2))
  let C := 2 * ‖q‖ * Real.exp ‖q‖
  let x : ℕ → ℝ := fun k => (k : ℝ)/(n : ℝ)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : Continuous f := by unfold f; fun_prop
  have hD (t : ℝ) : HasDerivAt f (-(q * (2 * (t : ℂ))) * f t) t := by
    have hp : HasDerivAt (fun u : ℂ => -(q*u^2)) (-(q*(2*(t : ℂ)))) (t : ℂ) := by
      have hh : HasDerivAt (fun u : ℂ => u^2) (2*(t : ℂ)) (t : ℂ) := by
        simpa using hasDerivAt_pow 2 (t : ℂ)
      exact (hh.const_mul q).neg
    have hh := (((Complex.hasDerivAt_exp _).comp (t : ℂ) hp).comp_ofReal)
    simpa only [f, Function.comp_def, mul_comm (Complex.exp _)] using hh
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖-(q * (2 * (t : ℂ))) * f t‖ ≤ C := by
    intro t ht
    have hnorm : ‖-(q * (t : ℂ)^2)‖ ≤ ‖q‖ := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg ht.1, show ‖f t‖ = Real.exp (-(q*(t : ℂ)^2)).re from Complex.norm_exp _]
    have he := Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hnorm)
    dsimp [C]
    calc
      _ ≤ (‖q‖ * (2*1)) * Real.exp ‖q‖ := mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (norm_nonneg _))
        he (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = 1 := div_self hN.ne'
  have hstep (k : ℕ) : x (k+1) - x k = 1/(n : ℝ) := by
    dsimp [x]
    push_cast
    ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := x) (n := n)
    (fun k _ => hc.intervalIntegrable (x k) (x (k+1)))
  rw [hx0, hxn] at hsum
  have hQ : gaussianQuadrature q n =
      ∑ k ∈ Finset.range n, ∫ _ : ℝ in x k..x (k+1), f (x k) := by
    unfold gaussianQuadrature
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const, hstep, Complex.real_smul]
    unfold f x
    push_cast
    ring
  change ‖(∫ t : ℝ in 0..1, f t) - gaussianQuadrature q n‖ ≤ _
  rw [← hsum, hQ, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖(∫ t in x k..x (k+1), f t) -
        ∫ _ : ℝ in x k..x (k+1), f (x k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (C / (n : ℝ)) * (1/(n : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hxL : 0 ≤ x k := by unfold x; positivity
      have hxR : x (k+1) ≤ 1 := by
        unfold x
        apply (div_le_one hN).2
        exact_mod_cast Nat.succ_le_of_lt hk'
      have hle : x k ≤ x (k+1) := by
        have h := hstep k
        linarith [show 0 ≤ 1/(n : ℝ) by positivity]
      rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      have hineq : ∀ t ∈ uIoc (x k) (x (k+1)), ‖f t - f (x k)‖ ≤ C/(n : ℝ) := by
        intro t ht
        rw [uIoc_of_le hle] at ht
        have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ => (hD t).hasDerivWithinAt) hb ⟨hxL, hle.trans hxR⟩
          ⟨hxL.trans ht.1.le, ht.2.trans hxR⟩
        rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le)] at hm
        refine hm.trans ?_
        rw [div_eq_mul_one_div, ← hstep k]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by unfold C; positivity)
      simpa [hstep, abs_of_pos (show 0 < 1 / (n : ℝ) by positivity)] using
        intervalIntegral.norm_integral_le_of_norm_le_const hineq
    _ = _ := by
      simp [Finset.sum_const, C]
      field_simp

private theorem gaussian_charge_integrable (b a : ℝ) (ha : 0 < a) :
    Integrable (gaussianCharge b a) := by
  let f := gaussianCharge b a
  have hg : Integrable (fun x : ℝ => Real.exp (-(a^2*x^2))) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq (sq_pos_of_pos ha)
  let e := Complex.measurableEquivRealProd.symm
  have hc : Integrable (fun z : ℂ => Real.exp (-(a^2*‖z‖^2))) := by
    apply (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb e.measurableEmbedding).1
    rw [Measure.volume_eq_prod]
    convert hg.mul_prod hg using 1
    ext p
    change Real.exp (-(a^2*‖e p‖^2)) = _
    rw [Complex.sq_norm, Complex.normSq_apply, ← Real.exp_add]
    change Real.exp (-(a^2*(p.1*p.1+p.2*p.2))) = _
    congr 1
    ring
  apply ((WithLp.volume_preserving_toLp ℂ ℝ).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ℂ × ℝ)).measurableEmbedding).1
  rw [Measure.volume_eq_prod]
  convert (hc.mul_prod hg).const_mul b using 1
  ext p
  change gaussianCharge b a (WithLp.toLp 2 p) = _
  rw [gaussianCharge, coordinates_norm, ← Real.exp_add]
  congr 2
  ring

private theorem gaussian_neutral_instability (ε M s : ℝ) (hε : 0 < ε) (hM : 0 < M) (hs : 0 < s) :
    ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
      Integrable (neutralCharge b a s) ∧ (∫ p, neutralCharge b a s p) = 0 ∧
      (∀ p : Space, |neutralCharge b a s p| ≤ ε) ∧
      (∀ p : Space, |potential (neutralCharge b a s) p| ≤ ε) ∧
      M < ‖((2 * Real.pi * b / a ^ 2 : ℝ) : ℂ) *
        (profile (-(((a * s : ℝ) : ℂ)^2)) - profile ((3 * (a*s)^2 : ℝ) : ℂ))‖ := by
  obtain ⟨b, a, hb, ha, hd, hv, hg⟩ := gaussian_instability (ε/2) (M+ε/2) s
    (by positivity) (by positivity) hs
  let c := point (2*s) 0 0
  let f := gaussianCharge b a
  have hf : Integrable f := gaussian_charge_integrable b a ha
  have hm := measurePreserving_add_right (volume : Measure Space) (-c)
  have hfc : Integrable (fun p : Space => f (p - c)) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using (hm.integrable_comp hf.aestronglyMeasurable).2 hf
  have heq : (∫ p, f (p-c)) = ∫ p, f p := by
    simpa only [sub_eq_add_neg] using hm.integral_comp (Homeomorph.addRight (-c)).measurableEmbedding f
  refine ⟨b, a, hb, ha, hf.sub hfc, ?_, ?_, ?_, ?_⟩
  · change (∫ p, f p - f (p-c)) = 0
    rw [integral_sub hf hfc, heq, sub_self]
  · intro p
    exact (abs_sub _ _).trans (by linarith [hd p, hd (p-c)])
  · intro p
    have h₁ := (gaussian_scaled b a ha 0 p).1
    simp only [sub_zero] at h₁
    have h₂ := (gaussian_scaled b a ha c p).1
    have htrans : potential (fun t => f (t-c)) p = potential f (p-c) := by
      unfold potential
      have hh : (fun t : Space => f (t-c) / ‖p-t‖) =
          (fun t : Space => f t / ‖p-c-t‖) ∘ (fun t => t + -c) := by
        ext t
        simp [← sub_eq_add_neg]
      rw [hh]
      exact hm.integral_comp (Homeomorph.addRight (-c)).measurableEmbedding (fun t : Space => f t / ‖p-c-t‖)
    change |∫ t, (f t - f (t-c))/‖p-t‖| ≤ ε
    simp_rw [sub_div]
    rw [integral_sub h₁ h₂]
    change |potential f p - potential (fun t => f (t-c)) p| ≤ ε
    rw [htrans]
    exact (abs_sub _ _).trans (by linarith [hv p, hv (p-c)])
  · let K : ℂ := ((2 * Real.pi * b / a^2 : ℝ) : ℂ)
    let y := point (Real.sqrt 3*s) 0 0
    have hq : a^2*‖y‖^2 = 3*(a*s)^2 := by
      unfold y
      rw [point_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hh := (gaussian_scaled b a ha 0 y).2
    simp only [sub_zero, hq] at hh
    have hsmall : ‖K * profile ((3 * (a*s)^2 : ℝ) : ℂ)‖ ≤ ε/2 := by
      rw [← hh, Complex.norm_real, Real.norm_eq_abs]
      exact hv y
    rw [mul_sub]
    have ht := norm_le_norm_sub_add (K * profile (-(((a*s : ℝ) : ℂ)^2)))
      (K * profile ((3 * (a*s)^2 : ℝ) : ℂ))
    linarith

end OMA.GaussianPotential

open OMA.GaussianPotential in
theorem OMA.solution : type_of% @OMA.S_mo_130484.main := by
  refine ⟨⟨profile, profile_differentiable, fun _ => rfl, profile_quadrature, ?_, ?_, extension_real, ?_, ?_,
    gaussian_mixture, gaussian_instability, gaussian_neutral_instability⟩, kernel_integrable, kernel_limit, ?_,
    exponential_eval, exp_not_real_analytic, exp_differentiable, exp_formula, exp_bounded, exp_principal_bounded,
    exp_second_unbounded, exp_branches, zero_transverse_radius, exp_branch_points⟩
  · intro x y z
    have h := (gaussian_eval 1 (by norm_num) (point x y z)).2
    rw [point_sq] at h
    norm_num at h
    rw [show (x : ℂ)^2 + (y : ℂ)^2 + (z : ℂ)^2 =
      ((x^2+y^2+z^2 : ℝ) : ℂ) by push_cast; rfl, profile_cast, h]
    field_simp
  · intro w
    have h := shifted_sq_analytic 1 0 0 0 w
    exact (profile_differentiable.analyticAt _).comp (by simpa using h)
  · intro s
    simpa [extension, mul_pow, Complex.I_sq, mul_neg] using extension_imag s
  · intro s hs
    simpa [extension, mul_pow, Complex.I_sq, mul_neg] using extension_growth s hs
  · unfold exponentialCharge
    fun_prop
