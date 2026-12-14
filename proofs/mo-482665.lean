import OMAStatements.S_mo_482665

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform

namespace OMA.S_mo_482665

noncomputable def cutoff : ℝ → ℝ := (Iic (0 : ℝ)).indicator Real.exp

lemma cutoff_integrable : Integrable cutoff :=
  (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_exp_Iic 0)

lemma cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma cutoff_mass : (∫ x, cutoff x) = 1 := by
  rw [cutoff, integral_indicator measurableSet_Iic, integral_exp_Iic_zero]

lemma cutoff_fourier (t : ℝ) :
    (𝓕 (fun x => (cutoff x : ℂ))) (-t / (2 * Real.pi)) = (1 + (t : ℂ) * Complex.I)⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) : -2 * Real.pi * x * (-t / (2 * Real.pi)) = t * x := by
    field_simp [Real.pi_ne_zero]
  trans ∫ x in Iic (0 : ℝ), Complex.exp ((1 + (t : ℂ) * Complex.I) * (x : ℂ))
  · rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [he, smul_eq_mul]
    by_cases hx : x ∈ Iic (0 : ℝ)
    · simp only [cutoff, indicator_of_mem hx, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
      congr 1
      ring
    · simp [cutoff, indicator_of_notMem hx]
  · rw [integral_exp_mul_complex_Iic]
    · simp
    · simp [Complex.mul_re]

lemma cutoff_lower (t : ℝ) (ht : 0 ≤ t) : 1 / (1 + t) ≤ spectrumNorm cutoff t := by
  rw [spectrumNorm, cutoff_fourier, norm_inv, one_div]
  apply inv_anti₀
  · apply norm_pos_iff.mpr
    intro h
    have := congrArg Complex.re h
    simp [Complex.mul_re] at this
  · calc
      ‖1 + (t : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 + t := by simp [Real.norm_eq_abs, abs_of_nonneg ht]

lemma fourier_bound (f : ℝ → ℂ) (w : ℝ) : ‖𝓕 f w‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp, Complex.mul_re]

lemma spectrum_diff {g : ℝ → ℝ} (hg : Integrable g) (t : ℝ) :
    spectrumNorm cutoff t ≤ spectrumNorm g t + ∫ x, ‖g x - cutoff x‖ := by
  let w := -t / (2 * Real.pi)
  let a : ℝ → ℂ := fun x => cutoff x
  let b : ℝ → ℂ := fun x => g x
  have ha : Integrable a := Complex.ofRealCLM.integrable_comp cutoff_integrable
  have hb : Integrable b := Complex.ofRealCLM.integrable_comp hg
  have he : 𝓕 a w - 𝓕 b w = 𝓕 (a - b) w := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
    · simp only [Pi.sub_apply, smul_sub]
    · exact (Real.fourierIntegral_convergent_iff _).2 ha
    · exact (Real.fourierIntegral_convergent_iff _).2 hb
  have h := fourier_bound (a - b) w
  rw [← he] at h
  have hn : (∫ x, ‖(a - b) x‖) = ∫ x, ‖g x - cutoff x‖ := by
    congr 1
    funext x
    change ‖(cutoff x : ℂ) - (g x : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
  rw [hn] at h
  change ‖𝓕 a w‖ ≤ ‖𝓕 b w‖ + _
  have h' := norm_add_le (𝓕 a w - 𝓕 b w) (𝓕 b w)
  rw [sub_add_cancel] at h'
  linarith

lemma objective_lower {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : Admissible T g) : min 1 κ / 2 / (1 + T) ≤ objective κ T g := by
  let E := ∫ x, ‖g x - cutoff x‖
  let B := ∫ t in Ici T, spectrumNorm g t
  have hE : 0 ≤ E := integral_nonneg (fun _ => norm_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  have hs : Icc T (T + 1) ⊆ Ici T := fun _ hx => hx.1
  have hi : IntegrableOn (spectrumNorm g) (Icc T (T + 1)) := hg.2.2.mono_set hs
  have hpoint : ∀ t ∈ Icc T (T + 1), 1 / (2 * (1 + T)) ≤ spectrumNorm g t + E := by
    intro t ht
    have h1 := cutoff_lower t (hT.trans ht.1)
    have h2 := spectrum_diff hg.2.1 t
    have h3 : 1 / (2 * (1 + T)) ≤ 1 / (1 + t) := by
      have : 0 ≤ t := hT.trans ht.1
      apply one_div_le_one_div_of_le (by positivity)
      linarith [ht.2]
    linarith
  have hvol : volume.real (Icc T (T + 1)) = 1 := by
    unfold Measure.real
    rw [Real.volume_Icc, show T + 1 - T = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]
  have heB : 1 / (2 * (1 + T)) ≤ B + E := by
    have hm := setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (hi.add (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))) measurableSet_Icc hpoint
    simp only [Pi.add_apply] at hm
    rw [integral_add hi (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))] at hm
    simp only [setIntegral_const, smul_eq_mul, hvol, one_mul] at hm
    have hmono : (∫ t in Icc T (T + 1), spectrumNorm g t) ≤ B :=
      setIntegral_mono_set hg.2.2 (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hs)
    linarith
  have hmE := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) κ) hE
  have hmB := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) κ) hB
  have hm := mul_le_mul_of_nonneg_left heB (le_min (show (0 : ℝ) ≤ 1 by norm_num) hκ.le)
  change _ ≤ E + κ * B
  calc
    min 1 κ / 2 / (1 + T) = min 1 κ * (1 / (2 * (1 + T))) := by rw [div_div, mul_one_div]
    _ ≤ min 1 κ * (B + E) := hm
    _ ≤ E + κ * B := by nlinarith

lemma cutoff_translate_pos (s : ℝ) (hs : 0 ≤ s) :
    (∫ x, ‖cutoff (x - s) - cutoff x‖) ≤ 2 * s := by
  have he : ∀ x, cutoff (x - s) - cutoff x =
      (Real.exp (-s) - 1) * cutoff x + (Ioc 0 s).indicator (fun x => Real.exp (x - s)) x := by
    intro x
    by_cases h0 : x ≤ 0
    · have h1 : x - s ≤ 0 := by linarith
      simp [cutoff, h0, h1, Real.exp_sub, Real.exp_neg]
      ring
    · by_cases h1 : x ≤ s
      · have h2 : x - s ≤ 0 := by linarith
        simp [cutoff, h0, h2, h1, lt_of_not_ge h0]
      · have h2 : ¬ x - s ≤ 0 := by linarith
        simp [cutoff, h0, h2, h1]
  have hI : Integrable ((Ioc 0 s).indicator (fun x => Real.exp (x - s))) := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [he]
  calc
    _ ≤ ∫ x, ‖(Real.exp (-s) - 1) * cutoff x‖ + ‖(Ioc 0 s).indicator (fun x => Real.exp (x - s)) x‖ :=
      integral_mono ((cutoff_integrable.const_mul (Real.exp (-s) - 1)).add hI).norm
        ((cutoff_integrable.const_mul (Real.exp (-s) - 1)).norm.add hI.norm) (fun _ => norm_add_le _ _)
    _ = (1 - Real.exp (-s)) + (1 - Real.exp (-s)) := by
      rw [integral_add (cutoff_integrable.const_mul (Real.exp (-s) - 1)).norm hI.norm]
      have hexp : Real.exp (-s) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hs)
      simp_rw [norm_mul, Real.norm_eq_abs (Real.exp (-s) - 1), abs_of_nonpos (sub_nonpos.mpr hexp),
        Real.norm_of_nonneg (cutoff_nonneg _)]
      rw [integral_const_mul, cutoff_mass, mul_one]
      have hn (x : ℝ) : ‖(Ioc 0 s).indicator (fun x => Real.exp (x - s)) x‖ =
          (Ioc 0 s).indicator (fun x => Real.exp (x - s)) x :=
        Real.norm_of_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
      simp_rw [hn]
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hs]
      rw [intervalIntegral.integral_comp_sub_right (f := Real.exp), integral_exp]
      simp
    _ ≤ 2 * s := by linarith [Real.add_one_le_exp (-s)]

lemma cutoff_translate (s : ℝ) : (∫ x, ‖cutoff (x - s) - cutoff x‖) ≤ 2 * ‖s‖ := by
  rw [Real.norm_eq_abs]
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using cutoff_translate_pos s hs
  · rw [abs_of_nonpos hs]
    convert cutoff_translate_pos (-s) (neg_nonneg.mpr hs) using 1
    rw [← integral_sub_right_eq_self (fun x => ‖cutoff (x - -s) - cutoff x‖) s]
    simp [sub_neg_eq_add, sub_add_cancel, norm_sub_rev]

noncomputable def smoothCutoff (p : ℝ → ℝ) : ℝ → ℝ :=
  convolution p cutoff (ContinuousLinearMap.mul ℝ ℝ) volume

lemma convolution_error (p : ℝ → ℝ) (hp : Integrable p) (hm : Integrable (fun s => ‖s‖ * ‖p s‖))
    (h1 : (∫ s, p s) = 1) (hp' : Continuous p) (hpc : HasCompactSupport p) :
    (∫ x, ‖smoothCutoff p x - cutoff x‖) ≤ 2 * ∫ s, ‖s‖ * ‖p s‖ := by
  let F := fun z : ℝ × ℝ => p z.2 * (cutoff (z.1 - z.2) - cutoff z.1)
  have hF : Integrable F (volume.prod volume) := by
    have ha := hp.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) cutoff_integrable
    have hb := cutoff_integrable.mul_prod hp
    convert ha.sub hb using 1
    funext z
    simp [F, mul_sub, mul_comm]
  have he (x : ℝ) : smoothCutoff p x - cutoff x = ∫ s, F (x,s) := by
    have ha : Integrable (fun s => p s * cutoff (x - s)) := by
      have := hpc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hp' cutoff_integrable.locallyIntegrable x
      exact this
    have hb := hp.mul_const (cutoff x)
    rw [show (fun s => F (x,s)) = (fun s => p s * cutoff (x - s) - p s * cutoff x) by
      funext s; simp [F, mul_sub]]
    rw [integral_sub ha hb, integral_mul_const, h1, one_mul]
    rfl
  simp_rw [he]
  calc
    _ ≤ ∫ x, ∫ s, ‖F (x,s)‖ := integral_mono hF.integral_prod_left.norm hF.norm.integral_prod_left
      (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ s, ∫ x, ‖F (x,s)‖ := by rw [← integral_prod _ hF.norm, integral_prod_symm _ hF.norm]
    _ ≤ ∫ s, 2 * (‖s‖ * ‖p s‖) := by
      apply integral_mono hF.norm.integral_prod_right (hm.const_mul 2)
      intro s
      simp only [F, norm_mul, integral_const_mul]
      nlinarith [mul_le_mul_of_nonneg_left (cutoff_translate s) (norm_nonneg (p s))]
    _ = _ := integral_const_mul _ _

lemma convolution_weight {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (L : ℝ) (hL : ∀ s < L, p s = 0) :
    ∃ η : ℝ → ℝ, ContDiffOn ℝ ∞ η (Ici 0) ∧ ∀ x, smoothCutoff p x = Real.exp x * η (Real.exp x) := by
  let g := smoothCutoff p
  have hg : ContDiff ℝ ∞ g :=
    hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hp cutoff_integrable.locallyIntegrable
  let c := ∫ s, p s * Real.exp (-s)
  have hsmall : ∀ x ≤ L, g x = Real.exp x * c := by
    intro x hx
    change (∫ s, p s * cutoff (x - s)) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hs : s < L
    · simp [hL s hs]
    · have hxs : x - s ≤ 0 := by linarith
      simp [cutoff, hxs, Real.exp_sub, Real.exp_neg]
      ring
  let η := fun y => if 0 < y then y⁻¹ * g (Real.log y) else c
  have hη : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : 0 < y
    · have hlog : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.mpr hy.ne'
      apply ((contDiffAt_id.inv hy.ne').mul (hg.contDiffAt.comp y hlog)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact if_pos hz
    · have hy' : y < Real.exp L := lt_of_le_of_lt (le_of_not_gt hy) (Real.exp_pos _)
      have hc' : ContDiffAt ℝ ∞ (fun _ : ℝ => c) y := contDiffAt_const
      apply hc'.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hy'] with z hz
      by_cases hz' : 0 < z
      · have hl : Real.log z ≤ L := (Real.log_le_iff_le_exp hz').2 hz.le
        simp [η, hz', hsmall _ hl, Real.exp_log hz', hz'.ne']
      · exact if_neg hz'
  refine ⟨η, hη.contDiffOn, ?_⟩
  intro x
  simp [η, Real.exp_pos, Real.log_exp, (Real.exp_pos x).ne', g]

lemma convolution_fourier (p : ℝ → ℝ) (hp : Integrable p) (w : ℝ) :
    (𝓕 (fun x => (smoothCutoff p x : ℂ))) w = (𝓕 (fun x => (p x : ℂ))) w *
      (𝓕 (fun x => (cutoff x : ℂ))) w := by
  have he : (fun x => (smoothCutoff p x : ℂ)) =
      convolution (fun x => (p x : ℂ)) (fun x => (cutoff x : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext x
    change ((∫ s, p s * cutoff (x - s) : ℝ) : ℂ) = ∫ s, (p s : ℂ) * (cutoff (x - s) : ℂ)
    simp only [← Complex.ofReal_mul]
    symm
    apply integral_ofReal
  rw [he]
  exact Real.fourier_mul_convolution_eq (Complex.ofRealCLM.integrable_comp hp)
    (Complex.ofRealCLM.integrable_comp cutoff_integrable) w

noncomputable def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

lemma bump_eq_one {x : ℝ} (h : ‖x‖ ≤ 1 / 2) : unitBump x = 1 :=
  unitBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, unitBump] using h)

lemma bump_eq_zero {x : ℝ} (h : 1 ≤ ‖x‖) : unitBump x = 0 :=
  unitBump.zero_of_le_dist (by simpa [dist_zero_right, unitBump] using h)

noncomputable def bumpSch (a : ℝ) (ha : a ≠ 0) : SchwartzMap ℝ ℂ := by
  have hc : HasCompactSupport (fun x : ℝ => (unitBump (a * x) : ℂ)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) |a|⁻¹)
    intro x hx
    have h : |a|⁻¹ < ‖x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    have h' : 1 ≤ ‖a * x‖ := by
      rw [norm_mul, Real.norm_eq_abs a, mul_comm]
      exact (inv_le_iff_one_le_mul₀ (abs_pos.mpr ha)).mp h.le
    simp [bump_eq_zero h']
  exact hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (unitBump.contDiff.comp (contDiff_const.mul contDiff_id)))

lemma bumpSch_apply (a : ℝ) (ha : a ≠ 0) (x : ℝ) : bumpSch a ha x = (unitBump (a * x) : ℂ) := rfl

noncomputable def bandBump : SchwartzMap ℝ ℂ := bumpSch 1 one_ne_zero

noncomputable def bandKernel : SchwartzMap ℝ ℂ := 𝓕⁻ bandBump

lemma bandBump_apply (x : ℝ) : bandBump x = (unitBump x : ℂ) := by simp [bandBump, bumpSch_apply]

lemma bandKernel_real (x : ℝ) : ((bandKernel x).re : ℂ) = bandKernel x := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    symm
    have he : bandKernel x = ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * (-x)) * Complex.I) • bandBump y := by
      change ((𝓕⁻ bandBump : SchwartzMap ℝ ℂ) : ℝ → ℂ) x = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    let F := fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * (-x)) * Complex.I) * bandBump y
    have hF : Integrable F := by
      apply (bandBump.integrable (μ := volume)).norm.mono' (by fun_prop)
      filter_upwards [] with y
      simp [F, Complex.norm_exp, Complex.mul_re]
    rw [he]
    change Complex.imCLM (∫ y, F y) = 0
    rw [← Complex.imCLM.integral_comp_comm hF]
    have hodd (y : ℝ) : Complex.imCLM (F (-y)) = -Complex.imCLM (F y) := by
      simp only [F, bandBump_apply, unitBump.neg, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_im,
        mul_zero, Complex.ofReal_re, zero_add, Complex.exp_im]
      simp [Complex.mul_re, Complex.mul_im, neg_mul]
    have hn := Measure.integral_comp_mul_left (fun y => Complex.imCLM (F y)) (-1)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul, hodd, integral_neg] at hn
    linarith

lemma bandKernel_mass : (∫ x, bandKernel x) = 1 := by
  have he : (𝓕 (bandKernel : ℝ → ℂ)) (0 : ℝ) = bandBump 0 := by
    rw [← SchwartzMap.fourier_coe]
    simp [bandKernel]
  rw [Real.fourier_real_eq_integral_exp_smul] at he
  simpa [bandBump_apply, bump_eq_one (by norm_num : ‖(0 : ℝ)‖ ≤ 1 / 2)] using he

lemma fourier_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun x => (a : ℂ) * f (a * x)) w = 𝓕 f (w / a) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  trans (a : ℂ) * ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * (a * x) * (w / a)) * Complex.I) * f (a * x)
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show -2 * Real.pi * (a * x) * (w / a) = -2 * Real.pi * x * w by field_simp [ha.ne']]
    ring
  · rw [Measure.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * (w / a)) * Complex.I) * f x) a]
    rw [abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact_mod_cast ha.ne'

lemma bump_dilate (a : ℝ) (ha : 0 < a) (w : ℝ) :
    (𝓕 (bumpSch a ha.ne')) w = (a : ℂ)⁻¹ * (𝓕 bandBump) (w / a) := by
  have h := fourier_dilate (bandBump : ℝ → ℂ) ha w
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  rw [← h]
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, bandBump_apply, bumpSch_apply]
  simp_rw [show ∀ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * (↑a * ↑(unitBump (a * x))) =
      (a : ℂ) * (Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * ↑(unitBump (a * x))) by intro x; ring,
    integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne'), one_mul]

noncomputable def trim (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
    𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 bandKernel) (𝓕 (bumpSch a ha.ne')))

lemma trim_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    trim a ha x = bandKernel x * (unitBump (a * x) : ℂ) := by
  rw [trim, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have he : (⇑(SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 bandKernel) (𝓕 (bumpSch a ha.ne'))) : ℝ → ℂ) =
      convolution (⇑(𝓕 bandKernel : SchwartzMap ℝ ℂ)) (⇑(𝓕 (bumpSch a ha.ne') : SchwartzMap ℝ ℂ))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext w
    exact SchwartzMap.convolution_apply _ _ _ _
  rw [he, Real.fourier_mul_convolution_eq ((𝓕 bandKernel : SchwartzMap ℝ ℂ).integrable)
    ((𝓕 (bumpSch a ha.ne') : SchwartzMap ℝ ℂ).integrable)]
  rw [← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg]
  rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe]
  simp [bumpSch_apply]

lemma trim_fourier (a : ℝ) (ha : 0 < a) (w : ℝ) :
    (𝓕 (trim a ha)) w = ∫ y, (𝓕 (bumpSch a ha.ne')) (w - y) * bandBump y := by
  simp only [trim, FourierTransform.fourier_fourierInv_eq, SchwartzMap.convolution_apply, bandKernel]
  simp [convolution, mul_comm]

noncomputable def decayWeight (w : ℝ) : ℝ := (1 + w ^ 2)⁻¹

lemma trim_decay (a : ℝ) (ha : 0 < a) (w : ℝ) (hw : 2 ≤ ‖w‖) :
    ‖(𝓕 (trim a ha)) w‖ ≤
      8 * a * (SchwartzMap.seminorm ℝ 2 0 (𝓕 bandBump)) * (∫ y, ‖bandBump y‖) * decayWeight w := by
  let D := SchwartzMap.seminorm ℝ 2 0 (𝓕 bandBump)
  let C := 8 * a * D * decayWeight w
  have hp : ∀ y : ℝ, ‖(𝓕 (bumpSch a ha.ne')) (w - y) * bandBump y‖ ≤ C * ‖bandBump y‖ := by
    intro y
    by_cases hy : 1 ≤ ‖y‖
    · simp [bandBump_apply, bump_eq_zero hy]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb := norm_add_le (w - y) y
      rw [sub_add_cancel] at hb
      have hr : (1 + w ^ 2) ≤ 8 * ‖w - y‖ ^ 2 := by
        have hxy : ‖w‖ ≤ 2 * ‖w - y‖ := by linarith
        have hsq := mul_self_le_mul_self (norm_nonneg w) hxy
        rw [← sq, ← sq, Real.norm_eq_abs w, sq_abs] at hsq
        have h4 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hw
        rw [← sq, ← sq, Real.norm_eq_abs w, sq_abs] at h4
        nlinarith
      have h := (𝓕 bandBump : SchwartzMap ℝ ℂ).norm_pow_mul_le_seminorm ℝ 2 ((w - y) / a)
      change _ ≤ D at h
      rw [norm_div, Real.norm_of_nonneg ha.le, div_pow] at h
      rw [bump_dilate a ha, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      dsimp [C, decayWeight]
      apply (le_div_iff₀ (by positivity : 0 < 1 + w ^ 2)).mpr
      have hpos : 0 ≤ a⁻¹ * ‖(𝓕 bandBump) ((w - y) / a)‖ := by positivity
      calc
        a⁻¹ * ‖(𝓕 bandBump) ((w - y) / a)‖ * (1 + w ^ 2) ≤
          (a⁻¹ * ‖(𝓕 bandBump) ((w - y) / a)‖) * (8 * ‖w - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hr hpos
        _ = (8 * a) * (‖w - y‖ ^ 2 / a ^ 2 * ‖(𝓕 bandBump) ((w - y) / a)‖) := by
          field_simp [ha.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  let F := fun y => (𝓕 (bumpSch a ha.ne')) (w - y) * bandBump y
  have hF : Integrable (fun y => ‖F y‖) := by
    apply ((bandBump.integrable (μ := volume)).norm.const_mul C).mono' (by fun_prop)
    filter_upwards [] with y
    simpa [F, Real.norm_of_nonneg (norm_nonneg _)] using hp y
  rw [trim_fourier]
  calc
    _ ≤ ∫ y, ‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖bandBump y‖ := integral_mono hF ((bandBump.integrable (μ := volume)).norm.const_mul _) hp
    _ = _ := by rw [integral_const_mul]; dsimp [C, D]; ring

lemma real_kernel_normalize (K : SchwartzMap ℝ ℂ) (km : (∫ x, K x) = 1)
    (kr : ∀ x, ((K x).re : ℂ) = K x)
    (b : ContDiffBump (0 : ℝ)) (hb1 : ∀ x, ‖x‖ ≤ 1 / 2 → b x = 1)
    (hb0 : ∀ x, 1 ≤ ‖x‖ → b x = 0)
    (S : (a : ℝ) → 0 < a → SchwartzMap ℝ ℂ) (hS : ∀ a (ha : 0 < a) x,
      S a ha x = K x * (b (a * x) : ℂ))
    (D : ℝ) (hD : 0 ≤ D)
    (hdec : ∀ a (ha : 0 < a) w, 2 ≤ ‖w‖ → ‖(𝓕 (S a ha)) w‖ ≤ a * D * decayWeight w) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧
      (∃ L > 0, ∀ x, L ≤ ‖x‖ → p x = 0) ∧ (∫ x, p x) = 1 ∧
      (∫ x, ‖x‖ * ‖p x‖) ≤ M ∧
      ∀ w : ℝ, 2 ≤ ‖w‖ → ‖(𝓕 (fun x => (p x : ℂ))) w‖ ≤ ε * decayWeight w := by
  let F := fun x : ℝ => ‖x‖ * ‖K x‖
  have hF : Integrable F := by simpa [F] using K.integrable_pow_mul volume 1
  let A := 1 + ∫ x, F x
  have hI : 0 ≤ ∫ x, F x := integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * A, by positivity, ?_⟩
  intro ε hε
  let a := min (1 / (4 * A)) (ε / (2 * (D + 1)))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  let q := fun x => (S a ha x).re
  let k := fun x => (K x).re
  have hk : Integrable k := Complex.reCLM.integrable_comp K.integrable
  have hq : Integrable q := Complex.reCLM.integrable_comp (S a ha).integrable
  have hkm : (∫ x, k x) = 1 := by
    change (∫ x, Complex.reCLM (K x)) = 1
    rw [Complex.reCLM.integral_comp_comm K.integrable, km]
    rfl
  have hqk (x : ℝ) : q x = k x * b (a * x) := by simp [q, k, hS, Complex.mul_re]
  have hkn (x : ℝ) : ‖k x‖ = ‖K x‖ := by rw [← Complex.norm_real, kr]
  have herr : ∀ x, ‖q x - k x‖ ≤ (2 * a) * F x := by
    intro x
    by_cases hx : ‖a * x‖ ≤ 1 / 2
    · rw [hqk, hb1 _ hx, mul_one, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hbx : ‖b (a * x) - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr b.le_one)]
        linarith [b.nonneg (x := a * x)]
      have hx' : 1 ≤ (2 * a) * ‖x‖ := by
        rw [norm_mul, Real.norm_of_nonneg ha.le] at hx
        linarith
      rw [hqk, ← mul_sub_one, norm_mul, hkn]
      change _ ≤ (2 * a) * (‖x‖ * ‖K x‖)
      calc
        _ ≤ ‖K x‖ * 1 := mul_le_mul_of_nonneg_left hbx (norm_nonneg _)
        _ ≤ ((2 * a) * ‖x‖) * ‖K x‖ := by nlinarith [mul_le_mul_of_nonneg_right hx' (norm_nonneg (K x))]
        _ = _ := by ring
  let m := ∫ x, q x
  have hdiff : ‖m - 1‖ ≤ (2 * a) * ∫ x, F x := by
    rw [← hkm, show m = ∫ x, q x by rfl, ← integral_sub hq hk]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [← integral_const_mul]
      exact integral_mono (hq.sub hk).norm (hF.const_mul _) herr)
  have hhalf : (2 * a) * (∫ x, F x) ≤ 1 / 2 := by
    have hle : a ≤ 1 / (4 * A) := min_le_left _ _
    have hle' := (le_div_iff₀ (by positivity)).mp hle
    have hm := mul_le_mul_of_nonneg_left (show (∫ x, F x) ≤ A by dsimp [A]; linarith) (show 0 ≤ 2 * a by positivity)
    linarith
  have hm : 1 / 2 ≤ m := by
    have h := hdiff.trans hhalf
    rw [Real.norm_eq_abs, abs_le] at h
    linarith [h.1]
  have hm0 : 0 < m := by linarith
  let p := fun x => m⁻¹ * q x
  have hpa (x : ℝ) : (p x : ℂ) = (m : ℂ)⁻¹ * S a ha x := by
    have hqreal : (q x : ℂ) = S a ha x := by
      simp only [q, hS, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, Complex.ofReal_mul, kr]
    simp [p, hqreal]
  refine ⟨p, contDiff_const.mul (Complex.reCLM.contDiff.comp ((S a ha).smooth ⊤)),
    ⟨a⁻¹, by positivity, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : 1 ≤ ‖a * x‖ := by
      rw [norm_mul, Real.norm_of_nonneg ha.le, mul_comm]
      exact (inv_le_iff_one_le_mul₀ ha).mp hx
    simp [p, hqk, hb0 _ hx']
  · rw [show (∫ x, p x) = m⁻¹ * m from integral_const_mul _ _, inv_mul_cancel₀ hm0.ne']
  · have hp : ∀ x, ‖x‖ * ‖p x‖ ≤ 2 * F x := by
      intro x
      have hq' : ‖q x‖ ≤ ‖K x‖ := by
        rw [hqk, norm_mul, hkn]
        have hb : ‖b (a * x)‖ ≤ 1 := by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (norm_nonneg (K x))
      have hs : m⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hm0).mpr (by linarith)
      have hn : ‖p x‖ ≤ 2 * ‖K x‖ := by
        rw [show p x = m⁻¹ * q x by rfl, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hm0.le)]
        exact mul_le_mul hs hq' (norm_nonneg _) (by norm_num)
      change _ ≤ 2 * (‖x‖ * ‖K x‖)
      simpa only [mul_left_comm ‖x‖ 2] using mul_le_mul_of_nonneg_left hn (norm_nonneg x)
    have hi : Integrable (fun x => ‖x‖ * ‖p x‖) := by
      apply (hF.const_mul 2).mono' (by dsimp [p,q]; fun_prop)
      filter_upwards [] with x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hp x
    calc
      _ ≤ ∫ x, 2 * F x := integral_mono hi (hF.const_mul 2) hp
      _ ≤ _ := by rw [integral_const_mul]; dsimp [A]; linarith
  · intro w hw
    have he : (𝓕 (fun x => (p x : ℂ))) w = (m : ℂ)⁻¹ * (𝓕 (S a ha)) w := by
      simp only [hpa, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have hs : m⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hm0).mpr (by linarith)
    have hε' : 2 * a * D ≤ ε := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp (min_le_right (1 / (4 * A)) (ε / (2 * (D + 1))))
      nlinarith
    have hw' : 0 ≤ decayWeight w := by unfold decayWeight; positivity
    calc
      _ ≤ 2 * (a * D * decayWeight w) := mul_le_mul hs (hdec a ha w hw) (norm_nonneg _) (by norm_num)
      _ = (2 * a * D) * decayWeight w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε' hw'

lemma kernels : ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧
      (∃ L > 0, ∀ x, L ≤ ‖x‖ → p x = 0) ∧ (∫ x, p x) = 1 ∧
      (∫ x, ‖x‖ * ‖p x‖) ≤ M ∧
      ∀ w : ℝ, 2 ≤ ‖w‖ → ‖(𝓕 (fun x => (p x : ℂ))) w‖ ≤ ε * decayWeight w := by
  let d := SchwartzMap.seminorm ℝ 2 0 (𝓕 bandBump)
  let L := ∫ y, ‖bandBump y‖
  have hd : 0 ≤ d := (mul_nonneg (pow_nonneg (norm_nonneg (0 : ℝ)) 2) (norm_nonneg _)).trans
    ((𝓕 bandBump : SchwartzMap ℝ ℂ).norm_pow_mul_le_seminorm ℝ 2 0)
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  apply real_kernel_normalize bandKernel bandKernel_mass bandKernel_real unitBump (fun _ => bump_eq_one)
    (fun _ => bump_eq_zero) trim trim_apply (8 * d * L) (by positivity)
  intro a ha w hw
  convert trim_decay a ha w hw using 1
  dsimp [d, L]
  ring

set_option maxHeartbeats 800000 in
lemma objective_upper (κ : ℝ) (hκ : 0 < κ) : ∃ C > 0, ∀ T ≥ 0,
      ∃ g, Admissible T g ∧ objective κ T g ≤ C / (1 + T) := by
  obtain ⟨M, hM, hkernel⟩ := kernels
  let D := ∫ x, decayWeight x
  have hD : 0 ≤ D := integral_nonneg (fun _ => by unfold decayWeight; positivity)
  have hpi := Real.pi_pos
  refine ⟨2 + 16 * Real.pi * M + κ * D, by positivity, ?_⟩
  intro T hT
  have hT1 : 0 < 1 + T := by positivity
  by_cases ht : T ≤ 1
  · have hz : spectrumNorm (0 : ℝ → ℝ) = 0 := by
      funext t
      simp [spectrumNorm, Real.fourier_eq]
    refine ⟨0, ⟨⟨0, contDiff_const.contDiffOn, by simp⟩, integrable_zero _ _ _, ?_⟩, ?_⟩
    · rw [hz]; exact integrable_zero _ _ _
    · change (∫ x, ‖0 - cutoff x‖) + κ * (∫ x in Ici T, spectrumNorm 0 x) ≤ _
      simp_rw [hz, zero_sub, norm_neg, Real.norm_of_nonneg (cutoff_nonneg _)]
      simp only [Pi.zero_apply, integral_zero, mul_zero, add_zero, cutoff_mass]
      apply (le_div_iff₀ hT1).mpr
      linarith [show 0 ≤ 16 * Real.pi * M by positivity, mul_nonneg hκ.le hD]
  have hT' : 0 < T := by linarith
  let a := T / (4 * Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  let ε := ((1 + T)^2)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨p, hp, ⟨L, hL, hpL⟩, hp1, hpM, hpf⟩ := hkernel ε hε
  let P : ℝ → ℝ := fun x => a * p (a * x)
  have hP : ContDiff ℝ ∞ P := contDiff_const.mul (hp.comp (contDiff_const.mul contDiff_id))
  have hPL : ∀ x : ℝ, L / a ≤ ‖x‖ → P x = 0 := by
    intro x hx
    have hx' := (div_le_iff₀ ha).mp hx
    rw [mul_comm ‖x‖ a, ← Real.norm_of_nonneg ha.le, ← norm_mul] at hx'
    simp [P, hpL _ hx']
  have hcP : HasCompactSupport P := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (L / a))
    intro x hx
    apply hPL
    exact (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).le
  have hiP : Integrable P := hP.continuous.integrable_of_hasCompactSupport hcP
  have hmP : Integrable (fun x => ‖x‖ * ‖P x‖) := by
    have hc : HasCompactSupport (fun x => ‖x‖ * ‖P x‖) := by
      apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (L / a))
      intro x hx
      have h := hPL x (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).le
      simp [h]
    exact (continuous_norm.mul hP.continuous.norm).integrable_of_hasCompactSupport hc
  have hPmass : (∫ x, P x) = 1 := by
    dsimp [P]
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul, hp1,
      mul_one, mul_inv_cancel₀ ha.ne']
  have hPmom : (∫ x, ‖x‖ * ‖P x‖) ≤ M / a := by
    have he (x : ℝ) : ‖x‖ * ‖P x‖ = ‖(a * x)‖ * ‖p (a * x)‖ := by
      simp only [P, norm_mul]
      ring
    simp_rw [he]
    rw [Measure.integral_comp_mul_left (fun x : ℝ => ‖x‖ * ‖p x‖), abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hpM (inv_nonneg.mpr ha.le)
  let g := smoothCutoff P
  have hg : Integrable g := hiP.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) cutoff_integrable
  have hgweight := convolution_weight hP hcP (-(L / a)) (fun s hs => hPL s (by
    rw [Real.norm_eq_abs]; linarith [neg_le_abs s]))
  have hgerror := (convolution_error P hiP hmP hPmass hP.continuous hcP).trans
    (mul_le_mul_of_nonneg_left hPmom (by norm_num : (0 : ℝ) ≤ 2))
  have hcPc : HasCompactSupport (fun x => (P x : ℂ)) := hcP.comp_left (g := Complex.ofReal) (by simp)
  let Q := hcPc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hP)
  have hfour : ∀ t, spectrumNorm g t = ‖(𝓕 Q) (-t / (2 * Real.pi)) * (1 + (t : ℂ) * Complex.I)⁻¹‖ := by
    intro t
    dsimp [spectrumNorm, g]
    rw [convolution_fourier P hiP, cutoff_fourier, SchwartzMap.fourier_coe]
    rfl
  have hmeas : AEStronglyMeasurable (spectrumNorm g) (volume.restrict (Ici T)) := by
    rw [show spectrumNorm g = (fun t : ℝ => ‖(𝓕 Q) (-t / (2 * Real.pi)) * (1 + (t : ℂ) * Complex.I)⁻¹‖) from funext hfour]
    apply Continuous.aestronglyMeasurable
    apply Continuous.norm
    apply Continuous.mul
    · exact (𝓕 Q : SchwartzMap ℝ ℂ).continuous.comp (by fun_prop)
    · apply Continuous.inv₀ (by fun_prop)
      intro t h
      have hr := congrArg Complex.re h
      simp [Complex.mul_re] at hr
  let B := fun t : ℝ => ε * decayWeight ((-2 / T) * t)
  have hBne : (-2 / T : ℝ) ≠ 0 := div_ne_zero (by norm_num) hT'.ne'
  have hBi : Integrable B := (integrable_inv_one_add_sq.comp_mul_left' hBne).const_mul ε
  have hBb : ∀ t, 0 ≤ B t := fun _ => by dsimp [B, decayWeight]; positivity
  have hpt : ∀ t ∈ Ici T, spectrumNorm g t ≤ B t := by
    intro t ht'
    have hscale : (-t / (2 * Real.pi)) / a = (-2 / T) * t := by dsimp [a]; field_simp [hT'.ne', hpi.ne']; ring
    have hnorm : 2 ≤ ‖(-2 / T) * t‖ := by
      rw [Real.norm_eq_abs]
      have hle : (2:ℝ) ≤ - ((-2/T)*t) := by
        rw [show - ((-2 / T) * t) = (2 * t) / T by ring, le_div_iff₀ hT']
        change T ≤ t at ht'
        linarith
      exact hle.trans (neg_le_abs _)
    dsimp [spectrumNorm, g]
    rw [convolution_fourier P hiP, norm_mul]
    have hcut := fourier_bound (fun x => (cutoff x : ℂ)) (-t / (2 * Real.pi))
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg _), cutoff_mass] at hcut
    refine (mul_le_mul_of_nonneg_left hcut (norm_nonneg _)).trans ?_
    rw [mul_one, show (fun x => (P x : ℂ)) = (fun x => (a : ℂ) * (p (a * x) : ℂ)) by funext x; simp [P],
      fourier_dilate (fun x : ℝ => (p x : ℂ)) ha (-t / (2 * Real.pi)), hscale]
    exact hpf _ hnorm
  have hspec : IntegrableOn (spectrumNorm g) (Ici T) := by
    apply hBi.integrableOn.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht'
    rw [Real.norm_of_nonneg (show 0 ≤ spectrumNorm g t from norm_nonneg _)]
    exact hpt t ht'
  have hBint : (∫ t, B t) = ε * (T / 2) * D := by
    dsimp [B]
    rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, show |(-2 / T)⁻¹| = T / 2 by
      rw [inv_div, abs_div, abs_of_pos hT', abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]]
    change ε * (T / 2 * D) = _
    ring
  have hgtail : (∫ t in Ici T, spectrumNorm g t) ≤ D / (1 + T) := by
    calc
      _ ≤ ∫ t in Ici T, B t := setIntegral_mono_on hspec hBi.integrableOn measurableSet_Ici hpt
      _ ≤ ∫ t, B t := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hBb) hBi
      _ = ε * (T / 2) * D := hBint
      _ ≤ _ := by
        rw [div_eq_mul_inv D, mul_comm D]
        apply mul_le_mul_of_nonneg_right _ hD
        calc
          ε * (T / 2) ≤ ε * (1 + T) := mul_le_mul_of_nonneg_left (by linarith) hε.le
          _ = _ := by dsimp [ε]; field_simp
  refine ⟨g, ⟨hgweight, hg, hspec⟩, ?_⟩
  have hge : (∫ x, ‖g x - cutoff x‖) ≤ (16 * Real.pi * M) / (1 + T) := by
    refine hgerror.trans ?_
    dsimp [a]
    apply (le_div_iff₀ hT1).mpr
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ Real.pi * M by positivity) (show 0 ≤ T - 1 by linarith)]
  change (∫ x, ‖g x - cutoff x‖) + κ * (∫ t in Ici T, spectrumNorm g t) ≤ _
  have htail := mul_le_mul_of_nonneg_left hgtail hκ.le
  rw [← mul_div_assoc] at htail
  rw [add_div, add_div]
  linarith [show 0 ≤ 2 / (1 + T) by positivity]

end OMA.S_mo_482665

open OMA.S_mo_482665

theorem OMA.solution : type_of% @OMA.S_mo_482665.main := by
  intro κ hκ
  obtain ⟨C, hC, hupper⟩ := objective_upper κ hκ
  refine ⟨min 1 κ / 2, C, div_pos (lt_min (by norm_num) hκ) (by norm_num), hC, ?_⟩
  intro T hT
  obtain ⟨g, hg, hgC⟩ := hupper T hT
  let S := {v : ℝ | ∃ f, Admissible T f ∧ v = objective κ T f}
  have hmem : objective κ T g ∈ S := ⟨g, hg, rfl⟩
  have hlo : ∀ v ∈ S, min 1 κ / 2 / (1 + T) ≤ v := by
    rintro v ⟨f, hf, rfl⟩
    exact objective_lower hκ hT hf
  change _ ≤ sInf S ∧ sInf S ≤ _
  exact ⟨le_csInf ⟨_, hmem⟩ hlo, (csInf_le ⟨_, hlo⟩ hmem).trans hgC⟩