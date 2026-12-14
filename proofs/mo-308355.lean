import OMAStatements.S_mo_308355

open MeasureTheory Set Real FourierTransform

namespace OMA.Helper
open OMA.S_mo_308355

lemma cov (φ : ℝ → ℝ) : Integrable (fun t => exp t * φ (exp t)) ↔ IntegrableOn φ (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) (f := exp) (f' := exp)
    MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn φ
  rw [image_univ, range_exp] at h
  rw [h, integrableOn_univ]
  simp [abs_of_pos (exp_pos _)]

lemma norm_liftLog (f : ℝ → ℂ) (t : ℝ) : ‖liftLog f t‖ ^ 2 = exp t * ‖f (exp t)‖ ^ 2 := by
  rw [liftLog, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sq_sqrt (exp_pos t).le]

lemma memLp_iff (f : ℝ → ℂ) (hf : AEStronglyMeasurable (liftLog f)) :
    MemLp (liftLog f) 2 ↔ IntegrableOn (fun r => ‖f r‖ ^ 2) (Ioi 0) := by
  rw [memLp_two_iff_integrable_sq_norm hf, ← cov]
  simp only [norm_liftLog]

lemma exists_mellin_iff (f : ℝ → ℂ) : (∃ F, mellin f F) ↔ MemLp (liftLog f) 2 := by
  constructor
  · rintro ⟨F, g, hg, -⟩
    exact (Lp.memLp g).ae_eq hg.symm
  · intro h
    exact ⟨_, h.toLp _, (h.coeFn_toLp).symm, rfl⟩

lemma liftLog_meas (f : ℝ → ℂ) (hf : Measurable f) : Measurable (liftLog f) := by
  unfold liftLog
  have := hf.comp measurable_exp
  fun_prop

noncomputable def unlift (g : ℝ → ℂ) (r : ℝ) : ℂ := ((√r : ℝ) : ℂ)⁻¹ * g (log r)

lemma liftLog_unlift (g : ℝ → ℂ) : liftLog (unlift g) = g := by
  funext t
  have : ((√(exp t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (exp_pos t)).ne'
  simp [liftLog, unlift, log_exp, this]

lemma unlift_meas (g : ℝ → ℂ) (hg : Measurable g) : Measurable (unlift g) := by
  unfold unlift
  have := hg.comp measurable_log
  fun_prop

lemma pt (f : ℝ → ℂ) (t ξ : ℝ) : Complex.exp ↑t * (Complex.exp ↑t ^ (-1 / 2 + Complex.I * (2 * ↑π * ↑ξ)) * f (rexp t)) =
    𝐞 (ξ * t) • (↑√(rexp t) * f (rexp t)) := by
  have e1 : ∀ z : ℂ, Complex.exp ↑t ^ z = Complex.exp (↑t * z) := by
    intro z
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  have e2 : ((√(rexp t) : ℝ) : ℂ) = Complex.exp (t / 2) := by
    rw [show rexp t = rexp (t / 2) ^ 2 by rw [← exp_nat_mul]; ring_nf, Real.sqrt_sq (exp_pos _).le]
    push_cast; ring_nf
  rw [e1, e2, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have e3 : Complex.exp ↑t * Complex.exp (↑t * (-1 / 2 + Complex.I * (2 * ↑π * ↑ξ))) =
      Complex.exp (↑(2 * π * (ξ * t)) * Complex.I) * Complex.exp (↑t / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, e3, mul_assoc]

lemma part1_pt (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ) (h : liftLog f = (g : ℝ → ℂ)) (ξ : ℝ) :
    (√(2 * π) : ℂ) * integralM f (2 * π * ξ) = (𝓕⁻ (g : ℝ → ℂ)) ξ := by
  have h2 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.2 (by positivity)).ne'
  rw [integralM, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, Real.fourierInv_eq]
  rw [← range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn, Measure.restrict_univ]
  congr 1; funext t
  rw [← h]
  simpa [kernel, liftLog, abs_of_pos (exp_pos _)] using pt f t ξ

lemma inv_not_int : ¬ IntegrableOn (fun r : ℝ => (1 + r)⁻¹) (Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioi 1) := by
    refine Integrable.mono' ((h.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2)
      (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_))
    intro r hr
    have hr' : (1 : ℝ) < r := hr
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    field_simp
    linarith
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).1 h1
  norm_num at this

lemma sq_int : IntegrableOn (fun r : ℝ => (1 + r)⁻¹ * (1 + r)⁻¹) (Ioi 0) := by
  have h := (integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (r := 2)
    (by norm_num)).integrableOn (s := Ioi 0)
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr' : (0 : ℝ) < r := hr
  simp only [Real.norm_eq_abs, abs_of_pos hr']
  rw [Real.rpow_neg (by positivity), ← mul_inv]
  norm_cast
  ring

end OMA.Helper

open OMA.S_mo_308355 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_308355.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hfg F
    have hG : liftLog f =ᵐ[volume] ((g.toLp 2 : H) : ℝ → ℂ) := by
      rw [hfg]; exact (SchwartzMap.coeFn_toLp g 2 volume).symm
    have hT : ((𝓕⁻ (g.toLp 2 : H) : H) : ℝ → ℂ) =ᵐ[volume]
        (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
      rw [SchwartzMap.toLp_fourierInv_eq]
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ g) 2 volume] with ξ hξ
      rw [hξ, part1_pt f g hfg ξ, SchwartzMap.fourierInv_coe]
    constructor
    · rintro ⟨g', hg', rfl⟩
      have : g' = (g.toLp 2 : H) := Lp.ext (hg'.symm.trans hG)
      subst this
      exact hT
    · intro hF
      refine ⟨g.toLp 2, hG, Lp.ext (hT.trans hF.symm)⟩
  · intro f hf
    rw [exists_mellin_iff, memLp_iff _ (liftLog_meas f hf).aestronglyMeasurable]
    simp [weighted, hf]
  · rintro f ⟨hf, hi⟩
    rw [exists_mellin_iff, memLp_iff _ (liftLog_meas f hf).aestronglyMeasurable]
    refine Integrable.mono' hi (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_))
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · intro F
    constructor
    · rintro ⟨f, ⟨hf, hi⟩, g, hg, rfl⟩
      rw [fourier_fourierInv_eq]
      have h1 : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) := by
        refine Integrable.mono' hi (by fun_prop)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_))
        intro r hr
        have hr' : (0 : ℝ) < r := hr
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [← cov] at h1
      refine h1.congr ?_
      filter_upwards [hg] with t ht
      rw [← ht, norm_liftLog]
    · intro hI
      set g : H := 𝓕 F
      have hgm : Measurable (g : ℝ → ℂ) := (Lp.stronglyMeasurable g).measurable
      refine ⟨unlift g, ⟨unlift_meas _ hgm, ?_⟩, g, by rw [liftLog_unlift], fourierInv_fourier_eq F⟩
      have hm : MemLp (liftLog (unlift g)) 2 := by rw [liftLog_unlift]; exact Lp.memLp g
      have h0 := (memLp_iff _ hm.1).1 hm
      have h1 : IntegrableOn (fun r => r * ‖unlift g r‖ ^ 2) (Ioi 0) := by
        rw [← cov]
        refine hI.congr (Filter.Eventually.of_forall fun t => ?_)
        simp only
        rw [← norm_liftLog, liftLog_unlift]
      refine (h0.add h1).congr_fun (fun r _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  · refine ⟨fun r => (((√(1 + r))⁻¹ : ℝ) : ℂ), ⟨by fun_prop, ?_⟩, ?_⟩
    · refine sq_int.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr' : (0 : ℝ) < r := hr
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        sq_sqrt (by linarith : (0:ℝ) ≤ 1 + r)]
    · rw [exists_mellin_iff, memLp_iff _ (liftLog_meas _ (by fun_prop)).aestronglyMeasurable]
      intro h
      apply inv_not_int
      refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr' : (0 : ℝ) < r := hr
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        sq_sqrt (by linarith : (0:ℝ) ≤ 1 + r)]
  · intro F
    set g : H := 𝓕 F
    have hgm : Measurable (g : ℝ → ℂ) := (Lp.stronglyMeasurable g).measurable
    refine ⟨unlift g, ⟨unlift_meas _ hgm, ?_⟩, g, by rw [liftLog_unlift], fourierInv_fourier_eq F⟩
    have hm : MemLp (liftLog (unlift g)) 2 := by rw [liftLog_unlift]; exact Lp.memLp g
    have h0 := (memLp_iff _ hm.1).1 hm
    have hu := unlift_meas _ hgm
    refine Integrable.mono' h0 (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_))
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
