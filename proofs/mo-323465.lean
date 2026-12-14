import OMAStatements.S_mo_323465

open OMA.S_mo_323465 MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace RieszTest

private noncomputable def W (s : ℝ) (x : V) : ℝ := (1 + ‖x‖ ^ 2) ^ s

private noncomputable def scaled (f : SchwartzMap V ℂ) (r : ℝ) (hr : 0 < r) : SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ V r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv f

private theorem scaled_apply (f : SchwartzMap V ℂ) (r : ℝ) (hr : 0 < r) (x : V) :
    scaled f r hr x = f (r⁻¹ • x) := rfl

private theorem fourier_scaled (f : SchwartzMap V ℂ) (r : ℝ) (hr : 0 < r) (v : V) :
    𝓕 (⇑(scaled f r hr)) v = (r^3) • 𝓕 (⇑f) (r • v) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  convert! Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun x : V => Real.fourierChar (-inner ℝ x (r • v)) • f x) hr.le using 1
  · apply integral_congr_ae
    filter_upwards with x
    simp [scaled_apply, real_inner_smul_left, real_inner_smul_right, hr.ne']
  · simp [V]

private theorem weighted_integrable (s : ℝ) (F : SchwartzMap V ℂ) :
    Integrable (fun x => W s x * ‖F x‖ ^ 2) := by
  let D := SchwartzMap.smulLeftCLM ℂ (fun x : V => F x) F
  let E := SchwartzMap.smulLeftCLM ℂ (W s) D
  have hw : (W s).HasTemperateGrowth := by unfold W; fun_prop
  have hF := F.hasTemperateGrowth
  convert! (E.integrable (μ := (volume : Measure V))).norm using 1
  ext x
  simp [E,D,SchwartzMap.smulLeftCLM_apply_apply, hw, hF, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ W s x by unfold W; positivity), pow_two]

private theorem positive_test : ∃ f : SchwartzMap V ℂ, 0 < ‖riesz 1 f 0‖ := by
  let u : V := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let b : ContDiffBump u := default
  let g : V → ℝ := fun x => ‖x‖^2 * b x
  have hg : HasCompactSupport g := b.hasCompactSupport.mul_left
  let f : SchwartzMap V ℂ := (hg.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (by apply Complex.ofRealCLM.contDiff.comp; exact (contDiff_norm_sq ℝ).mul b.contDiff)
  have H : riesz 1 f 0 = ((∫ x : V, ‖x‖ * b x : ℝ) : ℂ) := by
    rw [riesz, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    change _ * ((‖x‖^2 * b x : ℝ) : ℂ) = _
    simp only [zero_sub, norm_neg, Real.rpow_neg_one, ← Complex.ofReal_mul]
    congr 1
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · field_simp
  have hi : 0 < ∫ x : V, ‖x‖ * b x := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := u)
    · exact continuous_norm.mul b.continuous
    · exact (continuous_norm.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
    · exact fun x => mul_nonneg (norm_nonneg _) b.nonneg
    · have hb := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le); simp [hb,u]
  exact ⟨f, by rw [H, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi]; exact hi⟩



private theorem scaled_potential (f : SchwartzMap V ℂ) (r : ℝ) (hr : 0 < r) :
    riesz 1 (scaled f r hr) 0 = r^2 • riesz 1 f 0 := by
  let K := fun x : V => ((‖x‖⁻¹ : ℝ) : ℂ) * f x
  have hK : riesz 1 f 0 = ∫ x, K x := by simp [riesz,K,Real.rpow_neg_one]
  rw [hK, riesz]
  calc
    _ = ∫ x : V, r⁻¹ • K (r⁻¹ • x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [K, scaled_apply, norm_smul, Real.rpow_neg_one, Real.norm_eq_abs,
        abs_of_pos hr, Complex.real_smul, mul_assoc, mul_left_comm, mul_comm]
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg _ K hr.le, smul_smul]
      congr 1
      simp [V]; field_simp

private theorem scaled_sobolev (f : SchwartzMap V ℂ) (s r : ℝ) (hr : 1 ≤ r) :
    sobolevNorm s (scaled f r (by linarith)) ≤
      Real.sqrt (r^3 * ∫ x : V, W (max s 0) x * ‖𝓕 (⇑f) x‖^2) := by
  have hr0 : 0 < r := by linarith
  let T := fun x : V => W (max s 0) x * ‖𝓕 (⇑f) x‖^2
  have hint : Integrable T := weighted_integrable (max s 0) (𝓕 f)
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ x : V, r^6 * T (r • x) := by
      apply integral_mono_of_nonneg
      · filter_upwards with x; positivity
      · exact (hint.comp_smul hr0.ne').const_mul _
      · filter_upwards with x
        have hbase : 1 + ‖x‖^2 ≤ 1 + ‖r • x‖^2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
          nlinarith [sq_nonneg ‖x‖, mul_nonneg (show 0 ≤ r^2-1 by nlinarith) (sq_nonneg ‖x‖)]
        have hw : (1 + ‖x‖^2)^s ≤ W (max s 0) (r • x) :=
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖x‖]) (le_max_left s 0)).trans
            (Real.rpow_le_rpow (by positivity) hbase (le_max_right s 0))
        rw [fourier_scaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r^3)]
        dsimp [T]
        calc
          _ = (1+‖x‖^2)^s * (r^6 * ‖𝓕 (⇑f) (r • x)‖^2) := by ring
          _ ≤ _ := by simpa only [mul_left_comm] using
            (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ r^6 * ‖𝓕 (⇑f) (r • x)‖^2))
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ T r (hR := hr0.le)]
      simp [V,smul_eq_mul,T]; field_simp

end RieszTest
open RieszTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323465.main) := by
  intro claimed
  obtain ⟨s,C,bound⟩ := claimed 1 (by norm_num) (by norm_num)
  obtain ⟨f,hf⟩ := positive_test
  let a := ‖riesz 1 f 0‖
  let B := ∫ x : V, W (max s 0) x * ‖𝓕 (⇑f) x‖^2
  have hB : 0 ≤ B := integral_nonneg (fun x => mul_nonneg (by unfold W; positivity) (sq_nonneg _))
  let D := max C 1
  have hD : 0 ≤ D := le_trans zero_le_one (le_max_right _ _)
  let r := max 1 (D^2 * B / a^2 + 1)
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  have hh := bound (scaled f r hr0) 0
  rw [scaled_potential, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] at hh
  have hu := scaled_sobolev f s r hr
  have h : r^2*a ≤ D * Real.sqrt (r^3*B) :=
    hh.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hu hD))
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ r^2*a) h
  have hs : r^3 * (r*a^2) ≤ r^3 * (D^2*B) := by
    nlinarith only [hsq, show (D * Real.sqrt (r^3*B))^2 = D^2 * (r^3*B) by
      rw [mul_pow, Real.sq_sqrt (by positivity)]]
  have hsmall := (mul_le_mul_iff_right₀ (by positivity : 0 < r^3)).mp hs
  have hbig : D^2*B/a^2 < r := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have ha : 0 < a := hf
  exact (not_lt_of_ge hsmall) ((div_lt_iff₀ (by positivity : 0 < a^2)).mp hbig)




