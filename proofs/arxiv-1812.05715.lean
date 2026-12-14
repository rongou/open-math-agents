import OMAStatements.S_arxiv_1812_05715
import Mathlib

namespace OMAX
open Filter MeasureTheory Set Complex OMA.S_arxiv_1812_05715
open scoped Topology Real

noncomputable def γ0 : ℝ → ℂ := fun t => circleMap (2 * I) 1 (2 * π * t)

lemma im_ge (w : ℂ) (h : dist w (2 * I) ≤ 1) : 1 ≤ w.im := by
  have h1 := Complex.abs_im_le_norm (w - 2 * I)
  rw [dist_eq] at h
  simp at h1
  have := (abs_le.1 (h1.trans h)).1
  linarith

lemma hasDeriv (t : ℝ) : HasDerivAt γ0 ((2 * π) • (circleMap 0 1 (2 * π * t) * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact (hasDerivAt_circleMap (2 * I) 1 (2 * π * t)).scomp t h1

lemma norm_deriv (t : ℝ) : ‖deriv γ0 t‖ = 2 * π := by
  rw [(hasDeriv t).deriv]
  simp [norm_smul, Real.pi_pos.le, abs_of_pos Real.pi_pos]

lemma curve : IsInteriorCurve γ0 := by
  refine ⟨?_, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((contDiff_circleMap _ _).comp (contDiff_const.mul contDiff_id)).contDiffOn
  · simp [γ0, circleMap, Complex.exp_two_pi_mul_I]
  · intro s hs t ht h
    simp only [γ0, circleMap] at h
    have h' : Complex.exp (↑(2 * π * s) * I) = Complex.exp (↑(2 * π * t) * I) := by
      simpa using h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    have := congrArg Complex.im hn
    simp at this
    have key : (s - t - n) * (2 * π) = 0 := by linarith
    rcases mul_eq_zero.1 key with h0 | h0
    · have h1 : (n:ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
      have h2 : (-1:ℝ) < n := by linarith [hs.1, hs.2, ht.1, ht.2]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      have : n = 0 := by omega
      subst this
      simp at h0
      linarith
    · nlinarith [Real.pi_pos]
  · intro t _
    show 0 < (γ0 t).im
    have := im_ge (γ0 t) (le_of_eq (circleMap_mem_sphere (2 * I) zero_le_one _))
    linarith
  · intro t _ h
    have := norm_deriv t
    rw [h] at this
    norm_num [Real.pi_ne_zero] at this

lemma mean (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f upperHalfPlane) :
    f (2 * I) = ∫ t in (0:ℝ)..1, f (γ0 t) := by
  have hsub : closure (Metric.ball (2 * I) 1) ⊆ upperHalfPlane := by
    rw [closure_ball _ one_ne_zero]
    intro w hw
    have := im_ge w hw
    show 0 < w.im
    linarith
  have hd : DiffContOnCl ℂ f (Metric.ball (2 * I) 1) := (hf.mono hsub).diffContOnCl
  have h := hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self one_pos)
  simp only [circleIntegral] at h
  have hc : ∀ θ : ℝ, deriv (circleMap (2 * I) 1) θ • ((circleMap (2 * I) 1 θ - 2 * I)⁻¹ •
      f (circleMap (2 * I) 1 θ)) = I * f (circleMap (2 * I) 1 θ) := by
    intro θ
    have hne : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul]
    field_simp
  simp only [hc, intervalIntegral.integral_const_mul] at h
  have h2 : ∫ t in (0:ℝ)..1, f (γ0 t) =
      (2 * π)⁻¹ • ∫ x in (2 * π * 0)..(2 * π * 1), f (circleMap (2 * I) 1 x) :=
    intervalIntegral.integral_comp_mul_left (fun x => f (circleMap (2 * I) 1 x))
      (by positivity)
  rw [h2, ← h]
  simp only [mul_zero, mul_one]
  generalize (∫ x in (0:ℝ)..2 * π, f (circleMap (2 * I) 1 x)) = J
  rw [Complex.real_smul, smul_eq_mul]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma bound (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f upperHalfPlane) (ε : ℝ) (hε : 0 < ε)
    (hc : curveNormSq γ0 f ≤ ENNReal.ofReal (ε ^ 2)) : ‖f (2 * I)‖ ≤ 2 * ε := by
  rw [mean f hf, intervalIntegral.integral_of_le zero_le_one]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hpt : ∀ t, ENNReal.ofReal ‖f (γ0 t)‖ ≤ ENNReal.ofReal (1 / ε) *
      ENNReal.ofReal (‖f (γ0 t)‖ ^ 2 * ‖deriv γ0 t‖) + ENNReal.ofReal (ε / (8 * π)) := by
    intro t
    rw [norm_deriv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set x := ‖f (γ0 t)‖
    have : 1 / ε * (x ^ 2 * (2 * π)) + ε / (8 * π) - x = (2 * π / ε) * (x - ε / (4 * π)) ^ 2 := by
      field_simp
      try ring
    have : 0 ≤ (2 * π / ε) * (x - ε / (4 * π)) ^ 2 := by positivity
    linarith
  have hL : ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖f (γ0 t)‖ ≤ ENNReal.ofReal (2 * ε) := by
    calc ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖f (γ0 t)‖
        ≤ ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal ‖f (γ0 t)‖ := lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ ∫⁻ t in Icc (0:ℝ) 1, (ENNReal.ofReal (1 / ε) *
          ENNReal.ofReal (‖f (γ0 t)‖ ^ 2 * ‖deriv γ0 t‖) + ENNReal.ofReal (ε / (8 * π))) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (1 / ε) * curveNormSq γ0 f + ENNReal.ofReal (ε / (8 * π)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          try simp [curveNormSq]
      _ ≤ ENNReal.ofReal (1 / ε) * ENNReal.ofReal (ε ^ 2) + ENNReal.ofReal (ε / (8 * π)) := by
          gcongr
      _ = ENNReal.ofReal (1 / ε * ε ^ 2 + ε / (8 * π)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ ENNReal.ofReal (2 * ε) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 / ε * ε ^ 2 = ε := by field_simp
          have h2 : ε / (8 * π) ≤ ε := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
          linarith
  calc _ ≤ (ENNReal.ofReal (2 * ε)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
    _ = 2 * ε := ENNReal.toReal_ofReal (by positivity)

end OMAX

open Filter Topology OMAX in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05715.main) := by
  intro hmain
  have hz : (2 * Complex.I) ∈ OMA.S_arxiv_1812_05715.upperHalfPlane := by
    show (0:ℝ) < (2 * Complex.I).im
    simp
  have hnot : (2 * Complex.I) ∉ γ0 '' Set.Icc 0 1 := by
    rintro ⟨t, _, ht⟩
    exact circleMap_ne_center one_ne_zero ht
  obtain ⟨a, ha, hT⟩ := hmain γ0 curve _ hz hnot
  have hval : ∀ ε : ℝ, 0 < ε → 0 ≤ OMA.S_arxiv_1812_05715.optimalValue γ0 (2 * Complex.I) ε ∧
      OMA.S_arxiv_1812_05715.optimalValue γ0 (2 * Complex.I) ε ≤ 2 * ε := by
    intro ε hε
    constructor
    · apply Real.sSup_nonneg
      rintro r ⟨f, _, _, rfl⟩
      exact norm_nonneg _
    · apply csSup_le
      · refine ⟨0, fun _ => 0, ⟨differentiableOn_const _, fun y _ => by simp⟩, by
          simp [OMA.S_arxiv_1812_05715.curveNormSq], by simp⟩
      · rintro r ⟨f, hf, hc, rfl⟩
        exact bound f hf.1 ε hε hc
  set c := min 1 (Real.exp (2 * Real.log 2 / (a - 1)))
  have hc0 : 0 < c := lt_min one_pos (Real.exp_pos _)
  have e1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), Real.log (OMA.S_arxiv_1812_05715.optimalValue γ0
      (2 * Complex.I) ε) / Real.log ε ∈ Set.Ioo (a / 2) ((1 + a) / 2) :=
    hT (Ioo_mem_nhds (show a / 2 < a by linarith [ha.1]) (show a < (1 + a) / 2 by linarith [ha.2]))
  have e2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have e3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < c := nhdsWithin_le_nhds (Iio_mem_nhds hc0)
  obtain ⟨ε, ⟨h1, h2⟩, hε, hεc'⟩ := (e1.and (e2.and e3)).exists
  have hL : Real.log ε < 0 := Real.log_neg hε (lt_of_lt_of_le hεc' (min_le_left _ _))
  have hL2 : Real.log ε < 2 * Real.log 2 / (a - 1) := by
    rw [Real.log_lt_iff_lt_exp hε]
    exact lt_of_lt_of_le hεc' (min_le_right _ _)
  rw [lt_div_iff_of_neg (by linarith [ha.2])] at hL2
  obtain ⟨hv0, hv1⟩ := hval ε hε
  set v := OMA.S_arxiv_1812_05715.optimalValue γ0 (2 * Complex.I) ε
  rcases hv0.eq_or_lt with h0 | hpos
  · rw [← h0] at h1
    simp at h1
    linarith [ha.1]
  · rw [div_lt_iff_of_neg hL] at h2
    have hlog : Real.log v ≤ Real.log 2 + Real.log ε := by
      rw [← Real.log_mul (by norm_num) hε.ne']
      exact Real.log_le_log hpos hv1
    nlinarith
