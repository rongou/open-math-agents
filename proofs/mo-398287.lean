import OMAStatements.S_mo_398287

namespace OMA.P_mo_398287

open Filter MeasureTheory Asymptotics Complex Topology Set OMA.S_mo_398287

/-! ## Section 1: Properties of `v(t) = ∫ u in 0..l, exp (-t * u) * γ u` -/

noncomputable def vFun (l : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..l, Real.exp (-t * u) * γ u

lemma gamma_nonneg {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u) :
    ∀ u ∈ Icc 0 l, 0 ≤ γ u := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have hlim : Tendsto γ (nhdsWithin 0 (Ioc 0 l)) (nhds (γ 0)) :=
      (hγ_cont 0 ⟨le_rfl, hl.le⟩).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
    have hcl : (0 : ℝ) ∈ closure (Ioc 0 l) := by
      rw [closure_Ioc hl.ne]; exact ⟨le_rfl, hl.le⟩
    have : (nhdsWithin (0 : ℝ) (Ioc 0 l)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx => (hγ_pos x hx).le)
  · exact (hγ_pos u ⟨hu0, hu.2⟩).le

lemma intervalIntegral_gamma_pos {l c : ℝ} (hc0 : 0 < c) (hcl : c ≤ l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u) :
    0 < ∫ u in (0 : ℝ)..c, γ u := by
  have hsub : Icc 0 c ⊆ Icc 0 l := Icc_subset_Icc_right hcl
  have hcont : ContinuousOn γ (Icc 0 c) := hγ_cont.mono hsub
  have hnn : ∀ u ∈ Ioc 0 c, 0 ≤ γ u := fun u hu =>
    gamma_nonneg (hc0.trans_le hcl) hγ_cont hγ_pos u (hsub (Ioc_subset_Icc_self hu))
  exact intervalIntegral.integral_pos hc0 hcont hnn
    ⟨c, ⟨hc0.le, le_rfl⟩, hγ_pos c ⟨hc0, hcl⟩⟩

lemma vFun_pos {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u) (t : ℝ) :
    0 < vFun l γ t := by
  unfold vFun
  have hcont : ContinuousOn (fun u => Real.exp (-t * u) * γ u) (Icc 0 l) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hγ_cont
  have hnn : ∀ u ∈ Ioc 0 l, 0 ≤ Real.exp (-t * u) * γ u := fun u hu =>
    mul_nonneg (Real.exp_pos _).le (gamma_nonneg hl hγ_cont hγ_pos u (Ioc_subset_Icc_self hu))
  exact intervalIntegral.integral_pos hl hcont hnn
    ⟨l, ⟨hl.le, le_rfl⟩, mul_pos (Real.exp_pos _) (hγ_pos l ⟨hl, le_rfl⟩)⟩

lemma vFun_antitone {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u) :
    Antitone (vFun l γ) := by
  intro t₁ t₂ ht
  unfold vFun
  have hint : ∀ t, IntervalIntegrable (fun u => Real.exp (-t * u) * γ u) volume 0 l := fun t =>
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hγ_cont).intervalIntegrable_of_Icc hl.le
  refine intervalIntegral.integral_mono_on hl.le (hint t₂) (hint t₁) fun u hu => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [hu.1]))
    (gamma_nonneg hl hγ_cont hγ_pos u hu)

lemma vFun_continuous {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) :
    Continuous (vFun l γ) := by
  unfold vFun
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  have hcont_at : ContinuousAt
      (fun t => ∫ u in Ioc 0 l, Real.exp (-t * u) * γ u) t₀ := by
    refine continuousAt_of_dominated
      (bound := fun _ => Real.exp ((|t₀| + 1) * l) * max M 0) ?_ ?_ ?_ ?_
    · filter_upwards with t
      exact ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hγ_cont).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have htu : -t * u ≤ (|t₀| + 1) * l := by
        have ht_le : |t| ≤ |t₀| + 1 := by
          have h1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
          linarith [abs_sub_abs_le_abs_sub t t₀]
        calc -t * u ≤ |t| * u := by nlinarith [neg_le_abs t, hu.1]
          _ ≤ (|t₀| + 1) * l := by nlinarith [hu.1, hu.2, abs_nonneg t₀]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr htu)
        ((hM u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
        (abs_nonneg _) (Real.exp_pos _).le
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u _ => ?_)
      exact ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
        continuous_const).continuousAt
  simpa [intervalIntegral.integral_of_le hl.le] using hcont_at

lemma vFun_shift_tendsto {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun t => vFun l γ (t + h) / vFun l γ t) atTop (nhds 1) := by
  have hγ_nn := gamma_nonneg hl hγ_cont hγ_pos
  have hint : ∀ t c₁ c₂, 0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ l →
      IntervalIntegrable (fun u => Real.exp (-t * u) * γ u) volume c₁ c₂ := fun t c₁ c₂ h1 hle h2 =>
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hγ_cont.mono (Icc_subset_Icc h1 h2))).intervalIntegrable_of_Icc hle
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_lim : Tendsto (fun η : ℝ => Real.exp (-η * h)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun η : ℝ => Real.exp (-η * h)) := by fun_prop
    have h0 : Real.exp (-(0 : ℝ) * h) = 1 := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hη_ev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0),
      1 - ε / 2 < Real.exp (-η * h) ∧ η < l := by
    refine (hexp_lim.eventually (Ioi_mem_nhds (by linarith))).and ?_
    exact eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hl)
  obtain ⟨η, hη_pos, hη_exp, hη_lt⟩ :
      ∃ η, 0 < η ∧ 1 - ε / 2 < Real.exp (-η * h) ∧ η < l := by
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨η, h1, h2⟩ := (hη_ev.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1.1, h1.2⟩
  set c₁ := ∫ u in (0 : ℝ)..(η / 2), γ u
  have hc₁ : 0 < c₁ := intervalIntegral_gamma_pos (by linarith) (by linarith) hγ_cont hγ_pos
  set c₂ := ∫ u in η..l, γ u
  have hc₂ : 0 ≤ c₂ :=
    intervalIntegral.integral_nonneg hη_lt.le fun u hu => hγ_nn u ⟨by linarith [hu.1], hu.2⟩
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-(η / 2) * t) * (c₂ / c₁)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(η / 2) * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa using h1.mul_const (c₂ / c₁)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hdecay) (ε / 2) (by linarith)
  refine ⟨max T₀ 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have htT : T₀ ≤ t := (le_max_left _ _).trans ht
  have hvt : 0 < vFun l γ t := vFun_pos hl hγ_cont hγ_pos t
  have hupper : vFun l γ (t + h) / vFun l γ t ≤ 1 := by
    rw [div_le_one hvt]
    exact vFun_antitone hl hγ_cont hγ_pos (by linarith)
  have hv_split : vFun l γ t = (∫ u in (0 : ℝ)..η, Real.exp (-t * u) * γ u) +
      (∫ u in η..l, Real.exp (-t * u) * γ u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint t 0 η le_rfl hη_pos.le hη_lt.le) (hint t η l hη_pos.le hη_lt.le le_rfl)).symm
  have htail : ∫ u in η..l, Real.exp (-t * u) * γ u ≤ Real.exp (-t * η) * c₂ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hη_lt.le (hint t η l hη_pos.le hη_lt.le le_rfl)
      (((hγ_cont.mono (Icc_subset_Icc hη_pos.le le_rfl)).const_mul _).intervalIntegrable_of_Icc
        hη_lt.le) fun u hu => ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hu.1])) (hγ_nn u ⟨by linarith [hu.1], hu.2⟩)
  have hhead : Real.exp (-t * (η / 2)) * c₁ ≤ vFun l γ t := by
    have h1 : ∫ u in (0 : ℝ)..(η / 2), Real.exp (-t * u) * γ u ≤ vFun l γ t := by
      have hsplit2 : vFun l γ t = (∫ u in (0 : ℝ)..(η / 2), Real.exp (-t * u) * γ u) +
          (∫ u in (η / 2)..l, Real.exp (-t * u) * γ u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint t 0 (η / 2) le_rfl (by linarith) (by linarith))
          (hint t (η / 2) l (by linarith) (by linarith) le_rfl)).symm
      have hnn2 : 0 ≤ ∫ u in (η / 2)..l, Real.exp (-t * u) * γ u :=
        intervalIntegral.integral_nonneg (by linarith) fun u hu =>
          mul_nonneg (Real.exp_pos _).le (hγ_nn u ⟨by linarith [hu.1], hu.2⟩)
      linarith
    have h2 : Real.exp (-t * (η / 2)) * c₁ ≤ ∫ u in (0 : ℝ)..(η / 2), Real.exp (-t * u) * γ u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        (((hγ_cont.mono (Icc_subset_Icc le_rfl (by linarith))).const_mul _).intervalIntegrable_of_Icc
          (by linarith))
        (hint t 0 (η / 2) le_rfl (by linarith) (by linarith)) fun u hu => ?_
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hu.2])) (hγ_nn u ⟨hu.1, by linarith [hu.2]⟩)
    exact h2.trans h1
  have hshift_lo : Real.exp (-η * h) * (∫ u in (0 : ℝ)..η, Real.exp (-t * u) * γ u) ≤
      vFun l γ (t + h) := by
    have h1 : ∫ u in (0 : ℝ)..η, Real.exp (-(t + h) * u) * γ u ≤ vFun l γ (t + h) := by
      have hsplit2 : vFun l γ (t + h) = (∫ u in (0 : ℝ)..η, Real.exp (-(t + h) * u) * γ u) +
          (∫ u in η..l, Real.exp (-(t + h) * u) * γ u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint (t + h) 0 η le_rfl hη_pos.le hη_lt.le)
          (hint (t + h) η l hη_pos.le hη_lt.le le_rfl)).symm
      have hnn2 : 0 ≤ ∫ u in η..l, Real.exp (-(t + h) * u) * γ u :=
        intervalIntegral.integral_nonneg hη_lt.le fun u hu =>
          mul_nonneg (Real.exp_pos _).le (hγ_nn u ⟨by linarith [hu.1], hu.2⟩)
      linarith
    have h2 : Real.exp (-η * h) * (∫ u in (0 : ℝ)..η, Real.exp (-t * u) * γ u) ≤
        ∫ u in (0 : ℝ)..η, Real.exp (-(t + h) * u) * γ u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hη_pos.le
        ((hint t 0 η le_rfl hη_pos.le hη_lt.le).const_mul _)
        (hint (t + h) 0 η le_rfl hη_pos.le hη_lt.le) fun u hu => ?_
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hu.2])) (hγ_nn u ⟨hu.1, hu.2.trans hη_lt.le⟩)
    exact h2.trans h1
  have htail_div : (∫ u in η..l, Real.exp (-t * u) * γ u) / vFun l γ t < ε / 2 := by
    have hsmall := hT₀ t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hc₂ hc₁.le))]
      at hsmall
    calc (∫ u in η..l, Real.exp (-t * u) * γ u) / vFun l γ t
        ≤ (Real.exp (-t * η) * c₂) / (Real.exp (-t * (η / 2)) * c₁) := by
          have hpos_den : 0 < Real.exp (-t * (η / 2)) * c₁ := mul_pos (Real.exp_pos _) hc₁
          exact (div_le_div_of_nonneg_right htail hvt.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hc₂) hpos_den hhead)
      _ = Real.exp (-(η / 2) * t) * (c₂ / c₁) := by
          rw [mul_div_mul_comm, ← Real.exp_sub]
          congr 1; congr 1; ring
      _ < ε / 2 := hsmall
  have hlower : 1 - ε < vFun l γ (t + h) / vFun l γ t := by
    have h1 : Real.exp (-η * h) * (1 - (∫ u in η..l, Real.exp (-t * u) * γ u) / vFun l γ t) ≤
        vFun l γ (t + h) / vFun l γ t := by
      have heq : 1 - (∫ u in η..l, Real.exp (-t * u) * γ u) / vFun l γ t =
          (∫ u in (0 : ℝ)..η, Real.exp (-t * u) * γ u) / vFun l γ t := by
        have hvt_ne : vFun l γ t ≠ 0 := hvt.ne'
        rw [one_sub_div hvt_ne]
        congr 1
        linarith [hv_split]
      rw [heq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hshift_lo hvt.le
    have h2 : Real.exp (-η * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : 1 - ε < Real.exp (-η * h) * (1 - ε / 2) := by
      nlinarith [Real.exp_pos (-η * h)]
    have h4 : Real.exp (-η * h) * (1 - ε / 2) <
        Real.exp (-η * h) * (1 - (∫ u in η..l, Real.exp (-t * u) * γ u) / vFun l γ t) :=
      mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Section 2: Laplace transform differentiation and Fubini identity for `h(s)` -/

lemma pow_mul_exp_neg_bounded (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-δ * t) ≤ C := by
  have hlim : Tendsto (fun t : ℝ => t ^ k * Real.exp (-δ * t)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 : Tendsto (fun t : ℝ => (δ * t) ^ k * Real.exp (-(δ * t))) atTop (nhds 0) :=
      h1.comp (Tendsto.const_mul_atTop hδ tendsto_id)
    have h3 : (fun t : ℝ => t ^ k * Real.exp (-δ * t)) =
        fun t : ℝ => (δ ^ k)⁻¹ * ((δ * t) ^ k * Real.exp (-(δ * t))) := by
      ext t; rw [mul_pow, neg_mul]; field_simp [hδ.ne']
    rw [h3]
    simpa using h2.const_mul (δ ^ k)⁻¹
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  have hcont : Continuous (fun t : ℝ => t ^ k * Real.exp (-δ * t)) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc 0 (max T 0)))
  refine ⟨max (max M 1) 0, le_max_right _ _, fun t ht => ?_⟩
  by_cases hle : t ≤ max T 0
  · have h1 := hM t ⟨ht, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)] at h1
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at hle
    have h1 := hT t ((le_max_left T 0).trans hle.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)] at h1
    exact h1.le.trans ((le_max_right _ _).trans (le_max_left _ _))

lemma integrable_exp_pow_real {σ₀ σ : ℝ} (hσ : σ₀ < σ) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t : ℝ => Complex.exp (-(σ₀ : ℂ) * (t : ℂ)) * (φ t : ℂ)) (Ici 0))
    (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * t ^ k * |φ t|) (Ici 0) := by
  obtain ⟨C, _, hC⟩ := pow_mul_exp_neg_bounded k (sub_pos.mpr hσ)
  have hnorm : IntegrableOn (fun t : ℝ => Real.exp (-σ₀ * t) * |φ t|) (Ici 0) := by
    refine IntegrableOn.congr_fun hφ.norm (fun t _ => ?_) measurableSet_Ici
    simp only [norm_mul, Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im,
      mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-σ * t) * t ^ k * |φ t|)
      (volume.restrict (Ici 0)) := by
    have hφm : AEStronglyMeasurable (fun t : ℝ => |φ t|) (volume.restrict (Ici 0)) := by
      have h1 : AEStronglyMeasurable (fun t : ℝ => Real.exp (σ₀ * t) * (Real.exp (-σ₀ * t) * |φ t|))
          (volume.restrict (Ici 0)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
          hnorm.aestronglyMeasurable
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp only; rw [← mul_assoc, ← Real.exp_add]; simp
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_pow k)).aestronglyMeasurable).mul hφm
  refine (hnorm.const_mul C).mono' hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 ≤ t := ht
  have hnn : 0 ≤ Real.exp (-σ * t) * t ^ k * |φ t| :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0 k)) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hexp : Real.exp (-σ * t) = Real.exp (-σ₀ * t) * Real.exp (-(σ - σ₀) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-σ * t) * t ^ k * |φ t|
      = (t ^ k * Real.exp (-(σ - σ₀) * t)) * (Real.exp (-σ₀ * t) * |φ t|) := by
        rw [hexp]; ring
    _ ≤ C * (Real.exp (-σ₀ * t) * |φ t|) :=
        mul_le_mul_of_nonneg_right (hC t ht0) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))

lemma laplace_sub_eq {a A : ℝ} {α β : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    {s : ℂ} (hs : a < s.re) :
    laplace α s - (A : ℂ) * laplace β (s - (a : ℂ)) =
      ∫ t in Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
        (((α t - A * Real.exp (a * t) * β t : ℝ) : ℂ)) := by
  have hs' : 0 < (s - (a : ℂ)).re := by simp [sub_re, ofReal_re]; linarith
  have h1 := hα_int s hs
  have h2_raw : IntegrableOn (fun t : ℝ => (A : ℂ) * (Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * (β t : ℂ))) (Ici 0) :=
    (hβ_int (s - (a : ℂ)) hs').const_mul (A : ℂ)
  have h2 : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) *
      (((A * Real.exp (a * t) * β t : ℝ) : ℂ))) (Ici 0) := by
    refine IntegrableOn.congr_fun h2_raw (fun t _ => ?_) measurableSet_Ici
    push_cast
    have hexp : Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) =
        Complex.exp (-s * (t : ℂ)) * Complex.exp ((a : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  unfold laplace
  rw [← integral_const_mul]
  have h2eq : ∫ t in Ici (0 : ℝ), (A : ℂ) * (Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) * (β t : ℂ)) =
      ∫ t in Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (((A * Real.exp (a * t) * β t : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    push_cast
    have hexp : Complex.exp (-(s - (a : ℂ)) * (t : ℂ)) =
        Complex.exp (-s * (t : ℂ)) * Complex.exp ((a : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [h2eq, ← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  push_cast; ring

lemma hasDerivAt_laplace_pow {a : ℝ} {φ : ℝ → ℝ}
    (hφ_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (φ t : ℂ)) (Ici 0))
    (k : ℕ) {s₀ : ℂ} (hs₀ : a < s₀.re) :
    HasDerivAt
      (fun s : ℂ => ∫ t in Ici (0 : ℝ), (-(t : ℂ)) ^ k * Complex.exp (-s * (t : ℂ)) * (φ t : ℂ))
      (∫ t in Ici (0 : ℝ), (-(t : ℂ)) ^ (k + 1) * Complex.exp (-s₀ * (t : ℂ)) * (φ t : ℂ)) s₀ := by
  let r : ℝ := (s₀.re - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let σ₁ : ℝ := a + (s₀.re - a) / 4
  let σ₂ : ℝ := a + (s₀.re - a) / 2
  have hσ₁ : a < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁₂ : σ₁ < σ₂ := by dsimp [σ₁, σ₂]; linarith
  have hφ_σ₁ := hφ_int (σ₁ : ℂ) (by simpa using hσ₁)
  have hbound_int : IntegrableOn (fun t : ℝ => Real.exp (-σ₂ * t) * t ^ (k + 1) * |φ t|) (Ici 0) :=
    integrable_exp_pow_real hσ₁₂ hφ_σ₁ (k + 1)
  have hmeas_all : ∀ s : ℂ, a < s.re → ∀ m : ℕ,
      AEStronglyMeasurable
        (fun t : ℝ => (-(t : ℂ)) ^ m * Complex.exp (-s * (t : ℂ)) * (φ t : ℂ))
        (volume.restrict (Ici 0)) := by
    intro s hs m
    have h0 := (hφ_int s hs).aestronglyMeasurable
    have hpow : AEStronglyMeasurable (fun t : ℝ => (-(t : ℂ)) ^ m) (volume.restrict (Ici 0)) :=
      (Complex.continuous_ofReal.neg.pow m).aestronglyMeasurable
    exact (hpow.mul h0).congr (Eventually.of_forall fun t => by simp [mul_assoc])
  have hint_s₀ : IntegrableOn
      (fun t : ℝ => (-(t : ℂ)) ^ k * Complex.exp (-s₀ * (t : ℂ)) * (φ t : ℂ)) (Ici 0) := by
    have hb := integrable_exp_pow_real (σ₀ := σ₁) (σ := s₀.re) (by dsimp [σ₁]; linarith) hφ_σ₁ k
    refine hb.mono' (hmeas_all s₀ hs₀ k) ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 ≤ t := ht
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero,
      abs_of_nonneg ht0]
    linarith [mul_comm (t ^ k) (Real.exp (-s₀.re * t))]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (s := Metric.ball s₀ r) (x₀ := s₀)
    (F := fun s t => (-(t : ℂ)) ^ k * Complex.exp (-s * (t : ℂ)) * (φ t : ℂ))
    (F' := fun s t => (-(t : ℂ)) ^ (k + 1) * Complex.exp (-s * (t : ℂ)) * (φ t : ℂ))
    (bound := fun t => Real.exp (-σ₂ * t) * t ^ (k + 1) * |φ t|)
    (Metric.ball_mem_nhds s₀ hr)
    (by
      filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
      have hre : a < s.re := by
        have h1 : |s.re - s₀.re| < r := by
          calc |s.re - s₀.re| = |(s - s₀).re| := by simp
            _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
            _ < r := by simpa [dist_eq_norm] using hs
        have h2 := (abs_lt.mp h1).1
        dsimp [r] at h2; linarith
      exact hmeas_all s hre k)
    hint_s₀
    (hmeas_all s₀ hs₀ (k + 1))
    (by
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht s hs => ?_)
      have ht0 : 0 ≤ t := ht
      have hre : σ₂ ≤ s.re := by
        have h1 : |s.re - s₀.re| < r := by
          calc |s.re - s₀.re| = |(s - s₀).re| := by simp
            _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
            _ < r := by simpa [dist_eq_norm] using hs
        have h2 := (abs_lt.mp h1).1
        dsimp [r, σ₂] at h2 ⊢; linarith
      simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero,
        abs_of_nonneg ht0]
      calc t ^ (k + 1) * Real.exp (-s.re * t) * |φ t|
          = Real.exp (-s.re * t) * t ^ (k + 1) * |φ t| := by ring
        _ ≤ Real.exp (-σ₂ * t) * t ^ (k + 1) * |φ t| := by gcongr)
    hbound_int
    (by
      refine Eventually.of_forall fun t s _ => ?_
      have h1 : HasDerivAt (fun z : ℂ => -z * (t : ℂ)) (-(t : ℂ)) s := by
        simpa using (hasDerivAt_id s).neg.mul_const (t : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-s * (t : ℂ)) * (-(t : ℂ))) s := h1.cexp
      have h3 := (h2.const_mul ((-(t : ℂ)) ^ k)).mul_const (φ t : ℂ)
      have heq : (-(t : ℂ)) ^ k * (Complex.exp (-s * (t : ℂ)) * -(t : ℂ)) * (φ t : ℂ) =
          (-(t : ℂ)) ^ (k + 1) * Complex.exp (-s * (t : ℂ)) * (φ t : ℂ) := by
        rw [pow_succ]; ring
      simpa only [heq] using h3)
  exact hres.2

lemma iteratedDeriv_laplace_sub {a A : ℝ} {α β : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (k : ℕ) {s : ℂ} (hs : a < s.re) :
    iteratedDeriv k (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))) s =
      ∫ t in Ici (0 : ℝ), (-(t : ℂ)) ^ k * Complex.exp (-s * (t : ℂ)) *
        (((α t - A * Real.exp (a * t) * β t : ℝ) : ℂ)) := by
  set φ : ℝ → ℝ := fun t => α t - A * Real.exp (a * t) * β t
  have hφ_int : ∀ z : ℂ, a < z.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)) (Ici 0) := by
    intro z hz
    have hz' : 0 < (z - (a : ℂ)).re := by simp [sub_re, ofReal_re]; linarith
    have h2_raw : IntegrableOn (fun t : ℝ => (A : ℂ) * (Complex.exp (-(z - (a : ℂ)) * (t : ℂ)) * (β t : ℂ))) (Ici 0) :=
      (hβ_int (z - (a : ℂ)) hz').const_mul (A : ℂ)
    have h2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) *
        (((A * Real.exp (a * t) * β t : ℝ) : ℂ))) (Ici 0) := by
      refine IntegrableOn.congr_fun h2_raw (fun t _ => ?_) measurableSet_Ici
      push_cast
      have hexp : Complex.exp (-(z - (a : ℂ)) * (t : ℂ)) =
          Complex.exp (-z * (t : ℂ)) * Complex.exp ((a : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hsub : IntegrableOn (fun t : ℝ =>
        Complex.exp (-z * (t : ℂ)) * (α t : ℂ) -
        Complex.exp (-z * (t : ℂ)) * (((A * Real.exp (a * t) * β t : ℝ) : ℂ))) (Ici 0) :=
      (hα_int z hz).sub h2
    refine IntegrableOn.congr_fun hsub (fun t _ => ?_) measurableSet_Ici
    simp only [φ]; push_cast; ring
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  induction k generalizing s with
  | zero =>
    simpa [iteratedDeriv_zero, φ] using laplace_sub_eq hα_int hβ_int hs
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : EqOn (iteratedDeriv k (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))))
        (fun z => ∫ t in Ici (0 : ℝ), (-(t : ℂ)) ^ k * Complex.exp (-z * (t : ℂ)) * (φ t : ℂ))
        {z : ℂ | a < z.re} := fun z hz => ih hz
    rw [Filter.EventuallyEq.deriv_eq (heq.eventuallyEq_of_mem (hopen.mem_nhds hs))]
    exact (hasDerivAt_laplace_pow hφ_int k hs).deriv

lemma hFun_eq_integral {a A l : ℝ} (hl : 0 < l) (p : ℕ) {α β γ : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (hγ_cont : ContinuousOn γ (Icc 0 l))
    {s : ℂ} (hs : a < s.re) :
    (-1 : ℂ) ^ (p + 1) *
        ∫ u in (0 : ℝ)..l,
          iteratedDeriv (p + 1)
            (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))) (s + (u : ℂ)) *
          (γ u : ℂ) =
      ∫ t in Ici (0 : ℝ),
        Complex.exp (-s * (t : ℂ)) *
          (((t ^ (p + 1) * vFun l γ t * (α t - A * Real.exp (a * t) * β t) : ℝ) : ℂ)) := by
  set φ : ℝ → ℝ := fun t => α t - A * Real.exp (a * t) * β t
  have hφ_int : ∀ z : ℂ, a < z.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)) (Ici 0) := by
    intro z hz
    have hz' : 0 < (z - (a : ℂ)).re := by simp [sub_re, ofReal_re]; linarith
    have h2_raw := (hβ_int (z - (a : ℂ)) hz').const_mul (A : ℂ)
    have h2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) *
        (((A * Real.exp (a * t) * β t : ℝ) : ℂ))) (Ici 0) := by
      refine IntegrableOn.congr_fun h2_raw (fun t _ => ?_) measurableSet_Ici
      push_cast
      have hexp : Complex.exp (-(z - (a : ℂ)) * (t : ℂ)) =
          Complex.exp (-z * (t : ℂ)) * Complex.exp ((a : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    refine IntegrableOn.congr_fun ((hα_int z hz).sub h2) (fun t _ => ?_) measurableSet_Ici
    change Complex.exp (-z * (t : ℂ)) * (α t : ℂ) -
        Complex.exp (-z * (t : ℂ)) * (((A * Real.exp (a * t) * β t : ℝ) : ℂ)) =
        Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)
    simp only [φ]; push_cast; ring
  have hσ₀ : a < (a + s.re) / 2 := by linarith
  have hσ₁ : (a + s.re) / 2 < s.re := by linarith
  have hφ_pow_int : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t) * t ^ (p + 1) * |φ t|) (Ici 0) :=
    integrable_exp_pow_real hσ₁ (hφ_int (((a + s.re) / 2 : ℝ) : ℂ) (by simpa using hσ₀)) (p + 1)
  have hγ_int : IntegrableOn (fun u : ℝ => |γ u|) (Ioc 0 l) :=
    hγ_cont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  -- Rewrite the LHS using iteratedDeriv_laplace_sub
  rw [intervalIntegral.integral_of_le hl.le, ← integral_const_mul]
  have hLHS : ∫ u in Ioc 0 l,
        (-1 : ℂ) ^ (p + 1) *
          (iteratedDeriv (p + 1)
            (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))) (s + (u : ℂ)) *
            (γ u : ℂ)) =
      ∫ u in Ioc 0 l, ∫ t in Ici (0 : ℝ),
        Complex.exp (-s * (t : ℂ)) * Complex.exp (-((u : ℂ) * (t : ℂ))) *
          ((t : ℂ) ^ (p + 1) * (φ t : ℂ) * (γ u : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hsu : a < (s + (u : ℂ)).re := by simp [add_re, ofReal_re]; linarith [hu.1]
    rw [iteratedDeriv_laplace_sub hα_int hβ_int (p + 1) hsu]
    rw [← integral_mul_const, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    have hpow : (-1 : ℂ) ^ (p + 1) * (-(t : ℂ)) ^ (p + 1) = (t : ℂ) ^ (p + 1) := by
      rw [← mul_pow]; simp
    have hexp : Complex.exp (-(s + (u : ℂ)) * (t : ℂ)) =
        Complex.exp (-s * (t : ℂ)) * Complex.exp (-((u : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]
    calc (-1 : ℂ) ^ (p + 1) * ((-(t : ℂ)) ^ (p + 1) *
            (Complex.exp (-s * (t : ℂ)) * Complex.exp (-((u : ℂ) * (t : ℂ)))) * (φ t : ℂ) *
            (γ u : ℂ))
        = ((-1 : ℂ) ^ (p + 1) * (-(t : ℂ)) ^ (p + 1)) *
            (Complex.exp (-s * (t : ℂ)) * Complex.exp (-((u : ℂ) * (t : ℂ)))) *
            (φ t : ℂ) * (γ u : ℂ) := by ring
      _ = Complex.exp (-s * (t : ℂ)) * Complex.exp (-((u : ℂ) * (t : ℂ))) *
            ((t : ℂ) ^ (p + 1) * (φ t : ℂ) * (γ u : ℂ)) := by rw [hpow]; ring
  rw [hLHS]
  -- Apply Fubini on Ioc 0 l × Ici 0
  have hprod_int : Integrable
      (fun x : ℝ × ℝ =>
        Complex.exp (-s * (x.2 : ℂ)) * Complex.exp (-((x.1 : ℂ) * (x.2 : ℂ))) *
          ((x.2 : ℂ) ^ (p + 1) * (φ x.2 : ℂ) * (γ x.1 : ℂ)))
      ((volume.restrict (Ioc (0 : ℝ) l)).prod (volume.restrict (Ici (0 : ℝ)))) := by
    have hdom : Integrable
        (fun x : ℝ × ℝ => |γ x.1| * (Real.exp (-s.re * x.2) * x.2 ^ (p + 1) * |φ x.2|))
        ((volume.restrict (Ioc (0 : ℝ) l)).prod (volume.restrict (Ici (0 : ℝ)))) :=
      hγ_int.mul_prod hφ_pow_int
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ × ℝ =>
          Complex.exp (-s * (x.2 : ℂ)) * Complex.exp (-((x.1 : ℂ) * (x.2 : ℂ))) *
            ((x.2 : ℂ) ^ (p + 1) * (φ x.2 : ℂ) * (γ x.1 : ℂ)))
        ((volume.restrict (Ioc (0 : ℝ) l)).prod (volume.restrict (Ici (0 : ℝ)))) := by
      have hφm : AEStronglyMeasurable (fun t : ℝ => (φ t : ℂ)) (volume.restrict (Ici 0)) := by
        have h1 : AEStronglyMeasurable
            (fun t : ℝ => Complex.exp (s * (t : ℂ)) * (Complex.exp (-s * (t : ℂ)) * (φ t : ℂ)))
            (volume.restrict (Ici 0)) :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).mul
            (hφ_int s hs).aestronglyMeasurable
        refine h1.congr (Eventually.of_forall fun t => ?_)
        dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
      have hγm : AEStronglyMeasurable (fun u : ℝ => (γ u : ℂ)) (volume.restrict (Ioc 0 l)) :=
        (Complex.continuous_ofReal.comp_continuousOn (hγ_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_Ioc
      have hcont_exp : Continuous (fun x : ℝ × ℝ =>
          Complex.exp (-s * (x.2 : ℂ)) * Complex.exp (-((x.1 : ℂ) * (x.2 : ℂ))) *
            (x.2 : ℂ) ^ (p + 1)) := by fun_prop
      have h1 : AEStronglyMeasurable
          (fun x : ℝ × ℝ =>
            (Complex.exp (-s * (x.2 : ℂ)) * Complex.exp (-((x.1 : ℂ) * (x.2 : ℂ))) *
              (x.2 : ℂ) ^ (p + 1)) * ((φ x.2 : ℂ) * (γ x.1 : ℂ)))
          ((volume.restrict (Ioc (0 : ℝ) l)).prod (volume.restrict (Ici (0 : ℝ)))) :=
        hcont_exp.aestronglyMeasurable.mul
          ((hφm.comp_snd).mul (hγm.comp_fst))
      exact h1.congr (Eventually.of_forall fun x => by dsimp only; ring)
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ x : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) l)).prod (volume.restrict (Ici (0 : ℝ)))),
        x.1 ∈ Ioc (0 : ℝ) l ∧ x.2 ∈ Ici (0 : ℝ) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici))
    refine hae.mono fun x hx => ?_
    have hu0 : 0 ≤ x.1 := hx.1.1.le
    have ht0 : 0 ≤ x.2 := hx.2
    simp only [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero, abs_of_nonneg ht0]
    have hexp_le : Real.exp (-(x.1 * x.2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-s.re * x.2) * Real.exp (-(x.1 * x.2)) * (x.2 ^ (p + 1) * |φ x.2| * |γ x.1|)
        ≤ Real.exp (-s.re * x.2) * 1 * (x.2 ^ (p + 1) * |φ x.2| * |γ x.1|) := by
          gcongr
      _ = |γ x.1| * (Real.exp (-s.re * x.2) * x.2 ^ (p + 1) * |φ x.2|) := by ring
  rw [integral_integral_swap hprod_int]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  have hpull : ∫ u in Ioc 0 l,
        Complex.exp (-s * (t : ℂ)) * Complex.exp (-((u : ℂ) * (t : ℂ))) *
          ((t : ℂ) ^ (p + 1) * (φ t : ℂ) * (γ u : ℂ)) =
      (Complex.exp (-s * (t : ℂ)) * (t : ℂ) ^ (p + 1) * (φ t : ℂ)) *
        ∫ u in Ioc 0 l, ((Real.exp (-t * u) * γ u : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    push_cast
    have hexp : Complex.exp (-((u : ℂ) * (t : ℂ))) = Complex.exp (-(t : ℂ) * (u : ℂ)) := by
      congr 1; ring
    rw [hexp]; ring
  have hreal_int : ∫ u in Ioc (0 : ℝ) l, ((Real.exp (-t * u) * γ u : ℝ) : ℂ) =
      ((∫ u in Ioc (0 : ℝ) l, Real.exp (-t * u) * γ u : ℝ) : ℂ) :=
    integral_ofReal
  rw [hpull, hreal_int, ← intervalIntegral.integral_of_le hl.le]
  simp only [φ]; unfold vFun; push_cast; ring

/-! ## Section 3: Stieltjes measure of `γ`, Integration by Parts, and Delange's log bound -/

/-- Clamp `γ` to `[0, l]` to obtain a monotone continuous function on all of `ℝ`. -/
noncomputable def gammaClamp (l : ℝ) (γ : ℝ → ℝ) (u : ℝ) : ℝ :=
  γ (max 0 (min u l))

lemma gammaClamp_continuous {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) :
    Continuous (gammaClamp l γ) := by
  unfold gammaClamp
  refine hγ_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) fun u => ?_
  exact ⟨le_max_left _ _, max_le hl.le (min_le_right _ _)⟩

lemma gammaClamp_monotone {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_mono : MonotoneOn γ (Icc 0 l)) :
    Monotone (gammaClamp l γ) := by
  intro u₁ u₂ hu
  unfold gammaClamp
  refine hγ_mono ⟨le_max_left _ _, max_le hl.le (min_le_right _ _)⟩
    ⟨le_max_left _ _, max_le hl.le (min_le_right _ _)⟩ ?_
  exact max_le_max_left 0 (min_le_min_right l hu)

lemma gammaClamp_eq {l : ℝ} {γ : ℝ → ℝ} {u : ℝ} (hu : u ∈ Icc 0 l) :
    gammaClamp l γ u = γ u := by
  unfold gammaClamp
  rw [min_eq_left hu.2, max_eq_right hu.1]

noncomputable def gammaStieltjes {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_mono : MonotoneOn γ (Icc 0 l)) :
    StieltjesFunction ℝ where
  toFun := gammaClamp l γ
  mono' := gammaClamp_monotone hl hγ_mono
  right_continuous' _ := (gammaClamp_continuous hl hγ_cont).continuousWithinAt

lemma gammaStieltjes_measure_Ioc {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_mono : MonotoneOn γ (Icc 0 l))
    {x y : ℝ} (hx : x ∈ Icc 0 l) (hy : y ∈ Icc 0 l) :
    (gammaStieltjes hl hγ_cont hγ_mono).measure (Ioc x y) = ENNReal.ofReal (γ y - γ x) := by
  rw [StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (gammaClamp l γ y - gammaClamp l γ x) = _
  rw [gammaClamp_eq hx, gammaClamp_eq hy]

/-- Stieltjes integration by parts on `[0, η]` for a `C¹` function `Φ : ℝ → ℂ`. -/
lemma stieltjes_ibp {l η : ℝ} (hl : 0 < l) (hη0 : 0 < η) (hηl : η ≤ l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_mono : MonotoneOn γ (Icc 0 l))
    {Φ Φ' : ℝ → ℂ} (hΦ_deriv : ∀ u ∈ Icc 0 η, HasDerivAt Φ (Φ' u) u)
    (hΦ'_cont : ContinuousOn Φ' (Icc 0 η)) :
    ∫ u in (0 : ℝ)..η, Φ' u * (γ u : ℂ) =
      Φ η * (γ η : ℂ) - Φ 0 * (γ 0 : ℂ) -
        ∫ v in Ioc (0 : ℝ) η, Φ v ∂(gammaStieltjes hl hγ_cont hγ_mono).measure := by
  set μ := (gammaStieltjes hl hγ_cont hγ_mono).measure
  have : IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) η)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    rw [gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hηl⟩]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) η)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  -- First, Φ' u * (γ u - γ 0) = ∫ v in Ioc 0 η, if v ≤ u then Φ' u else 0 ∂μ
  have hdiff_eq : ∀ u ∈ Ioc (0 : ℝ) η,
      Φ' u * (((γ u - γ 0 : ℝ) : ℂ)) =
        ∫ v in Ioc (0 : ℝ) η, (if v ≤ u then Φ' u else 0) ∂μ := by
    intro u hu
    have hset : Iic u ∩ Ioc (0 : ℝ) η = Ioc (0 : ℝ) u := by
      ext v; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hu.2⟩⟩
    have hind : (fun v : ℝ => if v ≤ u then Φ' u else 0) =
        Set.indicator (Iic u) (fun _ => Φ' u) := by
      ext v; simp [Set.indicator]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hset, setIntegral_const, Complex.real_smul, mul_comm]
    congr 1
    rw [Measure.real, gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩
      ⟨hu.1.le, hu.2.trans hηl⟩]
    have hnn : 0 ≤ γ u - γ 0 :=
      sub_nonneg.mpr (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hu.1.le, hu.2.trans hηl⟩ hu.1.le)
    rw [ENNReal.toReal_ofReal hnn]
  -- Product integrability of (u, v) ↦ if v ≤ u then Φ' u else 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'_cont
  have hprod_int : Integrable
      (Function.uncurry fun u v : ℝ => if v ≤ u then Φ' u else 0)
      ((volume.restrict (Ioc (0 : ℝ) η)).prod (μ.restrict (Ioc (0 : ℝ) η))) := by
    have hmeas_tri : MeasurableSet {x : ℝ × ℝ | x.2 ≤ x.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hmeas_f : AEStronglyMeasurable (fun x : ℝ × ℝ => Φ' x.1)
        ((volume.restrict (Ioc (0 : ℝ) η)).prod (μ.restrict (Ioc (0 : ℝ) η))) :=
      ((hΦ'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_fst
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun u v : ℝ => if v ≤ u then Φ' u else 0)
        ((volume.restrict (Ioc (0 : ℝ) η)).prod (μ.restrict (Ioc (0 : ℝ) η))) :=
      (hmeas_f.indicator hmeas_tri).congr
        (Eventually.of_forall fun x => by simp [Set.indicator, Function.uncurry])
    refine (integrable_const (max M 0)).mono' hmeas ?_
    have hae : ∀ᵐ x : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) η)).prod (μ.restrict (Ioc (0 : ℝ) η))),
        x.1 ∈ Ioc (0 : ℝ) η :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    refine hae.mono fun x hx => ?_
    dsimp only [Function.uncurry]
    split_ifs
    · exact (hM x.1 (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
    · simp
  have hfub := integral_integral_swap hprod_int
  have hLHS_sub : ∫ u in Ioc (0 : ℝ) η, Φ' u * (((γ u - γ 0 : ℝ) : ℂ)) =
      ∫ v in Ioc (0 : ℝ) η, (Φ η - Φ v) ∂μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hdiff_eq, hfub]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hset : Ici v ∩ Ioc (0 : ℝ) η = Icc v η := by
      ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hv.1.trans_le h1, h2⟩⟩
    have hind : (fun u : ℝ => if v ≤ u then Φ' u else 0) =
        Set.indicator (Ici v) Φ' := by
      ext u; simp [Set.indicator]
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by rw [Set.uIcc_of_le hv.2] at hu; exact hΦ_deriv u ⟨hv.1.le.trans hu.1, hu.2⟩)
      ((hΦ'_cont.mono (Icc_subset_Icc hv.1.le le_rfl)).intervalIntegrable_of_Icc hv.2)
  have hΦ_cont : ContinuousOn Φ (Icc 0 η) := fun u hu =>
    (hΦ_deriv u hu).continuousAt.continuousWithinAt
  have hΦ_int : IntegrableOn Φ (Ioc 0 η) μ := by
    obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
    refine (integrable_const (max MΦ 0)).mono'
      ((hΦ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
    exact (hMΦ v (Ioc_subset_Icc_self hv)).trans (le_max_left _ _)
  have hRHS_sub : ∫ v in Ioc (0 : ℝ) η, (Φ η - Φ v) ∂μ =
      Φ η * (((γ η - γ 0 : ℝ) : ℂ)) - ∫ v in Ioc (0 : ℝ) η, Φ v ∂μ := by
    rw [integral_sub (integrable_const _) hΦ_int, setIntegral_const, Complex.real_smul, mul_comm]
    congr 1
    rw [Measure.real, gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hηl⟩]
    have hnn : 0 ≤ γ η - γ 0 :=
      sub_nonneg.mpr (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hηl⟩ hη0.le)
    rw [ENNReal.toReal_ofReal hnn]
  have hbase : ∫ u in (0 : ℝ)..η, Φ' u * (γ 0 : ℂ) = (Φ η - Φ 0) * (γ 0 : ℂ) := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by rw [Set.uIcc_of_le hη0.le] at hu; exact hΦ_deriv u hu)
      (hΦ'_cont.intervalIntegrable_of_Icc hη0.le)
  have hint1 : IntegrableOn (fun u => Φ' u * (((γ u - γ 0 : ℝ) : ℂ))) (Ioc 0 η) := by
    have hcont1 : ContinuousOn (fun u => Φ' u * (((γ u - γ 0 : ℝ) : ℂ))) (Icc 0 η) :=
      hΦ'_cont.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hγ_cont.mono (Icc_subset_Icc_right hηl)).sub continuousOn_const))
    exact hcont1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u => Φ' u * (γ 0 : ℂ)) (Ioc 0 η) :=
    (hΦ'_cont.mul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : ∫ u in (0 : ℝ)..η, Φ' u * (γ u : ℂ) =
      (∫ u in Ioc (0 : ℝ) η, Φ' u * (((γ u - γ 0 : ℝ) : ℂ))) +
      (∫ u in (0 : ℝ)..η, Φ' u * (γ 0 : ℂ)) := by
    rw [intervalIntegral.integral_of_le hη0.le, intervalIntegral.integral_of_le hη0.le,
      ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    push_cast; ring
  rw [hsplit, hLHS_sub, hRHS_sub, hbase]
  push_cast; ring

/-- Delange's Stieltjes logarithmic bound (page 223, footnote 8):
`∫ v in Ioc 0 η, 1 / γ (√(r² + v²)) dμ ≤ 1 + log (γ η / γ r)`. -/
lemma stieltjes_inv_gamma_bound {l η r : ℝ} (hl : 0 < l) (hr : 0 < r) (hrη : r ≤ η)
    (hηl : 2 * η ≤ l) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_mono : MonotoneOn γ (Icc 0 l))
    (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u) :
    ∫ v in Ioc (0 : ℝ) η, (1 / γ (Real.sqrt (r ^ 2 + v ^ 2)))
        ∂(gammaStieltjes hl hγ_cont hγ_mono).measure ≤
      1 + Real.log (γ η / γ r) := by
  set μ := (gammaStieltjes hl hγ_cont hγ_mono).measure
  have hη0 : 0 < η := hr.trans_le hrη
  have hη_le_l : η ≤ l := by linarith
  have hγ_nn := gamma_nonneg hl hγ_cont hγ_pos
  have hc_pos : 0 < γ r := hγ_pos r ⟨hr, hrη.trans hη_le_l⟩
  have hb_pos : 0 < γ η := hγ_pos η ⟨hη0, hη_le_l⟩
  have hcb : γ r ≤ γ η := hγ_mono ⟨hr.le, hrη.trans hη_le_l⟩ ⟨hη0.le, hη_le_l⟩ hrη
  have : IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) η)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,
      gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hη_le_l⟩]
    exact ENNReal.ofReal_lt_top
  -- Step 1: pointwise bound 1 / γ(√(r²+v²)) ≤ 1 / max (γ r) (γ v)
  have hpt : ∀ v ∈ Ioc (0 : ℝ) η,
      1 / γ (Real.sqrt (r ^ 2 + v ^ 2)) ≤ 1 / max (γ r) (γ v) := by
    intro v hv
    have hsq_le : Real.sqrt (r ^ 2 + v ^ 2) ≤ l := by
      have h1 : r ^ 2 + v ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hv.1, hv.2]
      calc Real.sqrt (r ^ 2 + v ^ 2) ≤ Real.sqrt ((2 * η) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * η := Real.sqrt_sq (by linarith)
        _ ≤ l := hηl
    have hr_le : r ≤ Real.sqrt (r ^ 2 + v ^ 2) := by
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
        _ ≤ Real.sqrt (r ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hv_le : v ≤ Real.sqrt (r ^ 2 + v ^ 2) := by
      calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv.1.le).symm
        _ ≤ Real.sqrt (r ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hmax_le : max (γ r) (γ v) ≤ γ (Real.sqrt (r ^ 2 + v ^ 2)) := by
      refine max_le ?_ ?_
      · exact hγ_mono ⟨hr.le, hrη.trans hη_le_l⟩ ⟨Real.sqrt_nonneg _, hsq_le⟩ hr_le
      · exact hγ_mono ⟨hv.1.le, hv.2.trans hη_le_l⟩ ⟨Real.sqrt_nonneg _, hsq_le⟩ hv_le
    exact one_div_le_one_div_of_le (lt_max_of_lt_left hc_pos) hmax_le
  have hint_lhs : IntegrableOn (fun v => 1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) (Ioc 0 η) μ := by
    have hcont : ContinuousOn (fun v => 1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) (Icc 0 η) := by
      refine continuousOn_const.div ?_ (fun v hv => ?_)
      · refine hγ_cont.comp ((continuous_const.add (continuous_pow 2)).sqrt.continuousOn) fun v hv => ?_
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        have h1 : r ^ 2 + v ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hv.1, hv.2]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by linarith)]; exact hηl)
      · have hpos : 0 < Real.sqrt (r ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
        have hle : Real.sqrt (r ^ 2 + v ^ 2) ≤ l := by
          have h1 : r ^ 2 + v ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hv.1, hv.2]
          exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by linarith)]; exact hηl)
        exact (hγ_pos _ ⟨hpos, hle⟩).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (integrable_const (max M 0)).mono'
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
    exact (hM v (Ioc_subset_Icc_self hv)).trans (le_max_left _ _)
  have hint_max : IntegrableOn (fun v => 1 / max (γ r) (γ v)) (Ioc 0 η) μ := by
    have hcont : ContinuousOn (fun v => 1 / max (γ r) (γ v)) (Icc 0 η) := by
      refine continuousOn_const.div
        (ContinuousOn.sup continuousOn_const (hγ_cont.mono (Icc_subset_Icc_right hη_le_l)))
        (fun v _ => (lt_max_of_lt_left hc_pos).ne')
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (integrable_const (max M 0)).mono'
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
    exact (hM v (Ioc_subset_Icc_self hv)).trans (le_max_left _ _)
  have hstep1 : ∫ v in Ioc (0 : ℝ) η, (1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) ∂μ ≤
      ∫ v in Ioc (0 : ℝ) η, (1 / max (γ r) (γ v)) ∂μ :=
    setIntegral_mono_on hint_lhs hint_max measurableSet_Ioc hpt
  -- Step 2: 1 / max c x = 1 / b + ∫ y in Ioc c b, if x < y then 1 / y^2 else 0
  have hinv_id : ∀ x : ℝ, x ≤ γ η →
      1 / max (γ r) x =
        1 / γ η + ∫ y in Ioc (γ r) (γ η), (if x < y then (1 / y ^ 2 : ℝ) else 0) := by
    intro x hx
    set m := max (γ r) x
    have hm_pos : 0 < m := lt_max_of_lt_left hc_pos
    have hm_le : m ≤ γ η := max_le hcb hx
    have hset : Ioi x ∩ Ioc (γ r) (γ η) = Ioc m (γ η) := by
      ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, m, max_lt_iff]
      tauto
    have hind : (fun y : ℝ => if x < y then (1 / y ^ 2 : ℝ) else 0) =
        Set.indicator (Ioi x) (fun y : ℝ => 1 / y ^ 2) := by
      ext y; simp [Set.indicator]
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hset, ← intervalIntegral.integral_of_le hm_le]
    have hftc : ∫ y in m..(γ η), (1 / y ^ 2 : ℝ) = (-1 / γ η) - (-1 / m) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => -1 / y) (fun y hy => ?_) ?_
      · have hy0 : y ≠ 0 := (hm_pos.trans_le (Set.uIcc_of_le hm_le ▸ hy).1).ne'
        have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy0
        have h2 : HasDerivAt (fun z : ℝ => -1 / z) (1 / y ^ 2) y := by
          have hneg := h1.neg
          have hf : (fun z : ℝ => -1 / z) = fun z : ℝ => -(z⁻¹) := by ext z; ring
          have hd : (1 / y ^ 2 : ℝ) = -(-(y ^ 2)⁻¹) := by ring
          rw [hf, hd]; exact hneg
        exact h2
      · refine ContinuousOn.intervalIntegrable_of_Icc hm_le ?_
        refine continuousOn_const.div (continuousOn_pow 2) fun y hy => ?_
        exact pow_ne_zero 2 (hm_pos.trans_le hy.1).ne'
    rw [hftc]; ring
  -- Step 3: Integrate hinv_id over v ∈ Ioc 0 η w.r.t. μ and apply Fubini
  have : IsFiniteMeasure (volume.restrict (Ioc (γ r) (γ η))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hprod_int : Integrable
      (Function.uncurry fun v y : ℝ => if γ v < y then (1 / y ^ 2 : ℝ) else 0)
      ((μ.restrict (Ioc (0 : ℝ) η)).prod (volume.restrict (Ioc (γ r) (γ η)))) := by
    have hmeas_set : MeasurableSet {x : ℝ × ℝ | gammaClamp l γ x.1 < x.2} :=
      measurableSet_lt ((gammaClamp_continuous hl hγ_cont).measurable.comp measurable_fst)
        measurable_snd
    have hmeas_f : AEStronglyMeasurable (fun x : ℝ × ℝ => (1 / x.2 ^ 2 : ℝ))
        ((μ.restrict (Ioc (0 : ℝ) η)).prod (volume.restrict (Ioc (γ r) (γ η)))) := by
      have h1 : ContinuousOn (fun y : ℝ => (1 / y ^ 2 : ℝ)) (Ioc (γ r) (γ η)) :=
        continuousOn_const.div (continuousOn_pow 2) fun y hy =>
          pow_ne_zero 2 (hc_pos.trans hy.1).ne'
      exact (h1.aestronglyMeasurable measurableSet_Ioc).comp_snd
    have hae : ∀ᵐ x : ℝ × ℝ
        ∂((μ.restrict (Ioc (0 : ℝ) η)).prod (volume.restrict (Ioc (γ r) (γ η)))),
        x.1 ∈ Ioc (0 : ℝ) η ∧ x.2 ∈ Ioc (γ r) (γ η) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun v y : ℝ => if γ v < y then (1 / y ^ 2 : ℝ) else 0)
        ((μ.restrict (Ioc (0 : ℝ) η)).prod (volume.restrict (Ioc (γ r) (γ η)))) := by
      refine (hmeas_f.indicator hmeas_set).congr (hae.mono fun x hx => ?_)
      simp only [Set.indicator, mem_ofPred_eq, Function.uncurry,
        gammaClamp_eq ⟨hx.1.1.le, hx.1.2.trans hη_le_l⟩]
    refine (integrable_const (1 / (γ r) ^ 2)).mono' hmeas (hae.mono fun x hx => ?_)
    dsimp only [Function.uncurry]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hc_pos)
        (sq_le_sq' (by linarith [hc_pos, hx.2.1]) hx.2.1.le)
    · rw [norm_zero]; positivity
  have hstep2 : ∫ v in Ioc (0 : ℝ) η, (1 / max (γ r) (γ v)) ∂μ =
      (γ η - γ 0) / γ η +
        ∫ y in Ioc (γ r) (γ η),
          ((μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal * (1 / y ^ 2)) := by
    have heq1 : ∫ v in Ioc (0 : ℝ) η, (1 / max (γ r) (γ v)) ∂μ =
        ∫ v in Ioc (0 : ℝ) η,
          (1 / γ η + ∫ y in Ioc (γ r) (γ η), (if γ v < y then (1 / y ^ 2 : ℝ) else 0)) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv =>
        hinv_id (γ v) (hγ_mono ⟨hv.1.le, hv.2.trans hη_le_l⟩ ⟨hη0.le, hη_le_l⟩ hv.2)
    have hprod_l : Integrable
        (fun v : ℝ => ∫ y in Ioc (γ r) (γ η), (if γ v < y then (1 / y ^ 2 : ℝ) else 0))
        (μ.restrict (Ioc (0 : ℝ) η)) := hprod_int.integral_prod_left
    rw [heq1, integral_add (integrable_const _) hprod_l,
      setIntegral_const, smul_eq_mul, Measure.real,
      gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hη_le_l⟩,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hη_le_l⟩ hη0.le)),
      mul_one_div, integral_integral_swap hprod_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    have hmeas_lt : MeasurableSet ({v : ℝ | gammaClamp l γ v < y}) :=
      measurableSet_lt (gammaClamp_continuous hl hγ_cont).measurable measurable_const
    have hae_v : (fun v : ℝ => if γ v < y then (1 / y ^ 2 : ℝ) else 0) =ᵐ[μ.restrict (Ioc 0 η)]
        Set.indicator {v : ℝ | gammaClamp l γ v < y} (fun _ => (1 / y ^ 2 : ℝ)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
      simp [Set.indicator, gammaClamp_eq ⟨hv.1.le, hv.2.trans hη_le_l⟩]
    rw [integral_congr_ae hae_v, integral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt,
      setIntegral_const, smul_eq_mul, Measure.real]
    have hset_eq : {v : ℝ | gammaClamp l γ v < y} ∩ Ioc (0 : ℝ) η =
        {v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η := by
      ext v; simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rwa [gammaClamp_eq ⟨h2.1.le, h2.2.trans hη_le_l⟩] at h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by rwa [gammaClamp_eq ⟨h2.1.le, h2.2.trans hη_le_l⟩], h2⟩⟩
    rw [hset_eq]
  -- Step 4: Bound μ({v ∈ Ioc 0 η | γ v < y}).toReal ≤ y for y ∈ Ioc (γ r) (γ η)
  have hmeas_le : ∀ y ∈ Ioc (γ r) (γ η),
      (μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal ≤ y := by
    intro y hy
    set S := {v : ℝ | v ∈ Icc (0 : ℝ) η ∧ γ v ≤ y}
    have h0S : (0 : ℝ) ∈ S :=
      ⟨⟨le_rfl, hη0.le⟩, (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hr.le, hrη.trans hη_le_l⟩ hr.le).trans hy.1.le⟩
    have hS_bdd : BddAbove S := ⟨η, fun v hv => hv.1.2⟩
    set v₀ := sSup S
    have hv₀_mem : v₀ ∈ Icc (0 : ℝ) η :=
      ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun v hv => hv.1.2⟩
    have hv₀_le : γ v₀ ≤ y := by
      have hS_closed : IsClosed S := by
        have h1 : S = Icc (0 : ℝ) η ∩ (gammaClamp l γ) ⁻¹' Iic y := by
          ext v; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
          exact ⟨fun ⟨hv, hgv⟩ => ⟨hv, by rwa [gammaClamp_eq ⟨hv.1, hv.2.trans hη_le_l⟩]⟩,
            fun ⟨hv, hgv⟩ => ⟨hv, by rwa [gammaClamp_eq ⟨hv.1, hv.2.trans hη_le_l⟩] at hgv⟩⟩
        rw [h1]
        exact isClosed_Icc.inter (isClosed_Iic.preimage (gammaClamp_continuous hl hγ_cont))
      exact (hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd).2
    have hsub : {v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η ⊆ Ioc (0 : ℝ) v₀ := by
      intro v ⟨hgv, hv⟩
      exact ⟨hv.1, le_csSup hS_bdd ⟨⟨hv.1.le, hv.2⟩, hgv.le⟩⟩
    have hμ_le : μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η) ≤ ENNReal.ofReal (γ v₀ - γ 0) := by
      calc μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)
          ≤ μ (Ioc (0 : ℝ) v₀) := measure_mono hsub
        _ = ENNReal.ofReal (γ v₀ - γ 0) :=
            gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩
              ⟨hv₀_mem.1, hv₀_mem.2.trans hη_le_l⟩
    have hnn : 0 ≤ γ v₀ - γ 0 :=
      sub_nonneg.mpr (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hv₀_mem.1, hv₀_mem.2.trans hη_le_l⟩ hv₀_mem.1)
    calc (μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal
        ≤ (ENNReal.ofReal (γ v₀ - γ 0)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hμ_le
      _ = γ v₀ - γ 0 := ENNReal.toReal_ofReal hnn
      _ ≤ y := by linarith [hγ_nn 0 ⟨le_rfl, hl.le⟩]
  -- Step 5: Finish by integrating 1 / y from γ r to γ η
  have hlog_int : IntegrableOn (fun y : ℝ => 1 / y) (Ioc (γ r) (γ η)) :=
    (continuousOn_const.div continuousOn_id fun y hy => (hc_pos.trans_le hy.1).ne').integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_mu : IntegrableOn
      (fun y : ℝ => (μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal * (1 / y ^ 2))
      (Ioc (γ r) (γ η)) := by
    have h1 := hprod_int.integral_prod_right
    refine IntegrableOn.congr_fun h1 (fun y _ => ?_) measurableSet_Ioc
    have hmeas_lt : MeasurableSet ({v : ℝ | gammaClamp l γ v < y}) :=
      measurableSet_lt (gammaClamp_continuous hl hγ_cont).measurable measurable_const
    have hae_v : (fun v : ℝ => if γ v < y then (1 / y ^ 2 : ℝ) else 0) =ᵐ[μ.restrict (Ioc 0 η)]
        Set.indicator {v : ℝ | gammaClamp l γ v < y} (fun _ => (1 / y ^ 2 : ℝ)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
      simp [Set.indicator, gammaClamp_eq ⟨hv.1.le, hv.2.trans hη_le_l⟩]
    change (∫ v in Ioc (0 : ℝ) η, (if γ v < y then (1 / y ^ 2 : ℝ) else 0) ∂μ) = _
    rw [integral_congr_ae hae_v, integral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt,
      setIntegral_const, smul_eq_mul, Measure.real]
    have hset_eq : {v : ℝ | gammaClamp l γ v < y} ∩ Ioc (0 : ℝ) η =
        {v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η := by
      ext v; simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rwa [gammaClamp_eq ⟨h2.1.le, h2.2.trans hη_le_l⟩] at h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by rwa [gammaClamp_eq ⟨h2.1.le, h2.2.trans hη_le_l⟩], h2⟩⟩
    rw [hset_eq]
  have hstep3 : ∫ y in Ioc (γ r) (γ η),
        ((μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal * (1 / y ^ 2)) ≤
      ∫ y in Ioc (γ r) (γ η), (1 / y) := by
    refine setIntegral_mono_on hint_mu hlog_int measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 < y := hc_pos.trans hy.1
    calc (μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal * (1 / y ^ 2)
        ≤ y * (1 / y ^ 2) := mul_le_mul_of_nonneg_right (hmeas_le y hy) (by positivity)
      _ = 1 / y := by field_simp [hy0.ne']
  have hlog_eq : ∫ y in Ioc (γ r) (γ η), (1 / y) = Real.log (γ η / γ r) := by
    rw [← intervalIntegral.integral_of_le hcb]
    have h1 := integral_one_div_of_pos hc_pos hb_pos
    simpa only [one_div] using h1
  have hfirst_le : (γ η - γ 0) / γ η ≤ 1 := by
    rw [div_le_one hb_pos]; linarith [hγ_nn 0 ⟨le_rfl, hl.le⟩]
  calc ∫ v in Ioc (0 : ℝ) η, (1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) ∂μ
      ≤ ∫ v in Ioc (0 : ℝ) η, (1 / max (γ r) (γ v)) ∂μ := hstep1
    _ = (γ η - γ 0) / γ η +
          ∫ y in Ioc (γ r) (γ η),
            ((μ ({v : ℝ | γ v < y} ∩ Ioc (0 : ℝ) η)).toReal * (1 / y ^ 2)) := hstep2
    _ ≤ 1 + ∫ y in Ioc (γ r) (γ η), (1 / y) := add_le_add hfirst_le hstep3
    _ = 1 + Real.log (γ η / γ r) := by rw [hlog_eq]

/-! ## Section 4: Continuous extension, near-zero bound, and boundary DCT (Delange §§3.3.2 & 4.1) -/

/-- Extending a function continuous on `{s | a < s.re}` with finite limits at every boundary point
`a + i y` (`y ≠ 0`) produces a function continuous on `{s | a ≤ s.re ∧ s ≠ a}`. -/
lemma exists_continuous_extension_halfplane {a : ℝ} {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G {s : ℂ | a < s.re})
    (hG_lim : ∀ y : ℝ, y ≠ 0 →
      ∃ L : ℂ, Tendsto G (nhdsWithin ((a : ℂ) + (y : ℂ) * Complex.I) {s : ℂ | a < s.re}) (nhds L)) :
    ∃ Gext : ℂ → ℂ,
      (∀ s : ℂ, a < s.re → Gext s = G s) ∧
      ContinuousOn Gext {s : ℂ | a ≤ s.re ∧ s ≠ (a : ℂ)} := by
  classical
  let H : Set ℂ := {s : ℂ | a < s.re}
  let Hbar : Set ℂ := {s : ℂ | a ≤ s.re ∧ s ≠ (a : ℂ)}
  let Lfun : ℝ → ℂ := fun y => if hy : y ≠ 0 then Classical.choose (hG_lim y hy) else 0
  let Gext : ℂ → ℂ := fun s => if a < s.re then G s else Lfun s.im
  have hGext_H : ∀ s : ℂ, a < s.re → Gext s = G s := fun s hs => if_pos hs
  have hL_spec : ∀ y : ℝ, (hy : y ≠ 0) →
      Tendsto G (nhdsWithin ((a : ℂ) + (y : ℂ) * Complex.I) H) (nhds (Lfun y)) := by
    intro y hy
    simp only [Lfun, dif_pos hy]
    exact Classical.choose_spec (hG_lim y hy)
  refine ⟨Gext, hGext_H, ?_⟩
  intro z hz
  rcases lt_or_eq_of_le hz.1 with hlt | heq
  · -- Interior point: `a < z.re`
    have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
    have hcont_at : ContinuousAt G z := (hG_cont z hlt).continuousAt (hopen.mem_nhds hlt)
    have hev : Gext =ᶠ[nhds z] G :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt) fun w hw => hGext_H w hw
    exact (hcont_at.congr hev.symm).continuousWithinAt
  · -- Boundary point: `z.re = a` and `z ≠ a`, so `z.im ≠ 0`
    have hy : z.im ≠ 0 := by
      intro h0
      apply hz.2
      apply Complex.ext
      · simp [heq]
      · simp [h0]
    have hz_eq : z = (a : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [heq]
      · simp
    have hGext_z : Gext z = Lfun z.im := by
      simp only [Gext, if_neg (not_lt.mpr heq.ge)]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlim := hL_spec z.im hy
    rw [← hz_eq] at hlim
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ, hδ_spec⟩ := hlim (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun w hw hwd => ?_⟩
    rw [hGext_z]
    rcases lt_or_eq_of_le hw.1 with hwlt | hweq
    · rw [hGext_H w hwlt]
      exact (hδ_spec hwlt hwd).trans (by linarith)
    · have hwy : w.im ≠ 0 := by
        intro h0
        apply hw.2
        apply Complex.ext
        · simp [hweq]
        · simp [h0]
      have hw_eq : w = (a : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [hweq]
        · simp
      have hGext_w : Gext w = Lfun w.im := by
        simp only [Gext, if_neg (not_lt.mpr hweq.ge)]
      rw [hGext_w]
      have hlim_w := hL_spec w.im hwy
      rw [← hw_eq] at hlim_w
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_w
      obtain ⟨δ', hδ', hδ'_spec⟩ := hlim_w (ε / 2) (by linarith)
      let t : ℝ := min (δ' / 2) ((δ - dist w z) / 2)
      have ht : 0 < t := lt_min (by linarith) (by linarith)
      let w' : ℂ := w + (t : ℂ)
      have hw'_H : w' ∈ H := by
        show a < (w + (t : ℂ)).re
        simp [add_re, ofReal_re, ← hweq, ht]
      have hdist_ww' : dist w' w < δ' := by
        rw [dist_eq_norm]
        have h1 : w' - w = (t : ℂ) := by simp [w']
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdist_w'z : dist w' z < δ := by
        have h1 : dist w' w ≤ (δ - dist w z) / 2 := by
          rw [dist_eq_norm]
          have h2 : w' - w = (t : ℂ) := by simp [w']
          rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
          exact min_le_right _ _
        calc dist w' z ≤ dist w' w + dist w z := dist_triangle w' w z
          _ ≤ (δ - dist w z) / 2 + dist w z := by linarith
          _ < δ := by linarith
      have h1 : dist (G w') (Lfun w.im) < ε / 2 := hδ'_spec hw'_H hdist_ww'
      have h2 : dist (G w') (Lfun z.im) < ε / 2 := hδ_spec hw'_H hdist_w'z
      calc dist (Lfun w.im) (Lfun z.im)
          ≤ dist (Lfun w.im) (G w') + dist (G w') (Lfun z.im) := dist_triangle _ _ _
        _ = dist (G w') (Lfun w.im) + dist (G w') (Lfun z.im) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε

/-- Derivative of `iteratedDeriv k F` on the open half-plane `{z | a < z.re}`. -/
lemma hasDerivAt_iteratedDeriv_laplace_sub {a A : ℝ} {α β : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (k : ℕ) {z : ℂ} (hz : a < z.re) :
    HasDerivAt
      (iteratedDeriv k (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ))))
      (iteratedDeriv (k + 1) (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ))) z) z := by
  have hφ_int : ∀ w : ℂ, a < w.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-w * (t : ℂ)) *
        (((α t - A * Real.exp (a * t) * β t : ℝ) : ℂ))) (Ici 0) := by
    intro w hw
    have hw' : 0 < (w - (a : ℂ)).re := by simp [sub_re, ofReal_re]; linarith
    have h2_raw := (hβ_int (w - (a : ℂ)) hw').const_mul (A : ℂ)
    have h2 : IntegrableOn (fun t : ℝ => Complex.exp (-w * (t : ℂ)) *
        (((A * Real.exp (a * t) * β t : ℝ) : ℂ))) (Ici 0) := by
      refine IntegrableOn.congr_fun h2_raw (fun t _ => ?_) measurableSet_Ici
      push_cast
      have hexp : Complex.exp (-(w - (a : ℂ)) * (t : ℂ)) =
          Complex.exp (-w * (t : ℂ)) * Complex.exp ((a : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    refine IntegrableOn.congr_fun ((hα_int w hw).sub h2) (fun t _ => ?_) measurableSet_Ici
    change Complex.exp (-w * (t : ℂ)) * (α t : ℂ) -
        Complex.exp (-w * (t : ℂ)) * (((A * Real.exp (a * t) * β t : ℝ) : ℂ)) = _
    push_cast; ring
  have hopen : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 := hasDerivAt_laplace_pow hφ_int k hz
  have heq : iteratedDeriv k (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ))) =ᶠ[nhds z]
      fun s => ∫ t in Ici (0 : ℝ), (-(t : ℂ)) ^ k * Complex.exp (-s * (t : ℂ)) *
        (((α t - A * Real.exp (a * t) * β t : ℝ) : ℂ)) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun s hs =>
      iteratedDeriv_laplace_sub hα_int hβ_int k hs
  have h2 := h1.congr_of_eventuallyEq heq
  rwa [← iteratedDeriv_laplace_sub hα_int hβ_int (k + 1) hz] at h2

/-- Stieltjes integration by parts applied to `F^{(p+1)}(s + u) * γ(u)` on `[0, η]`. -/
lemma Fp_stieltjes_ibp {a A l η : ℝ} (hl : 0 < l) (hη0 : 0 < η) (hηl : η ≤ l) (p : ℕ)
    {α β γ : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (hγ_cont : ContinuousOn γ (Icc 0 l)) (hγ_mono : MonotoneOn γ (Icc 0 l))
    {s : ℂ} (hs : a < s.re) :
    ∫ u in (0 : ℝ)..η,
        iteratedDeriv (p + 1) (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ)))
          (s + (u : ℂ)) * (γ u : ℂ) =
      iteratedDeriv p (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ))) (s + (η : ℂ)) *
        (γ η : ℂ) -
      iteratedDeriv p (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ))) s * (γ 0 : ℂ) -
      ∫ v in Ioc (0 : ℝ) η,
        iteratedDeriv p (fun w : ℂ => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ)))
          (s + (v : ℂ)) ∂(gammaStieltjes hl hγ_cont hγ_mono).measure := by
  set F : ℂ → ℂ := fun w => laplace α w - (A : ℂ) * laplace β (w - (a : ℂ))
  have hFp1_cont : ContinuousOn (iteratedDeriv (p + 1) F) {z : ℂ | a < z.re} := fun z hz =>
    (hasDerivAt_iteratedDeriv_laplace_sub hα_int hβ_int (p + 1) hz).continuousAt.continuousWithinAt
  have hΦ_d : ∀ u ∈ Icc (0 : ℝ) η,
      HasDerivAt (fun x : ℝ => iteratedDeriv p F (s + (x : ℂ)))
        (iteratedDeriv (p + 1) F (s + (u : ℂ))) u := by
    intro u hu
    have hre : a < (s + (u : ℂ)).re := by simp [add_re, ofReal_re]; linarith [hu.1]
    have h1 := ((hasDerivAt_iteratedDeriv_laplace_sub (A := A) hα_int hβ_int p hre).comp_const_add s (u : ℂ)).comp_ofReal
    exact h1
  have hΦ'_c : ContinuousOn (fun x : ℝ => iteratedDeriv (p + 1) F (s + (x : ℂ))) (Icc (0 : ℝ) η) := by
    refine hFp1_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) fun x hx => ?_
    show a < (s + (x : ℂ)).re
    simp [add_re, ofReal_re]; linarith [hx.1]
  simpa using stieltjes_ibp hl hη0 hηl hγ_cont hγ_mono hΦ_d hΦ'_c

/-- Near-zero integrable bound on `h(a + s)` (Delange §3.3.2):
there exist `η > 0`, `N > 0`, and `φ : ℝ → ℝ` positive, antitone, and integrable on `(0, η]`
such that `‖h(a + s)‖ ≤ N * φ ‖s‖` for all `0 < s.re` with `‖s‖ ≤ η`. -/
lemma hFun_near_zero_bound {a A l T : ℝ} (hl : 0 < l) (hT0 : 0 < T) (hTl : T ≤ l) (p : ℕ)
    {α β γ ψ : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (hγ_cont : ContinuousOn γ (Icc 0 l))
    (hγ_mono : MonotoneOn γ (Icc 0 l))
    (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u)
    (hψ_pos : ∀ t ∈ Ioc 0 T, 0 < ψ t)
    (hψ_anti : AntitoneOn ψ (Ioc 0 T))
    (hψ_int : IntegrableOn ψ (Ioc 0 T))
    (hψ_log_int : IntegrableOn (fun t : ℝ => ψ t * Real.log (1 / γ t)) (Ioc 0 T))
    (hF_bigO :
      (fun s : ℂ =>
        iteratedDeriv p (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
          ((a : ℂ) + s))
        =O[nhdsWithin 0 {s : ℂ | 0 < s.re}]
        (fun s : ℂ => ψ ‖s‖ / γ ‖s‖)) :
    ∃ (η N : ℝ) (φ : ℝ → ℝ),
      0 < η ∧ η ≤ l ∧ 0 < N ∧
      (∀ t ∈ Ioc 0 η, 0 < φ t) ∧
      AntitoneOn φ (Ioc 0 η) ∧
      IntegrableOn φ (Ioc 0 η) ∧
      ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ η →
        ‖(-1 : ℂ) ^ (p + 1) *
          ∫ u in (0 : ℝ)..l,
            iteratedDeriv (p + 1)
              (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
              ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖ ≤ N * φ ‖s‖ := by
  set F : ℂ → ℂ := fun z => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))
  set Fp : ℂ → ℂ := iteratedDeriv p F
  set Fp1 : ℂ → ℂ := iteratedDeriv (p + 1) F
  set μ := (gammaStieltjes hl hγ_cont hγ_mono).measure
  have hγ_nn := gamma_nonneg hl hγ_cont hγ_pos
  have hFp_cont : ContinuousOn Fp {z : ℂ | a < z.re} := fun z hz =>
    (hasDerivAt_iteratedDeriv_laplace_sub hα_int hβ_int p hz).continuousAt.continuousWithinAt
  have hFp1_cont : ContinuousOn Fp1 {z : ℂ | a < z.re} := fun z hz =>
    (hasDerivAt_iteratedDeriv_laplace_sub hα_int hβ_int (p + 1) hz).continuousAt.continuousWithinAt
  rw [Asymptotics.isBigO_iff] at hF_bigO
  obtain ⟨M₀, hM₀_ev⟩ := hF_bigO
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM₀_ev
  obtain ⟨δ₁, hδ₁, hM₀_bound⟩ := hM₀_ev
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set η := min (min (T / 2) (l / 2)) (δ₁ / 3)
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have h2ηT : 2 * η ≤ T := by
    have : η ≤ T / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2ηl : 2 * η ≤ l := by
    have : η ≤ l / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2ηδ : 2 * η < δ₁ := by have := min_le_right (min (T / 2) (l / 2)) (δ₁ / 3); linarith
  have hηl : η ≤ l := by linarith
  have hηT : η ≤ T := by linarith
  have hK2_compact : IsCompact (Icc (a + η) (a + η + l) ×ˢ Icc (-η) η) :=
    isCompact_Icc.prod isCompact_Icc
  have hK2_cont : ContinuousOn (fun q : ℝ × ℝ => Fp1 ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      (Icc (a + η) (a + η + l) ×ˢ Icc (-η) η) := by
    refine hFp1_cont.comp (by fun_prop : Continuous (fun q : ℝ × ℝ =>
      (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)).continuousOn ?_
    intro q hq
    show a < ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).re
    simp [add_re, ofReal_re]; linarith [hq.1.1]
  obtain ⟨K₂, hK₂⟩ := hK2_compact.exists_bound_of_continuousOn hK2_cont
  let φ : ℝ → ℝ := fun t => ψ t * (3 + Real.log (γ η / γ t))
  have hφ_pos : ∀ t ∈ Ioc (0 : ℝ) η, 0 < φ t := by
    intro t ht
    have hgt : 0 < γ t := hγ_pos t ⟨ht.1, ht.2.trans hηl⟩
    have hgle : γ t ≤ γ η := hγ_mono ⟨ht.1.le, ht.2.trans hηl⟩ ⟨hη0.le, hηl⟩ ht.2
    have hlog_nn : 0 ≤ Real.log (γ η / γ t) := Real.log_nonneg ((one_le_div hgt).mpr hgle)
    exact mul_pos (hψ_pos t ⟨ht.1, ht.2.trans hηT⟩) (by linarith)
  have hφ_anti : AntitoneOn φ (Ioc (0 : ℝ) η) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hgt₁ : 0 < γ t₁ := hγ_pos t₁ ⟨ht₁.1, ht₁.2.trans hηl⟩
    have hgt₂ : 0 < γ t₂ := hγ_pos t₂ ⟨ht₂.1, ht₂.2.trans hηl⟩
    have hgη : 0 < γ η := hγ_pos η ⟨hη0, hηl⟩
    have hg12 : γ t₁ ≤ γ t₂ := hγ_mono ⟨ht₁.1.le, ht₁.2.trans hηl⟩ ⟨ht₂.1.le, ht₂.2.trans hηl⟩ hle
    have hg2η : γ t₂ ≤ γ η := hγ_mono ⟨ht₂.1.le, ht₂.2.trans hηl⟩ ⟨hη0.le, hηl⟩ ht₂.2
    have hψ12 : ψ t₂ ≤ ψ t₁ := hψ_anti ⟨ht₁.1, ht₁.2.trans hηT⟩ ⟨ht₂.1, ht₂.2.trans hηT⟩ hle
    have hlog12 : Real.log (γ η / γ t₂) ≤ Real.log (γ η / γ t₁) :=
      Real.log_le_log (div_pos hgη hgt₂) (div_le_div_of_nonneg_left hgη.le hgt₁ hg12)
    have hlog2_nn : 0 ≤ Real.log (γ η / γ t₂) := Real.log_nonneg ((one_le_div hgt₂).mpr hg2η)
    exact mul_le_mul hψ12 (by linarith) (by linarith) (hψ_pos t₁ ⟨ht₁.1, ht₁.2.trans hηT⟩).le
  have hφ_int_Ioc : IntegrableOn φ (Ioc (0 : ℝ) η) := by
    have h1 := hψ_int.mono_set (Ioc_subset_Ioc_right hηT)
    have h2 := hψ_log_int.mono_set (Ioc_subset_Ioc_right hηT)
    have hcomb := (h1.const_mul (3 + Real.log (γ η))).add h2
    refine IntegrableOn.congr_fun hcomb (fun t ht => ?_) measurableSet_Ioc
    have hgt : 0 < γ t := hγ_pos t ⟨ht.1, ht.2.trans hηl⟩
    have hgη : 0 < γ η := hγ_pos η ⟨hη0, hηl⟩
    have hlog : Real.log (γ η / γ t) = Real.log (γ η) + Real.log (1 / γ t) := by
      rw [one_div, Real.log_div hgη.ne' hgt.ne', Real.log_inv]; ring
    change (3 + Real.log (γ η)) * ψ t + ψ t * Real.log (1 / γ t) = φ t
    dsimp only [φ]; rw [hlog]; ring
  set N : ℝ := M + (max K₂ 0 * ∫ u in η..l, γ u) / (3 * ψ η)
  have hN_pos : 0 < N := by
    have h1 : 0 ≤ (max K₂ 0 * ∫ u in η..l, γ u) / (3 * ψ η) := by
      refine div_nonneg (mul_nonneg (le_max_right _ _) ?_) (by linarith [hψ_pos η ⟨hη0, hηT⟩])
      exact intervalIntegral.integral_nonneg hηl fun u hu => hγ_nn u ⟨hη0.le.trans hu.1, hu.2⟩
    linarith
  refine ⟨η, N, φ, hη0, hηl, hN_pos, hφ_pos, hφ_anti, hφ_int_Ioc, fun s hs_re hs_le => ?_⟩
  set r := ‖s‖
  have hr0 : 0 < r := lt_of_lt_of_le hs_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm s))
  have hre_as : a < ((a : ℂ) + s).re := by simp [add_re, ofReal_re]; linarith
  have hint_part : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ l →
      IntervalIntegrable (fun u : ℝ => Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)) volume c₁ c₂ := by
    intro c₁ c₂ hc₁ hle hc₂
    have hc : ContinuousOn (fun u : ℝ => Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)) (Icc c₁ c₂) := by
      refine (hFp1_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) ?_).mul
        (Complex.continuous_ofReal.comp_continuousOn (hγ_cont.mono (Icc_subset_Icc hc₁ hc₂)))
      intro u hu
      show a < ((a : ℂ) + s + (u : ℂ)).re
      simp [add_re, ofReal_re]; linarith [hc₁, hu.1]
    exact hc.intervalIntegrable_of_Icc hle
  have hsplit : (-1 : ℂ) ^ (p + 1) * ∫ u in (0 : ℝ)..l, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ) =
      (-1 : ℂ) ^ (p + 1) *
        ((∫ u in (0 : ℝ)..η, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)) +
         (∫ u in η..l, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint_part 0 η le_rfl hη0.le hηl) (hint_part η l hη0.le hηl le_rfl)]
  have htail_bound : ‖∫ u in η..l, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖ ≤
      max K₂ 0 * ∫ u in η..l, γ u := by
    rw [intervalIntegral.integral_of_le hηl, intervalIntegral.integral_of_le hηl]
    calc ‖∫ u in Ioc η l, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖
        ≤ ∫ u in Ioc η l, ‖Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc η l, max K₂ 0 * γ u := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu => ?_
          · exact (hint_part η l hη0.le hηl le_rfl).1.norm
          · exact ((hγ_cont.mono (Icc_subset_Icc hη0.le le_rfl)).const_mul _).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hγ_nn u ⟨hη0.le.trans hu.1.le, hu.2⟩)]
            have hs_re_le : s.re ≤ η := (le_abs_self _).trans ((Complex.abs_re_le_norm s).trans hs_le)
            have hs_im_le : |s.im| ≤ η := (Complex.abs_im_le_norm s).trans hs_le
            have hq_mem : (a + s.re + u, s.im) ∈ Icc (a + η) (a + η + l) ×ˢ Icc (-η) η :=
              ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, abs_le.mp hs_im_le⟩
            have hz_eq : (a : ℂ) + s + (u : ℂ) = ((a + s.re + u : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            have hb1 : ‖Fp1 ((a : ℂ) + s + (u : ℂ))‖ ≤ max K₂ 0 := by
              rw [hz_eq]
              exact (hK₂ _ hq_mem).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right hb1 (hγ_nn u ⟨hη0.le.trans hu.1.le, hu.2⟩)
      _ = max K₂ 0 * ∫ u in Ioc η l, γ u := integral_const_mul _ _
  have hFp_sv : ∀ v ∈ Icc (0 : ℝ) η,
      ‖Fp ((a : ℂ) + s + (v : ℂ))‖ ≤ M * (ψ r / γ (Real.sqrt (r ^ 2 + v ^ 2))) := by
    intro v hv
    have hsv_re : 0 < (s + (v : ℂ)).re := by simp [add_re, ofReal_re]; linarith [hv.1]
    have hsv_norm_lo : Real.sqrt (r ^ 2 + v ^ 2) ≤ ‖s + (v : ℂ)‖ := by
      have hsq : r ^ 2 + v ^ 2 ≤ ‖s + (v : ℂ)‖ ^ 2 := by
        have hr2 : r ^ 2 = s.re ^ 2 + s.im ^ 2 := by
          dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have h2 : ‖s + (v : ℂ)‖ ^ 2 = (s.re + v) ^ 2 + s.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        nlinarith [hv.1]
      calc Real.sqrt (r ^ 2 + v ^ 2) ≤ Real.sqrt (‖s + (v : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖s + (v : ℂ)‖ := Real.sqrt_sq (norm_nonneg _)
    have hsv_norm_hi : ‖s + (v : ℂ)‖ ≤ 2 * η := by
      calc ‖s + (v : ℂ)‖ ≤ ‖s‖ + ‖(v : ℂ)‖ := norm_add_le _ _
        _ = r + v := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
        _ ≤ 2 * η := by linarith [hv.2]
    have hsv_lt_δ : dist (s + (v : ℂ)) 0 < δ₁ := by
      rw [dist_zero_right]; exact hsv_norm_hi.trans_lt h2ηδ
    have hbig := hM₀_bound hsv_lt_δ hsv_re
    have hpos_sv : 0 < ‖s + (v : ℂ)‖ :=
      lt_of_lt_of_le hsv_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hψ_sv_pos : 0 < ψ ‖s + (v : ℂ)‖ := hψ_pos _ ⟨hpos_sv, hsv_norm_hi.trans h2ηT⟩
    have hγ_sv_pos : 0 < γ ‖s + (v : ℂ)‖ := hγ_pos _ ⟨hpos_sv, hsv_norm_hi.trans h2ηl⟩
    have hγ_sq_pos : 0 < γ (Real.sqrt (r ^ 2 + v ^ 2)) := by
      have hpos_sq : 0 < Real.sqrt (r ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      exact hγ_pos _ ⟨hpos_sq, hsv_norm_lo.trans (hsv_norm_hi.trans h2ηl)⟩
    have hr_le_sv : r ≤ ‖s + (v : ℂ)‖ := by
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
        _ ≤ Real.sqrt (r ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ ‖s + (v : ℂ)‖ := hsv_norm_lo
    have hψ_le : ψ ‖s + (v : ℂ)‖ ≤ ψ r :=
      hψ_anti ⟨hr0, hs_le.trans hηT⟩ ⟨hpos_sv, hsv_norm_hi.trans h2ηT⟩ hr_le_sv
    have hγ_le : γ (Real.sqrt (r ^ 2 + v ^ 2)) ≤ γ ‖s + (v : ℂ)‖ :=
      hγ_mono ⟨Real.sqrt_nonneg _, hsv_norm_lo.trans (hsv_norm_hi.trans h2ηl)⟩
        ⟨norm_nonneg _, hsv_norm_hi.trans h2ηl⟩ hsv_norm_lo
    have hnorm_rhs : ‖ψ ‖s + (v : ℂ)‖ / γ ‖s + (v : ℂ)‖‖ = ψ ‖s + (v : ℂ)‖ / γ ‖s + (v : ℂ)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hψ_sv_pos hγ_sv_pos)]
    have hadd : (a : ℂ) + (s + (v : ℂ)) = (a : ℂ) + s + (v : ℂ) := by ring
    rw [hadd, hnorm_rhs] at hbig
    have hdiv_le : ψ ‖s + (v : ℂ)‖ / γ ‖s + (v : ℂ)‖ ≤ ψ r / γ (Real.sqrt (r ^ 2 + v ^ 2)) :=
      div_le_div₀ (hψ_pos r ⟨hr0, hs_le.trans hηT⟩).le hψ_le hγ_sq_pos hγ_le
    calc ‖Fp ((a : ℂ) + s + (v : ℂ))‖
        ≤ M₀ * (ψ ‖s + (v : ℂ)‖ / γ ‖s + (v : ℂ)‖) := hbig
      _ ≤ M * (ψ ‖s + (v : ℂ)‖ / γ ‖s + (v : ℂ)‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hψ_sv_pos hγ_sv_pos).le
      _ ≤ M * (ψ r / γ (Real.sqrt (r ^ 2 + v ^ 2))) :=
          mul_le_mul_of_nonneg_left hdiv_le hM_pos.le
  have hhead_bound : ‖∫ u in (0 : ℝ)..η, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖ ≤ M * φ r := by
    rw [Fp_stieltjes_ibp hl hη0 hηl p hα_int hβ_int hγ_cont hγ_mono hre_as]
    have ht1 : ‖Fp ((a : ℂ) + s + (η : ℂ)) * (γ η : ℂ)‖ ≤ M * ψ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ_nn η ⟨hη0.le, hηl⟩)]
      have h1 := hFp_sv η ⟨hη0.le, le_rfl⟩
      have hη_le_sq : η ≤ Real.sqrt (r ^ 2 + η ^ 2) := by
        calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη0.le).symm
          _ ≤ Real.sqrt (r ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hsq_le_l : Real.sqrt (r ^ 2 + η ^ 2) ≤ l := by
        have h2 : r ^ 2 + η ^ 2 ≤ (2 * η) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by linarith)]; exact h2ηl)
      have hγ_le : γ η ≤ γ (Real.sqrt (r ^ 2 + η ^ 2)) :=
        hγ_mono ⟨hη0.le, hηl⟩ ⟨Real.sqrt_nonneg _, hsq_le_l⟩ hη_le_sq
      have hγ_sq_pos : 0 < γ (Real.sqrt (r ^ 2 + η ^ 2)) :=
        hγ_pos _ ⟨Real.sqrt_pos.mpr (by nlinarith), hsq_le_l⟩
      calc ‖Fp ((a : ℂ) + s + (η : ℂ))‖ * γ η
          ≤ M * (ψ r / γ (Real.sqrt (r ^ 2 + η ^ 2))) * γ η :=
            mul_le_mul_of_nonneg_right h1 (hγ_nn η ⟨hη0.le, hηl⟩)
        _ = M * ψ r * (γ η / γ (Real.sqrt (r ^ 2 + η ^ 2))) := by ring
        _ ≤ M * ψ r * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one hγ_sq_pos).mpr hγ_le)
              (mul_pos hM_pos (hψ_pos r ⟨hr0, hs_le.trans hηT⟩)).le
        _ = M * ψ r := mul_one _
    have ht2 : ‖Fp ((a : ℂ) + s) * (γ 0 : ℂ)‖ ≤ M * ψ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ_nn 0 ⟨le_rfl, hl.le⟩)]
      have h1 := hFp_sv 0 ⟨le_rfl, hη0.le⟩
      simp only [ofReal_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Real.sqrt_sq hr0.le] at h1
      have hγ0_le : γ 0 ≤ γ r := hγ_mono ⟨le_rfl, hl.le⟩ ⟨hr0.le, hs_le.trans hηl⟩ hr0.le
      have hγr_pos : 0 < γ r := hγ_pos r ⟨hr0, hs_le.trans hηl⟩
      calc ‖Fp ((a : ℂ) + s)‖ * γ 0
          ≤ M * (ψ r / γ r) * γ 0 := mul_le_mul_of_nonneg_right h1 (hγ_nn 0 ⟨le_rfl, hl.le⟩)
        _ = M * ψ r * (γ 0 / γ r) := by ring
        _ ≤ M * ψ r * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hγr_pos).mpr hγ0_le)
              (mul_pos hM_pos (hψ_pos r ⟨hr0, hs_le.trans hηT⟩)).le
        _ = M * ψ r := mul_one _
    have ht3 : ‖∫ v in Ioc (0 : ℝ) η, Fp ((a : ℂ) + s + (v : ℂ)) ∂μ‖ ≤
        M * ψ r * (1 + Real.log (γ η / γ r)) := by
      have : IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) η)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ,
          gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hη0.le, hηl⟩]
        exact ENNReal.ofReal_lt_top
      have hint_Fp : IntegrableOn (fun v : ℝ => ‖Fp ((a : ℂ) + s + (v : ℂ))‖) (Ioc 0 η) μ := by
        have hc : ContinuousOn (fun v : ℝ => Fp ((a : ℂ) + s + (v : ℂ))) (Icc 0 η) := by
          refine hFp_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) fun v hv => ?_
          show a < ((a : ℂ) + s + (v : ℂ)).re
          simp [add_re, ofReal_re]; linarith [hv.1]
        obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        refine (integrable_const (max C₀ 0)).mono'
          ((hc.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (hC₀ v (Ioc_subset_Icc_self hv)).trans (le_max_left _ _)
      have hint_rhs : IntegrableOn (fun v : ℝ => M * ψ r * (1 / γ (Real.sqrt (r ^ 2 + v ^ 2))))
          (Ioc 0 η) μ := by
        have hc : ContinuousOn (fun v : ℝ => 1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) (Icc 0 η) := by
          refine continuousOn_const.div ?_ (fun v hv => ?_)
          · refine hγ_cont.comp ((continuous_const.add (continuous_pow 2)).sqrt.continuousOn) fun v hv => ?_
            refine ⟨Real.sqrt_nonneg _, ?_⟩
            have h1 : r ^ 2 + v ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hv.1, hv.2]
            exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by linarith)]; exact h2ηl)
          · have hpos : 0 < Real.sqrt (r ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
            have hle : Real.sqrt (r ^ 2 + v ^ 2) ≤ l := by
              have h1 : r ^ 2 + v ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hv.1, hv.2]
              exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by linarith)]; exact h2ηl)
            exact (hγ_pos _ ⟨hpos, hle⟩).ne'
        obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.const_mul (M * ψ r))
        refine (integrable_const (max C₁ 0)).mono'
          (((hc.const_mul _).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
        exact (hC₁ v (Ioc_subset_Icc_self hv)).trans (le_max_left _ _)
      calc ‖∫ v in Ioc (0 : ℝ) η, Fp ((a : ℂ) + s + (v : ℂ)) ∂μ‖
          ≤ ∫ v in Ioc (0 : ℝ) η, ‖Fp ((a : ℂ) + s + (v : ℂ))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v in Ioc (0 : ℝ) η, M * ψ r * (1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) ∂μ := by
            refine setIntegral_mono_on hint_Fp hint_rhs measurableSet_Ioc fun v hv => ?_
            have h1 := hFp_sv v (Ioc_subset_Icc_self hv)
            simpa [div_eq_mul_inv, mul_assoc] using h1
        _ = M * ψ r * ∫ v in Ioc (0 : ℝ) η, (1 / γ (Real.sqrt (r ^ 2 + v ^ 2))) ∂μ :=
            integral_const_mul _ _
        _ ≤ M * ψ r * (1 + Real.log (γ η / γ r)) :=
            mul_le_mul_of_nonneg_left
              (stieltjes_inv_gamma_bound hl hr0 hs_le h2ηl hγ_cont hγ_mono hγ_pos)
              (mul_pos hM_pos (hψ_pos r ⟨hr0, hs_le.trans hηT⟩)).le
    have htri : ‖Fp ((a : ℂ) + s + (η : ℂ)) * (γ η : ℂ) - Fp ((a : ℂ) + s) * (γ 0 : ℂ) -
          ∫ v in Ioc (0 : ℝ) η, Fp ((a : ℂ) + s + (v : ℂ)) ∂μ‖ ≤
        ‖Fp ((a : ℂ) + s + (η : ℂ)) * (γ η : ℂ)‖ + ‖Fp ((a : ℂ) + s) * (γ 0 : ℂ)‖ +
          ‖∫ v in Ioc (0 : ℝ) η, Fp ((a : ℂ) + s + (v : ℂ)) ∂μ‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    calc ‖Fp ((a : ℂ) + s + (η : ℂ)) * (γ η : ℂ) - Fp ((a : ℂ) + s) * (γ 0 : ℂ) -
            ∫ v in Ioc (0 : ℝ) η, Fp ((a : ℂ) + s + (v : ℂ)) ∂μ‖
        ≤ M * ψ r + M * ψ r + M * ψ r * (1 + Real.log (γ η / γ r)) := by linarith
      _ = M * φ r := by dsimp only [φ]; ring
  have hφ_ge : 3 * ψ η ≤ φ r := by
    have hψr : ψ η ≤ ψ r := hψ_anti ⟨hr0, hs_le.trans hηT⟩ ⟨hη0, hηT⟩ hs_le
    have hlog_nn : 0 ≤ Real.log (γ η / γ r) :=
      Real.log_nonneg ((one_le_div (hγ_pos r ⟨hr0, hs_le.trans hηl⟩)).mpr
        (hγ_mono ⟨hr0.le, hs_le.trans hηl⟩ ⟨hη0.le, hηl⟩ hs_le))
    dsimp only [φ]
    nlinarith [hψ_pos η ⟨hη0, hηT⟩]
  have htail_le : max K₂ 0 * ∫ u in η..l, γ u ≤
      ((max K₂ 0 * ∫ u in η..l, γ u) / (3 * ψ η)) * φ r := by
    have h3ψ : 0 < 3 * ψ η := by linarith [hψ_pos η ⟨hη0, hηT⟩]
    have hnn : 0 ≤ max K₂ 0 * ∫ u in η..l, γ u :=
      mul_nonneg (le_max_right _ _)
        (intervalIntegral.integral_nonneg hηl fun u hu => hγ_nn u ⟨hη0.le.trans hu.1, hu.2⟩)
    have hψ_ne : ψ η ≠ 0 := (hψ_pos η ⟨hη0, hηT⟩).ne'
    calc max K₂ 0 * ∫ u in η..l, γ u
        = ((max K₂ 0 * ∫ u in η..l, γ u) / (3 * ψ η)) * (3 * ψ η) := by field_simp [hψ_ne]
      _ ≤ ((max K₂ 0 * ∫ u in η..l, γ u) / (3 * ψ η)) * φ r :=
          mul_le_mul_of_nonneg_left hφ_ge (div_nonneg hnn h3ψ.le)
  rw [hsplit, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖(∫ u in (0 : ℝ)..η, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)) +
          (∫ u in η..l, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ))‖
      ≤ ‖∫ u in (0 : ℝ)..η, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖ +
        ‖∫ u in η..l, Fp1 ((a : ℂ) + s + (u : ℂ)) * (γ u : ℂ)‖ := norm_add_le _ _
    _ ≤ M * φ r + ((max K₂ 0 * ∫ u in η..l, γ u) / (3 * ψ η)) * φ r :=
        add_le_add hhead_bound (htail_bound.trans htail_le)
    _ = N * φ r := by dsimp only [N]; ring

/-- Main boundary-convergence result of Delange §§3.3.2 & 4.1:
There exists `g : ℝ → ℂ` integrable on every `[-2λ, 2λ]` such that for every `λ > 0`, every
`ξ : ℝ`, and every continuous `k : ℝ → ℝ`, as `ε → 0⁺`,
`∫ y in (-2λ)..(2λ), h(a + ε + iy) * k(y) * e^{iξy} dy → ∫ y in (-2λ)..(2λ), g(y) * k(y) * e^{iξy} dy`. -/
lemma boundary_dct {a A l T : ℝ} (hl : 0 < l) (hT0 : 0 < T) (hTl : T ≤ l) (p : ℕ)
    {α β γ ψ : ℝ → ℝ}
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (hγ_cont : ContinuousOn γ (Icc 0 l))
    (hγ_mono : MonotoneOn γ (Icc 0 l))
    (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u)
    (hF_lim : ∀ y : ℝ, y ≠ 0 →
      ∃ L : ℂ,
        Tendsto
          (iteratedDeriv p (fun s : ℂ => laplace α s - (A : ℂ) * laplace β (s - (a : ℂ))))
          (nhdsWithin ((a : ℂ) + (y : ℂ) * Complex.I) {s : ℂ | a < s.re})
          (nhds L))
    (hψ_pos : ∀ t ∈ Ioc 0 T, 0 < ψ t)
    (hψ_anti : AntitoneOn ψ (Ioc 0 T))
    (hψ_int : IntegrableOn ψ (Ioc 0 T))
    (hψ_log_int : IntegrableOn (fun t : ℝ => ψ t * Real.log (1 / γ t)) (Ioc 0 T))
    (hF_bigO :
      (fun s : ℂ =>
        iteratedDeriv p (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
          ((a : ℂ) + s))
        =O[nhdsWithin 0 {s : ℂ | 0 < s.re}]
        (fun s : ℂ => ψ ‖s‖ / γ ‖s‖)) :
    ∃ g : ℝ → ℂ,
      ∀ (lam : ℝ), 0 < lam →
        IntegrableOn g (Ioc (-2 * lam) (2 * lam)) ∧
        ∀ (k : ℝ → ℝ), Continuous k → ∀ (ξ : ℝ),
          Tendsto
            (fun ε : ℝ =>
              ∫ y in (-2 * lam)..(2 * lam),
                ((-1 : ℂ) ^ (p + 1) *
                  ∫ u in (0 : ℝ)..l,
                    iteratedDeriv (p + 1)
                      (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
                      ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (u : ℂ)) * (γ u : ℂ)) *
                (k y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)))
            (nhdsWithin 0 (Ioi 0))
            (nhds (∫ y in (-2 * lam)..(2 * lam),
              g y * (k y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)))) := by
  set F : ℂ → ℂ := fun z => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))
  set Fp : ℂ → ℂ := iteratedDeriv p F
  set Fp1 : ℂ → ℂ := iteratedDeriv (p + 1) F
  set hFun : ℂ → ℂ := fun s => (-1 : ℂ) ^ (p + 1) * ∫ u in (0 : ℝ)..l, Fp1 (s + (u : ℂ)) * (γ u : ℂ)
  set μ := (gammaStieltjes hl hγ_cont hγ_mono).measure
  have hγ_nn := gamma_nonneg hl hγ_cont hγ_pos
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFp_cont : ContinuousOn Fp {z : ℂ | a < z.re} := fun z hz =>
    (hasDerivAt_iteratedDeriv_laplace_sub hα_int hβ_int p hz).continuousAt.continuousWithinAt
  obtain ⟨FpExt, hFpExt_eq, hFpExt_cont⟩ := exists_continuous_extension_halfplane hFp_cont hF_lim
  obtain ⟨η, N, φ, hη0, _, hN_pos, _, hφ_anti, hφ_int_Ioc, hh_near_zero⟩ :=
    hFun_near_zero_bound hl hT0 hTl p hα_int hβ_int hγ_cont hγ_mono hγ_pos
      hψ_pos hψ_anti hψ_int hψ_log_int hF_bigO
  have hμ_fin : IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) l)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,
      gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩]
    exact ENNReal.ofReal_lt_top
  let g : ℝ → ℂ := fun y =>
    (-1 : ℂ) ^ (p + 1) *
      (FpExt ((a : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) * (γ l : ℂ) -
        FpExt ((a : ℂ) + (y : ℂ) * Complex.I) * (γ 0 : ℂ) -
        ∫ v in Ioc (0 : ℝ) l, FpExt ((a : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ)
  have hpt_lim : ∀ y : ℝ, y ≠ 0 →
      Tendsto (fun ε : ℝ => hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (g y)) := by
    intro y hy
    have hK_compact : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) l)) :=
      isCompact_Icc.prod isCompact_Icc
    have hmap_sub : ∀ q ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) l),
        (a : ℂ) + (q.1 : ℂ) + (y : ℂ) * Complex.I + (q.2 : ℂ) ∈ {z : ℂ | a ≤ z.re ∧ z ≠ (a : ℂ)} := by
      intro q hq
      refine ⟨?_, ?_⟩
      · show a ≤ ((a : ℂ) + (q.1 : ℂ) + (y : ℂ) * Complex.I + (q.2 : ℂ)).re
        simp [Complex.add_re, Complex.ofReal_re]; linarith [hq.1.1, hq.2.1]
      · intro heq
        have him := congrArg Complex.im heq
        simp [Complex.add_im, Complex.ofReal_im] at him
        exact hy him
    have hcomp_cont : ContinuousOn
        (fun q : ℝ × ℝ => FpExt ((a : ℂ) + (q.1 : ℂ) + (y : ℂ) * Complex.I + (q.2 : ℂ)))
        ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) l)) :=
      hFpExt_cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        (a : ℂ) + (q.1 : ℂ) + (y : ℂ) * Complex.I + (q.2 : ℂ)).continuousOn hmap_sub
    obtain ⟨Cy, hCy⟩ := hK_compact.exists_bound_of_continuousOn hcomp_cont
    have hIBP_eq :
        (fun ε : ℝ => hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))]
          fun ε : ℝ => (-1 : ℂ) ^ (p + 1) *
            (FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) * (γ l : ℂ) -
              FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (γ 0 : ℂ) -
              ∫ v in Ioc (0 : ℝ) l, FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hs : a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I).re := by
        simp [add_re, ofReal_re]; linarith
      dsimp only [hFun]
      rw [Fp_stieltjes_ibp hl hl le_rfl p hα_int hβ_int hγ_cont hγ_mono hs]
      congr 1
      have hre_l : a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)).re := by
        simp [add_re, ofReal_re]; linarith
      have heq_l : FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) =
          Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) := hFpExt_eq _ hre_l
      have heq_0 : FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) =
          Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) := hFpExt_eq _ hs
      change Fp _ * (γ l : ℂ) - Fp _ * (γ 0 : ℂ) - ∫ v in Ioc (0 : ℝ) l, Fp _ ∂μ = _
      rw [heq_l, heq_0]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      have hre_v : a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)).re := by
        simp [add_re, ofReal_re]; linarith [hv.1]
      exact (hFpExt_eq _ hre_v).symm
    refine Tendsto.congr' hIBP_eq.symm ?_
    have ht_pt : ∀ v : ℝ, 0 ≤ v →
        Tendsto (fun ε : ℝ => FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)))
          (nhdsWithin 0 (Ioi (0 : ℝ)))
          (nhds (FpExt ((a : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)))) := by
      intro v hv
      have hmap : Continuous (fun ε : ℝ => (a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) := by fun_prop
      have h0 : (a : ℂ) + (y : ℂ) * Complex.I + (v : ℂ) ∈ {z : ℂ | a ≤ z.re ∧ z ≠ (a : ℂ)} := by
        refine ⟨by show a ≤ _; simp [Complex.add_re, Complex.ofReal_re]; linarith, fun heq => hy ?_⟩
        have him := congrArg Complex.im heq; simpa [Complex.add_im, Complex.ofReal_im] using him
      have hc := (hFpExt_cont _ h0).tendsto
      refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have h0_eq : (a : ℂ) + ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I + (v : ℂ) =
            (a : ℂ) + (y : ℂ) * Complex.I + (v : ℂ) := by simp
        rw [← h0_eq]
        exact (hmap.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        refine ⟨by show a ≤ _; simp [Complex.add_re, Complex.ofReal_re]; linarith, fun heq => hy ?_⟩
        have him := congrArg Complex.im heq; simpa [Complex.add_im, Complex.ofReal_im] using him
    have ht1 := ht_pt l hl.le
    have ht2 : Tendsto (fun ε : ℝ => FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (FpExt ((a : ℂ) + (y : ℂ) * Complex.I))) := by
      simpa using ht_pt 0 le_rfl
    have ht3 : Tendsto
        (fun ε : ℝ => ∫ v in Ioc (0 : ℝ) l, FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ)
        (nhdsWithin 0 (Ioi (0 : ℝ)))
        (nhds (∫ v in Ioc (0 : ℝ) l, FpExt ((a : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => max Cy 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hc : ContinuousOn (fun v : ℝ => FpExt ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)))
            (Ioc 0 l) := by
          refine hFpExt_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) fun v hv => ?_
          refine ⟨by show a ≤ _; simp [Complex.add_re, Complex.ofReal_re]; linarith [hv.1], fun heq => hy ?_⟩
          have him := congrArg Complex.im heq; simpa [Complex.add_im, Complex.ofReal_im] using him
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
        exact (hCy (ε, v) ⟨⟨hε.1.le, hε.2⟩, Ioc_subset_Icc_self hv⟩).trans (le_max_left _ _)
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ht_pt v hv.1.le)
    exact (((ht1.mul_const _).sub (ht2.mul_const _)).sub ht3).const_mul _
  refine ⟨g, fun lam hlam => ?_⟩
  set ρ := min (η / 2) lam
  have hρ0 : 0 < ρ := lt_min (by linarith) hlam
  have hρ_le_η : ρ ≤ η / 2 := min_le_left _ _
  have hρ_le_lam : ρ ≤ lam := min_le_right _ _
  have hout_bound : ∃ C_out : ℝ, 0 ≤ C_out ∧
      ∀ ε ∈ Ioc (0 : ℝ) ρ, ∀ y ∈ Icc (-2 * lam) (2 * lam), ρ ≤ |y| →
        ‖hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_out := by
    let S_y : Set ℝ := Icc (-2 * lam) (-ρ) ∪ Icc ρ (2 * lam)
    have hK_comp : IsCompact ((Icc (0 : ℝ) ρ ×ˢ S_y) ×ˢ Icc (0 : ℝ) l) :=
      (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).prod isCompact_Icc
    have hmap_sub : ∀ q ∈ (Icc (0 : ℝ) ρ ×ˢ S_y) ×ˢ Icc (0 : ℝ) l,
        (a : ℂ) + (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I + (q.2 : ℂ) ∈
          {z : ℂ | a ≤ z.re ∧ z ≠ (a : ℂ)} := by
      intro q hq
      refine ⟨by show a ≤ _; simp [Complex.add_re, Complex.ofReal_re]; linarith [hq.1.1.1, hq.2.1], fun heq => ?_⟩
      have him := congrArg Complex.im heq
      simp [Complex.add_im, Complex.ofReal_im] at him
      have hyS : q.1.2 ∈ S_y := hq.1.2
      rcases hyS with hneg | hpos
      · linarith [hneg.2, hρ0]
      · linarith [hpos.1, hρ0]
    have hcomp_cont : ContinuousOn
        (fun q : (ℝ × ℝ) × ℝ => FpExt ((a : ℂ) + (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I + (q.2 : ℂ)))
        ((Icc (0 : ℝ) ρ ×ˢ S_y) ×ˢ Icc (0 : ℝ) l) :=
      hFpExt_cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (a : ℂ) + (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I + (q.2 : ℂ)).continuousOn hmap_sub
    obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn hcomp_cont
    refine ⟨max C₀ 0 * (3 * γ l),
      mul_nonneg (le_max_right _ _) (by linarith [hγ_nn l ⟨hl.le, le_rfl⟩]), fun ε hε y hy hya => ?_⟩
    have hyS : y ∈ S_y := by
      rcases le_or_gt 0 y with hy0 | hy0
      · right; exact ⟨by rwa [abs_of_nonneg hy0] at hya, hy.2⟩
      · left; exact ⟨hy.1, by rw [abs_of_neg hy0] at hya; linarith⟩
    have hs_re : a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I).re := by
      simp [add_re, ofReal_re]; linarith [hε.1]
    dsimp only [hFun]
    rw [Fp_stieltjes_ibp hl hl le_rfl p hα_int hβ_int hγ_cont hγ_mono hs_re,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hb_at : ∀ v ∈ Icc (0 : ℝ) l,
        ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ))‖ ≤ max C₀ 0 := by
      intro v hv
      have hre : a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)).re := by
        simp [add_re, ofReal_re]; linarith [hε.1, hv.1]
      rw [← hFpExt_eq _ hre]
      exact (hC₀ ((ε, y), v) ⟨⟨⟨hε.1.le, hε.2⟩, hyS⟩, hv⟩).trans (le_max_left _ _)
    have hb1 : ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) * (γ l : ℂ)‖ ≤ max C₀ 0 * γ l := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ_nn l ⟨hl.le, le_rfl⟩)]
      exact mul_le_mul_of_nonneg_right (hb_at l ⟨hl.le, le_rfl⟩) (hγ_nn l ⟨hl.le, le_rfl⟩)
    have hb2 : ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (γ 0 : ℂ)‖ ≤ max C₀ 0 * γ l := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ_nn 0 ⟨le_rfl, hl.le⟩)]
      have h1 := hb_at 0 ⟨le_rfl, hl.le⟩
      simp only [ofReal_zero, add_zero] at h1
      exact (mul_le_mul_of_nonneg_right h1 (hγ_nn 0 ⟨le_rfl, hl.le⟩)).trans
        (mul_le_mul_of_nonneg_left (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩ hl.le) (le_max_right _ _))
    have hb3 : ‖∫ v in Ioc (0 : ℝ) l, Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ‖ ≤
        max C₀ 0 * γ l := by
      calc ‖∫ v in Ioc (0 : ℝ) l, Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ‖
          ≤ ∫ v in Ioc (0 : ℝ) l, ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc (0 : ℝ) l, max C₀ 0 ∂μ := by
            refine setIntegral_mono_on ?_ (integrable_const _) measurableSet_Ioc fun v hv =>
              hb_at v (Ioc_subset_Icc_self hv)
            have hc : ContinuousOn (fun v : ℝ => Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)))
                (Icc 0 l) := by
              refine hFp_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) fun v hv => ?_
              show a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)).re
              simp [add_re, ofReal_re]; linarith [hε.1, hv.1]
            refine (integrable_const (max C₀ 0)).mono'
              ((hc.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
            refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact hb_at v (Ioc_subset_Icc_self hv)
        _ = (μ (Ioc (0 : ℝ) l)).toReal * max C₀ 0 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ γ l * max C₀ 0 := by
            rw [gammaStieltjes_measure_Ioc hl hγ_cont hγ_mono ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (hγ_mono ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩ hl.le))]
            exact mul_le_mul_of_nonneg_right (by linarith [hγ_nn 0 ⟨le_rfl, hl.le⟩]) (le_max_right _ _)
        _ = max C₀ 0 * γ l := mul_comm _ _
    have htri : ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) * (γ l : ℂ) -
          Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (γ 0 : ℂ) -
          ∫ v in Ioc (0 : ℝ) l, Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ‖ ≤
        ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) * (γ l : ℂ)‖ +
          ‖Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (γ 0 : ℂ)‖ +
          ‖∫ v in Ioc (0 : ℝ) l, Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  obtain ⟨C_out, _, hCout⟩ := hout_bound
  let D : ℝ → ℝ := fun y => if |y| < ρ then N * φ |y| else C_out
  have hD_int : IntegrableOn D (Ioc (-2 * lam) (2 * lam)) := by
    have hφ_pos_int : IntegrableOn (fun y : ℝ => N * φ y) (Ioc 0 ρ) :=
      (hφ_int_Ioc.mono_set (Ioc_subset_Ioc_right (by linarith))).const_mul N
    have hφ_neg_int : IntegrableOn (fun y : ℝ => N * φ (-y)) (Ioo (-ρ) 0) := by
      have hcomp := (hφ_pos_int.mono_set Ioo_subset_Ioc_self).comp_neg
      have hpre : -(Ioo (0 : ℝ) ρ) = Ioo (-ρ) 0 := by
        ext y; simp only [Set.mem_neg, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre] at hcomp
    have hball_int : IntegrableOn (fun y : ℝ => N * φ |y|) (Ioo (-ρ) ρ) := by
      have hunion : IntegrableOn (fun y : ℝ => N * φ |y|) (Ioo (-ρ) 0 ∪ Ioo 0 ρ) := by
        refine IntegrableOn.union ?_ ?_
        · exact IntegrableOn.congr_fun hφ_neg_int (fun y hy => by rw [abs_of_neg hy.2]) measurableSet_Ioo
        · exact IntegrableOn.congr_fun (hφ_pos_int.mono_set Ioo_subset_Ioc_self)
            (fun y hy => by rw [abs_of_pos hy.1]) measurableSet_Ioo
      have hae_set : (Ioo (-ρ) ρ : Set ℝ) =ᵐ[volume] (Ioo (-ρ) 0 ∪ Ioo (0 : ℝ) ρ : Set ℝ) := by
        have hdiff1 : (Ioo (-ρ) ρ \ (Ioo (-ρ) 0 ∪ Ioo (0 : ℝ) ρ)) ⊆ ({0} : Set ℝ) := by
          intro y hy
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff, not_or] at hy ⊢
          rcases lt_trichotomy y 0 with hlt | rfl | hgt
          · exact absurd ⟨hy.1.1, hlt⟩ hy.2.1
          · rfl
          · exact absurd ⟨hgt, hy.1.2⟩ hy.2.2
        have hdiff2 : ((Ioo (-ρ) 0 ∪ Ioo (0 : ℝ) ρ) \ Ioo (-ρ) ρ) = ∅ := by
          ext y; simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
          · exact hnot ⟨h1, by linarith⟩
          · exact hnot ⟨by linarith, h2⟩
        exact MeasureTheory.ae_eq_set.mpr
          ⟨measure_mono_null hdiff1 (measure_singleton 0), by rw [hdiff2, measure_empty]⟩
      exact hunion.congr_set_ae hae_set
    have hD_eq : D = Set.indicator (Ioo (-ρ) ρ) (fun y => N * φ |y|) +
        Set.indicator (Ioo (-ρ) ρ)ᶜ (fun _ => C_out) := by
      ext y
      simp only [D, Pi.add_apply, Set.indicator, mem_Ioo, mem_compl_iff]
      by_cases h : |y| < ρ
      · have h1 : -ρ < y ∧ y < ρ := abs_lt.mp h
        simp [h, h1]
      · have h1 : ¬ (-ρ < y ∧ y < ρ) := fun hc => h (abs_lt.mpr hc)
        simp [h, h1]
    rw [hD_eq]
    refine Integrable.add ?_ ?_
    · have hsub : Ioo (-ρ) ρ ⊆ Ioc (-2 * lam) (2 * lam) := fun y hy =>
        ⟨by linarith [hy.1, hρ_le_lam, hlam], by linarith [hy.2, hρ_le_lam, hlam]⟩
      change Integrable (Set.indicator (Ioo (-ρ) ρ) (fun y => N * φ |y|))
        (volume.restrict (Ioc (-2 * lam) (2 * lam)))
      rw [integrable_indicator_iff measurableSet_Ioo]
      change Integrable (fun y => N * φ |y|)
        ((volume.restrict (Ioc (-2 * lam) (2 * lam))).restrict (Ioo (-ρ) ρ))
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      exact hball_int
    · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo.compl
  have hh_dom : ∀ ε ∈ Ioc (0 : ℝ) ρ, ∀ y ∈ Ioc (-2 * lam) (2 * lam), y ≠ 0 →
      ‖hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D y := by
    intro ε hε y hy hy0
    dsimp only [D]
    by_cases hlt : |y| < ρ
    · rw [if_pos hlt]
      let s : ℂ := (ε : ℂ) + (y : ℂ) * Complex.I
      have hs_re : 0 < s.re := by simp [s, hε.1]
      have hs_norm_le : ‖s‖ ≤ η := by
        calc ‖s‖ ≤ ‖(ε : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = ε + |y| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
          _ ≤ ρ + ρ := by linarith [hε.2, hlt]
          _ ≤ η := by linarith [hρ_le_η]
      have hy_le_s : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
      have hs_pos : 0 < ‖s‖ := (abs_pos.mpr hy0).trans_le hy_le_s
      have hφ_le : φ ‖s‖ ≤ φ |y| :=
        hφ_anti ⟨abs_pos.mpr hy0, hlt.le.trans (by linarith [hρ_le_η])⟩ ⟨hs_pos, hs_norm_le⟩ hy_le_s
      have hadd : (a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I = (a : ℂ) + s := by simp [s]; ring
      rw [hadd]
      exact (hh_near_zero s hs_re hs_norm_le).trans (mul_le_mul_of_nonneg_left hφ_le hN_pos.le)
    · rw [if_neg hlt]
      exact hCout ε hε y (Ioc_subset_Icc_self hy) (not_lt.mp hlt)
  have hh_meas : ∀ ε : ℝ, 0 < ε →
      AEStronglyMeasurable (fun y : ℝ => hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I))
        (volume.restrict (Ioc (-2 * lam) (2 * lam))) := by
    intro ε hε
    have hc : ContinuousOn (fun y : ℝ => hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I))
        (Icc (-2 * lam) (2 * lam)) := by
      have heq_on : EqOn (fun y : ℝ => hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I))
          (fun y : ℝ => (-1 : ℂ) ^ (p + 1) *
            (Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)) * (γ l : ℂ) -
              Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (γ 0 : ℂ) -
              ∫ v in Ioc (0 : ℝ) l, Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ))
          (Icc (-2 * lam) (2 * lam)) := fun y _ => by
        dsimp only [hFun]
        rw [Fp_stieltjes_ibp hl hl le_rfl p hα_int hβ_int hγ_cont hγ_mono
          (by simp [add_re, ofReal_re]; linarith)]
      refine ContinuousOn.congr ?_ heq_on
      have hc1 : ContinuousOn (fun y : ℝ => Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)))
          (Icc (-2 * lam) (2 * lam)) :=
        hFp_cont.comp (by fun_prop : Continuous fun y : ℝ =>
          (a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (l : ℂ)).continuousOn
          fun y _ => by show a < _; simp [add_re, ofReal_re]; linarith
      have hc2 : ContinuousOn (fun y : ℝ => Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I))
          (Icc (-2 * lam) (2 * lam)) :=
        hFp_cont.comp (by fun_prop : Continuous fun y : ℝ =>
          (a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I).continuousOn
          fun y _ => by show a < _; simp [add_re, ofReal_re]; linarith
      have hc3 : ContinuousOn
          (fun y : ℝ => ∫ v in Ioc (0 : ℝ) l, Fp ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) ∂μ)
          (Icc (-2 * lam) (2 * lam)) := by
        have hK : IsCompact (Icc (-2 * lam - 1) (2 * lam + 1) ×ˢ Icc (0 : ℝ) l) :=
          isCompact_Icc.prod isCompact_Icc
        have hKc : ContinuousOn
            (fun q : ℝ × ℝ => Fp ((a : ℂ) + (ε : ℂ) + (q.1 : ℂ) * Complex.I + (q.2 : ℂ)))
            (Icc (-2 * lam - 1) (2 * lam + 1) ×ˢ Icc (0 : ℝ) l) :=
          hFp_cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
            (a : ℂ) + (ε : ℂ) + (q.1 : ℂ) * Complex.I + (q.2 : ℂ)).continuousOn
            fun q hq => by show a < _; simp [add_re, ofReal_re]; linarith [hq.2.1]
        obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hKc
        intro y₀ hy₀
        refine (continuousAt_of_dominated (bound := fun _ => max B 0) ?_ ?_ (integrable_const _) ?_).continuousWithinAt
        · filter_upwards with y
          exact (hFp_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn)
            fun v hv => by show a < _; simp [add_re, ofReal_re]; linarith [hv.1]).aestronglyMeasurable
            measurableSet_Ioc
        · filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
          have hy_mem : y ∈ Icc (-2 * lam - 1) (2 * lam + 1) := by
            have h1 : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy
            exact ⟨by linarith [(abs_lt.mp h1).1, hy₀.1], by linarith [(abs_lt.mp h1).2, hy₀.2]⟩
          exact (hB (y, v) ⟨hy_mem, Ioc_subset_Icc_self hv⟩).trans (le_max_left _ _)
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
          have hre : a < ((a : ℂ) + (ε : ℂ) + (y₀ : ℂ) * Complex.I + (v : ℂ)).re := by
            simp [add_re, ofReal_re]; linarith [hv.1]
          have h1 := (hFp_cont _ hre).continuousAt (hopen.mem_nhds hre)
          have hcont_line : Continuous (fun y : ℝ =>
              (a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ)) := by fun_prop
          exact h1.comp (f := fun y : ℝ => (a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I + (v : ℂ))
            (hcont_line.continuousAt (x := y₀))
      exact (((hc1.mul continuousOn_const).sub (hc2.mul continuousOn_const)).sub hc3).const_mul _
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hae_ne0 : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioc (-2 * lam) (2 * lam))), y ≠ 0 := by
    have hnull : volume.restrict (Ioc (-2 * lam) (2 * lam)) ({0} : Set ℝ) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le
    exact ae_iff.mpr (by simp [Set.ofPred_eq_eq_singleton])
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc (-2 * lam) (2 * lam))) := by
    have hseq : ∀ n : ℕ, 0 < (1 / ((n : ℝ) + 1)) := fun n => by positivity
    have hlim_seq : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioc (-2 * lam) (2 * lam))),
        Tendsto (fun n : ℕ => hFun ((a : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          atTop (nhds (g y)) := by
      refine hae_ne0.mono fun y hy => ?_
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhdsWithin 0 (Ioi (0 : ℝ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hseq)
      exact (hpt_lim y hy).comp h2
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hh_meas _ (hseq n)) hlim_seq
  have hg_int : IntegrableOn g (Ioc (-2 * lam) (2 * lam)) := by
    refine hD_int.mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne0] with y hy hy0
    have : (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto (hpt_lim y hy0).norm
      (eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds hρ0) fun ε hε hε0 =>
        hh_dom ε ⟨hε0, hε.le⟩ y hy hy0))
  refine ⟨hg_int, fun k hk ξ => ?_⟩
  obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hk.continuousOn (s := Icc (-2 * lam) (2 * lam)))
  have hle_lam : -2 * lam ≤ 2 * lam := by linarith
  simp_rw [intervalIntegral.integral_of_le hle_lam]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => D y * max Mk 0) ?_ ?_
    (hD_int.mul_const (max Mk 0)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hc : Continuous (fun y : ℝ => (k y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) := by
      fun_prop
    exact ((hh_meas ε hε).mul hc.aestronglyMeasurable).congr
      (Eventually.of_forall fun y => by
        change hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) *
          ((k y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) = _
        dsimp only [hFun]; ring)
  · filter_upwards [Ioc_mem_nhdsGT hρ0] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne0] with y hy hy0
    have hnorm_exp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * (ξ : ℂ) * (y : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    have hnorm_k : ‖(k y : ℂ)‖ ≤ max Mk 0 := by
      rw [Complex.norm_real]
      exact (hMk y (Ioc_subset_Icc_self hy)).trans (le_max_left _ _)
    rw [norm_mul, norm_mul, hnorm_exp, mul_one]
    exact mul_le_mul (hh_dom ε hε y hy hy0) hnorm_k (norm_nonneg _)
      ((norm_nonneg _).trans (hh_dom ε hε y hy hy0))
  · filter_upwards [hae_ne0] with y hy0
    exact ((hpt_lim y hy0).mul_const _).mul_const _

/-! ## Section 5: Fejér kernel, Fubini, MCT (`ε → 0⁺`), and Riemann–Lebesgue (`ξ → +∞`) -/

noncomputable def kFejer (lam y : ℝ) : ℝ :=
  (1 / 2) * (1 - |y| / (2 * lam))

noncomputable def K1 (u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.sin u / u) ^ 2

noncomputable def KFejer (lam u : ℝ) : ℝ :=
  lam * K1 (lam * u)

lemma kFejer_continuous (lam : ℝ) : Continuous (kFejer lam) := by
  unfold kFejer; fun_prop

lemma K1_nonneg (u : ℝ) : 0 ≤ K1 u := by
  unfold K1; split_ifs
  · exact zero_le_one
  · positivity

lemma K1_even (u : ℝ) : K1 (-u) = K1 u := by
  unfold K1
  by_cases h : u = 0
  · simp [h]
  · simp [h, Real.sin_neg]

lemma KFejer_nonneg {lam : ℝ} (hlam : 0 < lam) (u : ℝ) : 0 ≤ KFejer lam u :=
  mul_nonneg hlam.le (K1_nonneg _)

lemma KFejer_even (lam u : ℝ) : KFejer lam (-u) = KFejer lam u := by
  unfold KFejer; rw [mul_neg, K1_even]

lemma K1_le_one (u : ℝ) : K1 u ≤ 1 := by
  unfold K1
  split_ifs with h
  · exact le_rfl
  · have h1 : |Real.sin u / u| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr h)]
      exact Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin u / u), abs_nonneg (Real.sin u / u)]

lemma K1_le_inv_sq {u : ℝ} (hu : u ≠ 0) : K1 u ≤ 1 / u ^ 2 := by
  unfold K1
  rw [if_neg hu, div_pow]
  have h1 : Real.sin u ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_le_one u]
  exact div_le_div_of_nonneg_right h1 (sq_nonneg u)

lemma K1_continuous : Continuous K1 := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [ContinuousAt]
    have hsin : Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
      have h1 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [div_eq_inv_mul, Real.sin_zero, Real.cos_zero] using h1
    have hsq : Tendsto (fun x : ℝ => (Real.sin x / x) ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
      simpa using hsin.pow 2
    have hK0 : K1 0 = 1 := by simp [K1]
    rw [hK0]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hsq
    obtain ⟨δ, hδ, hδs⟩ := hsq ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0, K1, hε]
    · have h1 := hδs (show x ∈ ({0}ᶜ : Set ℝ) from hx0) hx
      simpa [K1, hx0] using h1
  · have hev : K1 =ᶠ[nhds u] fun x => (Real.sin x / x) ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hu] with x hx
      simp [K1, hx]
    have hc : ContinuousAt (fun x : ℝ => (Real.sin x / x) ^ 2) u :=
      ((Real.continuous_sin.continuousAt.div continuousAt_id hu).pow 2)
    exact hc.congr hev.symm

lemma K1_integrable : Integrable K1 := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' K1_continuous.aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (K1_nonneg u)]
  by_cases h : |u| ≤ 1
  · have hsq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
    calc K1 u ≤ 1 := K1_le_one u
      _ = 2 * (1 + 1 : ℝ)⁻¹ := by norm_num
      _ ≤ 2 * (1 + u ^ 2)⁻¹ := by
          gcongr
  · push Not at h
    have hu0 : u ≠ 0 := by intro h0; subst h0; norm_num at h
    have hsq : 1 < u ^ 2 := by nlinarith [sq_abs u]
    calc K1 u ≤ 1 / u ^ 2 := K1_le_inv_sq hu0
      _ ≤ 2 * (1 + u ^ 2)⁻¹ := by
          rw [one_div, ← div_eq_mul_inv, ← one_div,
            div_le_div_iff₀ (sq_pos_of_ne_zero hu0) (by positivity)]
          nlinarith

lemma K1_integral_pos : 0 < ∫ u : ℝ, K1 u := by
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
    K1_continuous K1_integrable K1_nonneg ?_
  simp [K1]

lemma KFejer_integrable {lam : ℝ} (hlam : 0 < lam) : Integrable (KFejer lam) := by
  unfold KFejer
  exact (K1_integrable.comp_mul_left' hlam.ne').const_mul lam

lemma KFejer_integral_eq {lam : ℝ} (hlam : 0 < lam) :
    ∫ u : ℝ, KFejer lam u = ∫ u : ℝ, K1 u := by
  unfold KFejer
  rw [integral_const_mul, Measure.integral_comp_mul_left K1 lam, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hlam)]
  field_simp [hlam.ne']

lemma KFejer_eq_integral {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    ((KFejer lam u : ℝ) : ℂ) =
      ∫ y in (-2 * lam)..(2 * lam),
        (kFejer lam y : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) := by
  have hcont_re : Continuous (fun y : ℝ => kFejer lam y * Real.cos (u * y)) := by
    unfold kFejer; fun_prop
  have hcont_im : Continuous (fun y : ℝ => kFejer lam y * Real.sin (u * y)) := by
    unfold kFejer; fun_prop
  have hsplit_c : ∫ y in (-2 * lam)..(2 * lam),
        (kFejer lam y : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
      ((∫ y in (-2 * lam)..(2 * lam), kFejer lam y * Real.cos (u * y) : ℝ) : ℂ) +
      Complex.I * ((∫ y in (-2 * lam)..(2 * lam), kFejer lam y * Real.sin (u * y) : ℝ) : ℂ) := by
    have hfun : ∀ y : ℝ,
        (kFejer lam y : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
          ((kFejer lam y * Real.cos (u * y) : ℝ) : ℂ) +
          Complex.I * ((kFejer lam y * Real.sin (u * y) : ℝ) : ℂ) := by
      intro y
      have hexp : Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
          Complex.cos ((u * y : ℝ) : ℂ) + Complex.sin ((u * y : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.exp_mul_I]; congr 1; push_cast; ring
      rw [hexp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    simp_rw [hfun]
    have hi1 : IntervalIntegrable (fun y : ℝ => ((kFejer lam y * Real.cos (u * y) : ℝ) : ℂ))
        volume (-2 * lam) (2 * lam) :=
      (Complex.continuous_ofReal.comp hcont_re).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ => Complex.I * ((kFejer lam y * Real.sin (u * y) : ℝ) : ℂ))
        volume (-2 * lam) (2 * lam) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hcont_im)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have him_zero : ∫ y in (-2 * lam)..(2 * lam), kFejer lam y * Real.sin (u * y) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -2 * lam) (b := 2 * lam)
      (fun y : ℝ => kFejer lam y * Real.sin (u * y))
    have h1 : ∀ y : ℝ, kFejer lam (-y) * Real.sin (u * -y) = -(kFejer lam y * Real.sin (u * y)) := by
      intro y; simp [kFejer, abs_neg, mul_neg, Real.sin_neg]
    simp_rw [h1, intervalIntegral.integral_neg] at hneg
    have h2 : -(-2 * lam) = 2 * lam := by ring
    have h3 : -(2 * lam) = -2 * lam := by ring
    rw [h2, h3] at hneg
    linarith
  have hre_even : ∫ y in (-2 * lam)..(2 * lam), kFejer lam y * Real.cos (u * y) =
      ∫ y in (0 : ℝ)..(2 * lam), (1 - y / (2 * lam)) * Real.cos (u * y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_re.intervalIntegrable (-2 * lam) 0) (hcont_re.intervalIntegrable 0 (2 * lam))]
    have hneg_part : ∫ y in (-2 * lam)..(0 : ℝ), kFejer lam y * Real.cos (u * y) =
        ∫ y in (0 : ℝ)..(2 * lam), kFejer lam y * Real.cos (u * y) := by
      have h1 := intervalIntegral.integral_comp_neg (a := -2 * lam) (b := (0 : ℝ))
        (fun y : ℝ => kFejer lam y * Real.cos (u * y))
      have hev : ∀ y : ℝ, kFejer lam (-y) * Real.cos (u * -y) = kFejer lam y * Real.cos (u * y) := by
        intro y; simp [kFejer, abs_neg, mul_neg, Real.cos_neg]
      simp_rw [hev, neg_zero] at h1
      have h2 : -(-2 * lam) = 2 * lam := by ring
      rw [h2] at h1
      exact h1
    rw [hneg_part, ← two_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only [kFejer, abs_of_nonneg hy.1]; ring
  rw [hsplit_c, him_zero, ofReal_zero, mul_zero, add_zero, hre_even]
  congr 1
  by_cases hu : u = 0
  · subst hu
    have hftc : ∫ y in (0 : ℝ)..(2 * lam), (1 - y / (2 * lam)) * Real.cos (0 * y) =
        (2 * lam - (2 * lam) ^ 2 / (4 * lam)) - (0 - 0 ^ 2 / (4 * lam)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => y - y ^ 2 / (4 * lam)) (fun y _ => ?_) ?_
      · have h1 := (hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const (4 * lam))
        have hval : 1 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / (4 * lam) =
            (1 - y / (2 * lam)) * Real.cos (0 * y) := by
          simp only [zero_mul, Real.cos_zero, mul_one, Nat.cast_ofNat]
          field_simp [hlam.ne']; ring
        rw [hval] at h1
        exact h1
      · exact ((continuous_const.sub (continuous_id.div_const _)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [hftc]
    simp only [KFejer, mul_zero, K1, ↓reduceIte, mul_one]
    field_simp [hlam.ne']; ring
  · have hftc : ∫ y in (0 : ℝ)..(2 * lam), (1 - y / (2 * lam)) * Real.cos (u * y) =
        ((1 - (2 * lam) / (2 * lam)) * (Real.sin (u * (2 * lam)) / u) -
          Real.cos (u * (2 * lam)) / (2 * lam * u ^ 2)) -
        ((1 - 0 / (2 * lam)) * (Real.sin (u * 0) / u) -
          Real.cos (u * 0) / (2 * lam * u ^ 2)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (1 - y / (2 * lam)) * (Real.sin (u * y) / u) -
          Real.cos (u * y) / (2 * lam * u ^ 2)) (fun y _ => ?_) ?_
      · have hd1 := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const (2 * lam))
        have hd2 := (((hasDerivAt_id y).const_mul u).sin).div_const u
        have hd3 := (((hasDerivAt_id y).const_mul u).cos).div_const (2 * lam * u ^ 2)
        have hd := (hd1.mul hd2).sub hd3
        have hval : (0 - 1 / (2 * lam)) * (Real.sin (u * id y) / u) +
            ((fun _ : ℝ => (1 : ℝ)) - fun x : ℝ => id x / (2 * lam)) y *
              (Real.cos (u * id y) * (u * 1) / u) -
            -Real.sin (u * id y) * (u * 1) / (2 * lam * u ^ 2) =
            (1 - y / (2 * lam)) * Real.cos (u * y) := by
          dsimp only [Pi.sub_apply, id_eq]
          field_simp [hlam.ne', hu]; ring
        rw [hval] at hd
        exact hd
      · exact ((continuous_const.sub (continuous_id.div_const _)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [hftc]
    have hlu : lam * u ≠ 0 := mul_ne_zero hlam.ne' hu
    simp only [KFejer, K1, if_neg hlu, zero_div, sub_zero, mul_zero, Real.sin_zero, Real.cos_zero]
    have hcos : Real.cos (u * (2 * lam)) = 1 - 2 * Real.sin (lam * u) ^ 2 := by
      have h1 : u * (2 * lam) = 2 * (lam * u) := by ring
      rw [h1, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (lam * u)]
    rw [hcos]
    field_simp [hlam.ne', hu]; ring

/-- Riemann–Lebesgue lemma for an `L¹` function on `[-2λ, 2λ]`. -/
lemma riemann_lebesgue_Ioc {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℂ} :
    Tendsto (fun ξ : ℝ => ∫ y in (-2 * lam)..(2 * lam), f y * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)))
      atTop (nhds 0) := by
  let g : ℝ → ℂ := Set.indicator (Ioc (-2 * lam) (2 * lam)) f
  have hRL := Real.tendsto_integral_exp_smul_cocompact g
  have hmap : Tendsto (fun ξ : ℝ => -ξ / (2 * Real.pi)) atTop (cocompact ℝ) := by
    have hbot : Tendsto (fun ξ : ℝ => -ξ / (2 * Real.pi)) atTop atBot := by
      have h1 : (fun ξ : ℝ => -ξ / (2 * Real.pi)) = fun ξ => (-(1 / (2 * Real.pi))) * ξ := by
        ext ξ; ring
      rw [h1]
      have hneg : -(1 / (2 * Real.pi)) < 0 := by
        have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
        linarith
      exact Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    exact hbot.mono_right atBot_le_cocompact
  have hcomp := hRL.comp hmap
  refine hcomp.congr fun ξ => ?_
  dsimp only [Function.comp_def]
  rw [intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
  have hrew : (fun y : ℝ => Real.fourierChar (-(y * (-ξ / (2 * Real.pi)))) • g y) =
      Set.indicator (Ioc (-2 * lam) (2 * lam))
        (fun y : ℝ => f y * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) := by
    ext y
    simp only [g, Set.indicator]
    split_ifs with hy
    · rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
      congr 1; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    · simp
  rw [hrew, integral_indicator measurableSet_Ioc]

/-- Main Fejér convolution limit (Delange §§3.3.4–3.3.5):
for every `lam > 0`, `∫ t in Ici 0, KFejer lam (ξ - t) * J t → A * ∫ u, K1 u` as `ξ → +∞`. -/
lemma fejer_conv_tendsto {a A l T : ℝ} (_ha : 0 < a) (hA : 0 < A) (hl : 0 < l)
    (hT0 : 0 < T) (hTl : T ≤ l) (p : ℕ) {α β γ ψ : ℝ → ℝ}
    (_hα_mono : MonotoneOn α (Ici 0))
    (hα_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Ici 0)))
    (hβ_bdd : ∀ T₀ : ℝ, 0 ≤ T₀ → ∃ C : ℝ, ∀ t ∈ Icc 0 T₀, |β t| ≤ C)
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (hγ_cont : ContinuousOn γ (Icc 0 l))
    (hγ_mono : MonotoneOn γ (Icc 0 l))
    (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u)
    (hβγ_lim : Tendsto (fun t : ℝ => t ^ (p + 1) * β t * vFun l γ t) atTop (nhds 1))
    (hF_lim : ∀ y : ℝ, y ≠ 0 →
      ∃ L : ℂ,
        Tendsto
          (iteratedDeriv p (fun s : ℂ => laplace α s - (A : ℂ) * laplace β (s - (a : ℂ))))
          (nhdsWithin ((a : ℂ) + (y : ℂ) * Complex.I) {s : ℂ | a < s.re})
          (nhds L))
    (hψ_pos : ∀ t ∈ Ioc 0 T, 0 < ψ t)
    (hψ_anti : AntitoneOn ψ (Ioc 0 T))
    (hψ_int : IntegrableOn ψ (Ioc 0 T))
    (hψ_log_int : IntegrableOn (fun t : ℝ => ψ t * Real.log (1 / γ t)) (Ioc 0 T))
    (hF_bigO :
      (fun s : ℂ =>
        iteratedDeriv p (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
          ((a : ℂ) + s))
        =O[nhdsWithin 0 {s : ℂ | 0 < s.re}]
        (fun s : ℂ => ψ ‖s‖ / γ ‖s‖)) :
    ∀ lam : ℝ, 0 < lam →
      (∀ ξ : ℝ, IntegrableOn
        (fun t : ℝ => KFejer lam (ξ - t) * (t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t))
        (Ici 0)) ∧
      Tendsto
        (fun ξ : ℝ => ∫ t in Ici (0 : ℝ),
          KFejer lam (ξ - t) * (t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t))
        atTop (nhds (A * ∫ u : ℝ, K1 u)) := by
  set F : ℂ → ℂ := fun z => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ))
  set Fp1 : ℂ → ℂ := iteratedDeriv (p + 1) F
  set hFun : ℂ → ℂ := fun s => (-1 : ℂ) ^ (p + 1) * ∫ u in (0 : ℝ)..l, Fp1 (s + (u : ℂ)) * (γ u : ℂ)
  set J : ℝ → ℝ := fun t => t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t
  set Q : ℝ → ℝ := fun t => t ^ (p + 1) * vFun l γ t * β t
  have hv_pos : ∀ t, 0 < vFun l γ t := vFun_pos hl hγ_cont hγ_pos
  have hv_anti : Antitone (vFun l γ) := vFun_antitone hl hγ_cont hγ_pos
  have hv_cont : Continuous (vFun l γ) := vFun_continuous hl hγ_cont
  -- Q is bounded on [0, ∞) and tends to 1 at +∞
  have hQ_lim : Tendsto Q atTop (nhds 1) := by
    refine hβγ_lim.congr fun t => ?_; dsimp only [Q]; ring
  have hQ_bdd : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → |Q t| ≤ B := by
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hQ_lim) 1 zero_lt_one
    set T₂ := max T₁ 0
    obtain ⟨Cβ, hCβ⟩ := hβ_bdd T₂ (le_max_right _ _)
    refine ⟨max (T₂ ^ (p + 1) * vFun l γ 0 * max Cβ 0) 2, by positivity, fun t ht => ?_⟩
    by_cases hle : t ≤ T₂
    · dsimp only [Q]
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht _), abs_of_pos (hv_pos t)]
      have h1 : t ^ (p + 1) ≤ T₂ ^ (p + 1) := pow_le_pow_left₀ ht hle _
      have h2 : vFun l γ t ≤ vFun l γ 0 := hv_anti ht
      have h3 : |β t| ≤ max Cβ 0 := (hCβ t ⟨ht, hle⟩).trans (le_max_left _ _)
      have hprod : t ^ (p + 1) * vFun l γ t * |β t| ≤ T₂ ^ (p + 1) * vFun l γ 0 * max Cβ 0 := by
        calc t ^ (p + 1) * vFun l γ t * |β t|
            ≤ T₂ ^ (p + 1) * vFun l γ 0 * |β t| :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (hv_pos t).le (pow_nonneg (le_max_right _ _) _))
                (abs_nonneg _)
          _ ≤ T₂ ^ (p + 1) * vFun l γ 0 * max Cβ 0 :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg (le_max_right _ _) _) (hv_pos 0).le)
      exact hprod.trans (le_max_left _ _)
    · push Not at hle
      have h1 := hT₁ t ((le_max_left T₁ 0).trans hle.le)
      rw [Real.dist_eq] at h1
      have h2 : |Q t| ≤ 2 := by
        have hlt := abs_lt.mp h1
        rw [abs_le]; constructor <;> linarith
      exact h2.trans (le_max_right _ _)
  obtain ⟨B, hB_pos, hB⟩ := hQ_bdd
  have hQ_meas : AEStronglyMeasurable Q (volume.restrict (Ici 0)) :=
    ((continuous_pow (p + 1)).mul hv_cont).aestronglyMeasurable.mul hβ_meas
  have hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)) := by
    have h1 := (hα_int ((a + 1 : ℝ) : ℂ) (by simp)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun t : ℝ => Complex.exp (((a + 1 : ℝ) : ℂ) * (t : ℂ)) *
          (Complex.exp (-((a + 1 : ℝ) : ℂ) * (t : ℂ)) * (α t : ℂ)))
        (volume.restrict (Ici 0)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul h1
    have h3 : AEStronglyMeasurable (fun t : ℝ => (α t : ℂ)) (volume.restrict (Ici 0)) := by
      refine h2.congr (Eventually.of_forall fun t => ?_)
      change Complex.exp (((a + 1 : ℝ) : ℂ) * (t : ℂ)) *
          (Complex.exp (-((a + 1 : ℝ) : ℂ) * (t : ℂ)) * (α t : ℂ)) = (α t : ℂ)
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : ((a + 1 : ℝ) : ℂ) * (t : ℂ) + -((a + 1 : ℝ) : ℂ) * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    exact Complex.continuous_re.comp_aestronglyMeasurable h3 |>.congr
      (Eventually.of_forall fun t => by simp)
  have hJ_meas : AEStronglyMeasurable J (volume.restrict (Ici 0)) :=
    (((continuous_pow (p + 1)).mul hv_cont).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hα_meas
  have hJ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ J t := fun t ht =>
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) (hv_pos t).le) (Real.exp_pos _).le)
      (hα_nonneg t ht)
  obtain ⟨g, hg⟩ := boundary_dct hl hT0 hTl p hα_int hβ_int hγ_cont hγ_mono hγ_pos
    hF_lim hψ_pos hψ_anti hψ_int hψ_log_int hF_bigO
  intro lam hlam
  obtain ⟨hg_int, hg_dct⟩ := hg lam hlam
  -- Step 1: Fubini for ε > 0 and ξ : ℝ
  have hFub_eps : ∀ (ξ ε : ℝ), 0 < ε →
      ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * J t =
        (∫ y in (-2 * lam)..(2 * lam),
          hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) *
            (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))).re +
        A * ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * Q t := by
    intro ξ ε hε
    have hφ_int_eps : IntegrableOn
        (fun t : ℝ => Real.exp (-ε * t) * (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|))
        (Ici 0) := by
      have hα_p := integrable_exp_pow_real (σ₀ := a + ε / 2) (σ := a + ε) (by linarith)
        (hα_int (((a + ε / 2 : ℝ) : ℂ)) (by simp; linarith)) (p + 1)
      have hβ_p := integrable_exp_pow_real (σ₀ := ε / 2) (σ := ε) (by linarith)
        (hβ_int (((ε / 2 : ℝ) : ℂ)) (by simp; linarith)) (p + 1)
      have hdom : IntegrableOn
          (fun t : ℝ => vFun l γ 0 * (Real.exp (-(a + ε) * t) * t ^ (p + 1) * |α t| +
            A * (Real.exp (-ε * t) * t ^ (p + 1) * |β t|))) (Ici 0) :=
        (hα_p.add (hβ_p.const_mul A)).const_mul (vFun l γ 0)
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => Real.exp (-ε * t) * (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|))
          (volume.restrict (Ici 0)) := by
        have hsub : AEStronglyMeasurable (fun t : ℝ => Real.exp (-a * t) * α t - A * β t)
            (volume.restrict (Ici 0)) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hα_meas).sub
            (hβ_meas.const_mul A)
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
          ((((continuous_pow (p + 1)).mul hv_cont).aestronglyMeasurable).mul hsub.norm)
      refine hdom.mono' hmeas ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 ≤ t := ht
      have hnn : 0 ≤ Real.exp (-ε * t) * (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (pow_nonneg ht0 _) (hv_pos t).le) (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have habs : |Real.exp (-a * t) * α t - A * β t| ≤ Real.exp (-a * t) * |α t| + A * |β t| := by
        calc |Real.exp (-a * t) * α t - A * β t|
            ≤ |Real.exp (-a * t) * α t| + |A * β t| := abs_sub _ _
          _ = Real.exp (-a * t) * |α t| + A * |β t| := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hA]
      have hexp : Real.exp (-ε * t) * Real.exp (-a * t) = Real.exp (-(a + ε) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hv_le : vFun l γ t ≤ vFun l γ 0 := hv_anti ht0
      have h1 : t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t| ≤
          t ^ (p + 1) * vFun l γ 0 * (Real.exp (-a * t) * |α t| + A * |β t|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv_le (pow_nonneg ht0 _)) habs (abs_nonneg _)
          (mul_nonneg (pow_nonneg ht0 _) (hv_pos 0).le)
      calc Real.exp (-ε * t) * (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|)
          ≤ Real.exp (-ε * t) * (t ^ (p + 1) * vFun l γ 0 * (Real.exp (-a * t) * |α t| + A * |β t|)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = vFun l γ 0 * (Real.exp (-(a + ε) * t) * t ^ (p + 1) * |α t| +
              A * (Real.exp (-ε * t) * t ^ (p + 1) * |β t|)) := by
            rw [← hexp]; ring
    -- Apply hFun_eq_integral and Fubini on Ioc (-2*lam) (2*lam) × Ici 0
    have hprod_int : Integrable
        (Function.uncurry fun y t : ℝ =>
          (kFejer lam y : ℂ) * Complex.exp (Complex.I * ((ξ - t : ℝ) : ℂ) * (y : ℂ)) *
            (((Real.exp (-ε * t) * t ^ (p + 1) * vFun l γ t * (Real.exp (-a * t) * α t - A * β t) : ℝ) : ℂ)))
        ((volume.restrict (Ioc (-2 * lam) (2 * lam))).prod (volume.restrict (Ici (0 : ℝ)))) := by
      have hk_int : IntegrableOn (fun y : ℝ => |kFejer lam y|) (Ioc (-2 * lam) (2 * lam)) :=
        (kFejer_continuous lam).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hdom := hk_int.mul_prod hφ_int_eps
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun y t : ℝ =>
            (kFejer lam y : ℂ) * Complex.exp (Complex.I * ((ξ - t : ℝ) : ℂ) * (y : ℂ)) *
              (((Real.exp (-ε * t) * t ^ (p + 1) * vFun l γ t * (Real.exp (-a * t) * α t - A * β t) : ℝ) : ℂ)))
          ((volume.restrict (Ioc (-2 * lam) (2 * lam))).prod (volume.restrict (Ici (0 : ℝ)))) := by
        have hc1 : Continuous (fun x : ℝ × ℝ =>
            (kFejer lam x.1 : ℂ) * Complex.exp (Complex.I * ((ξ - x.2 : ℝ) : ℂ) * (x.1 : ℂ))) := by
          unfold kFejer; fun_prop
        have hm2 : AEStronglyMeasurable
            (fun t : ℝ => (((Real.exp (-ε * t) * t ^ (p + 1) * vFun l γ t *
              (Real.exp (-a * t) * α t - A * β t) : ℝ) : ℂ))) (volume.restrict (Ici 0)) := by
          have hsub : AEStronglyMeasurable (fun t : ℝ => Real.exp (-a * t) * α t - A * β t)
              (volume.restrict (Ici 0)) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hα_meas).sub
              (hβ_meas.const_mul A)
          have hpre : Continuous (fun t : ℝ => Real.exp (-ε * t) * t ^ (p + 1) * vFun l γ t) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_pow (p + 1))).mul hv_cont
          exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hpre.aestronglyMeasurable.mul hsub)
        exact hc1.aestronglyMeasurable.mul hm2.comp_snd
      refine hdom.mono' hmeas ?_
      have hae : ∀ᵐ x : ℝ × ℝ
          ∂((volume.restrict (Ioc (-2 * lam) (2 * lam))).prod (volume.restrict (Ici (0 : ℝ)))),
          0 ≤ x.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)
      refine hae.mono fun x hx => ?_
      dsimp only [Function.uncurry]
      have hnorm_exp : ‖Complex.exp (Complex.I * ((ξ - x.2 : ℝ) : ℂ) * (x.1 : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, hnorm_exp, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg hx _), abs_of_pos (hv_pos x.2)]
      ring_nf; exact le_rfl
    have hLHS_eq : ∫ y in (-2 * lam)..(2 * lam),
          hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) *
            (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) =
        ∫ t in Ici (0 : ℝ),
          ((Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
      have hinner : ∫ y in Ioc (-2 * lam) (2 * lam),
            hFun ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) *
              (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) =
          ∫ y in Ioc (-2 * lam) (2 * lam), ∫ t in Ici (0 : ℝ),
            (kFejer lam y : ℂ) * Complex.exp (Complex.I * ((ξ - t : ℝ) : ℂ) * (y : ℂ)) *
              (((Real.exp (-ε * t) * t ^ (p + 1) * vFun l γ t *
                (Real.exp (-a * t) * α t - A * β t) : ℝ) : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
        have hs : a < ((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I).re := by
          simp [add_re, ofReal_re]; linarith
        dsimp only [hFun]
        rw [hFun_eq_integral hl p hα_int hβ_int hγ_cont hs,
          ← integral_mul_const, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        have hexp : Complex.exp (-((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
              Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) =
            Complex.exp (Complex.I * ((ξ - t : ℝ) : ℂ) * (y : ℂ)) *
              ((Real.exp (-ε * t) * Real.exp (-a * t) : ℝ) : ℂ) := by
          push_cast; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; ring
        have hmul : Complex.exp (-((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
              (((t ^ (p + 1) * vFun l γ t * (α t - A * Real.exp (a * t) * β t) : ℝ) : ℂ)) *
              (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) =
            (kFejer lam y : ℂ) *
              (Complex.exp (-((a : ℂ) + (ε : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
                Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) *
              (((t ^ (p + 1) * vFun l γ t * (α t - A * Real.exp (a * t) * β t) : ℝ) : ℂ)) := by ring
        rw [hmul, hexp]
        have hreal : Real.exp (-a * t) * (α t - A * Real.exp (a * t) * β t) =
            Real.exp (-a * t) * α t - A * β t := by
          rw [mul_sub]
          congr 1
          have h1 : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (-a * t) * (A * Real.exp (a * t) * β t)
              = A * (Real.exp (-a * t) * Real.exp (a * t)) * β t := by ring
            _ = A * β t := by rw [h1]; ring
        rw [← hreal]; push_cast; ring
      rw [hinner, integral_integral_swap hprod_int]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [integral_mul_const, ← intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam),
        ← KFejer_eq_integral hlam (ξ - t)]
      dsimp only [J, Q]; push_cast; ring
    have hre_eq := congrArg Complex.re hLHS_eq
    have hre_rhs : (∫ t in Ici (0 : ℝ),
          ((Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t) : ℝ) : ℂ)).re =
        ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t) := by
      have h1 : (∫ t in Ici (0 : ℝ),
            ((Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t) : ℝ) : ℂ)) =
          ((∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t) : ℝ) : ℂ) :=
        integral_ofReal
      rw [h1, Complex.ofReal_re]
    rw [hre_rhs] at hre_eq
    have hQ_int_eps : IntegrableOn (fun t : ℝ => Real.exp (-ε * t) * KFejer lam (ξ - t) * Q t) (Ici 0) := by
      have hK_shift : Integrable (fun t : ℝ => KFejer lam (ξ - t)) := by
        have h1 := (KFejer_integrable hlam).comp_sub_left ξ
        exact h1
      refine (hK_shift.integrableOn.const_mul B).mono' ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((K1_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul lam)).aestronglyMeasurable.mul
          hQ_meas
      · refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 ≤ t := ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (KFejer_nonneg hlam _)]
        have hexp_le : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-ε * t) * KFejer lam (ξ - t) * |Q t|
            ≤ 1 * KFejer lam (ξ - t) * B :=
              mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (KFejer_nonneg hlam _))
                (hB t ht0) (abs_nonneg _) (mul_nonneg zero_le_one (KFejer_nonneg hlam _))
          _ = B * KFejer lam (ξ - t) := by ring
    have hdiff_int_eps : IntegrableOn
        (fun t : ℝ => Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t)) (Ici 0) := by
      refine (hφ_int_eps.const_mul lam).mono' ?_ ?_
      · have hpre : Continuous (fun t : ℝ => Real.exp (-ε * t) * KFejer lam (ξ - t)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            ((K1_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul lam)
        exact hpre.aestronglyMeasurable.mul (hJ_meas.sub (hQ_meas.const_mul A))
      · refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 ≤ t := ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (KFejer_nonneg hlam _)]
        have hK_le : KFejer lam (ξ - t) ≤ lam := by
          unfold KFejer; nlinarith [K1_le_one (lam * (ξ - t))]
        have hJQ : J t - A * Q t = t ^ (p + 1) * vFun l γ t * (Real.exp (-a * t) * α t - A * β t) := by
          dsimp only [J, Q]; ring
        rw [hJQ, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (hv_pos t).le)]
        have hnn_tail : 0 ≤ t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t| :=
          mul_nonneg (mul_nonneg (pow_nonneg ht0 _) (hv_pos t).le) (abs_nonneg _)
        calc Real.exp (-ε * t) * KFejer lam (ξ - t) *
              (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|)
            ≤ Real.exp (-ε * t) * lam *
              (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (Real.exp_pos _).le) hnn_tail
          _ = lam * (Real.exp (-ε * t) *
              (t ^ (p + 1) * vFun l γ t * |Real.exp (-a * t) * α t - A * β t|)) := by ring
    have hJ_int_eps : IntegrableOn (fun t : ℝ => Real.exp (-ε * t) * KFejer lam (ξ - t) * J t) (Ici 0) := by
      refine IntegrableOn.congr_fun (hdiff_int_eps.add (hQ_int_eps.const_mul A)) (fun t _ => ?_)
        measurableSet_Ici
      change Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t) +
        A * (Real.exp (-ε * t) * KFejer lam (ξ - t) * Q t) = _
      ring
    have hadd_int : ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * J t =
        (∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * (J t - A * Q t)) +
        A * ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * Q t := by
      rw [← integral_const_mul, ← integral_add hdiff_int_eps (hQ_int_eps.const_mul A)]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_; ring
    linarith
  -- Step 2: Let ε → 0⁺ via MCT on LHS and DCT on RHS
  have hMCT : ∀ ξ : ℝ,
      IntegrableOn (fun t : ℝ => KFejer lam (ξ - t) * J t) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * J t =
        (∫ y in (-2 * lam)..(2 * lam),
          g y * (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))).re +
        A * ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * Q t := by
    intro ξ
    have hK_shift : Integrable (fun t : ℝ => KFejer lam (ξ - t)) :=
      (KFejer_integrable hlam).comp_sub_left ξ
    have hQ_lim_eps : Tendsto
        (fun ε : ℝ => ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * Q t)
        (nhdsWithin 0 (Ioi (0 : ℝ)))
        (nhds (∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * Q t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => B * KFejer lam (ξ - t)) ?_ ?_
        (hK_shift.integrableOn.const_mul B) ?_
      · filter_upwards with ε
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((K1_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul lam)).aestronglyMeasurable.mul
          hQ_meas
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 ≤ t := ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (KFejer_nonneg hlam _)]
        have hexp_le : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-ε * t) * KFejer lam (ξ - t) * |Q t|
            ≤ 1 * KFejer lam (ξ - t) * B :=
              mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (KFejer_nonneg hlam _))
                (hB t ht0) (abs_nonneg _) (mul_nonneg zero_le_one (KFejer_nonneg hlam _))
          _ = B * KFejer lam (ξ - t) := by ring
      · refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t _ => ?_)
        have hc : Continuous (fun ε : ℝ => Real.exp (-ε * t) * KFejer lam (ξ - t) * Q t) := by fun_prop
        have h0 : Real.exp (-(0 : ℝ) * t) * KFejer lam (ξ - t) * Q t = KFejer lam (ξ - t) * Q t := by simp
        rw [← h0]
        exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hRHS_lim : Tendsto
        (fun ε : ℝ => ∫ t in Ici (0 : ℝ), Real.exp (-ε * t) * KFejer lam (ξ - t) * J t)
        (nhdsWithin 0 (Ioi (0 : ℝ)))
        (nhds ((∫ y in (-2 * lam)..(2 * lam),
            g y * (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))).re +
          A * ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * Q t)) := by
      have h1 := ((Complex.continuous_re.continuousAt.tendsto.comp
        (hg_dct (kFejer lam) (kFejer_continuous lam) ξ)).add (hQ_lim_eps.const_mul A))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hFub_eps ξ ε hε).symm
    set L := (∫ y in (-2 * lam)..(2 * lam),
        g y * (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))).re +
      A * ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * Q t
    -- Apply MCT along ε_n = 1 / (n + 1)
    let εseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < εseq n := fun n => by dsimp only [εseq]; positivity
    have hε_lim : Tendsto εseq atTop (nhdsWithin 0 (Ioi (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos)
    have hseq_lim : Tendsto
        (fun n : ℕ => ∫ t in Ici (0 : ℝ), Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t)
        atTop (nhds L) := hRHS_lim.comp hε_lim
    have hL_nn : 0 ≤ L := by
      refine ge_of_tendsto hseq_lim (Eventually.of_forall fun n => ?_)
      exact setIntegral_nonneg measurableSet_Ici fun t ht =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (KFejer_nonneg hlam _)) (hJ_nonneg t ht)
    have hKJ_meas : AEStronglyMeasurable (fun t : ℝ => KFejer lam (ξ - t) * J t)
        (volume.restrict (Ici 0)) :=
      ((K1_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul lam).aestronglyMeasurable.mul
        hJ_meas
    have hfn_int : ∀ n : ℕ, IntegrableOn
        (fun t : ℝ => Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t) (Ici 0) := by
      intro n
      have hεn := hε_pos n
      have hα_p := integrable_exp_pow_real (σ₀ := a + εseq n / 2) (σ := a + εseq n) (by linarith)
        (hα_int (((a + εseq n / 2 : ℝ) : ℂ)) (by simp; linarith)) (p + 1)
      refine (hα_p.const_mul (lam * vFun l γ 0)).mono' ?_ ?_
      · have hm_exp : AEStronglyMeasurable (fun t : ℝ => Real.exp (-εseq n * t))
            (volume.restrict (Ici 0)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        exact (hm_exp.mul hKJ_meas).congr (Eventually.of_forall fun t => by
          change Real.exp (-εseq n * t) * (KFejer lam (ξ - t) * J t) = _
          ring)
      · refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 ≤ t := ht
        have hnn : 0 ≤ Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (KFejer_nonneg hlam _)) (hJ_nonneg t ht0)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hK_le : KFejer lam (ξ - t) ≤ lam := by
          unfold KFejer; nlinarith [K1_le_one (lam * (ξ - t))]
        have hexp : Real.exp (-εseq n * t) * Real.exp (-a * t) = Real.exp (-(a + εseq n) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : Real.exp (-εseq n * t) * KFejer lam (ξ - t) ≤ Real.exp (-εseq n * t) * lam :=
          mul_le_mul_of_nonneg_left hK_le (Real.exp_pos _).le
        have h2 : t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t ≤
            t ^ (p + 1) * vFun l γ 0 * Real.exp (-a * t) * |α t| := by
          rw [abs_of_nonneg (hα_nonneg t ht0)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hv_anti ht0) (pow_nonneg ht0 _))
              (Real.exp_pos _).le)
            (hα_nonneg t ht0)
        dsimp only [J]
        calc Real.exp (-εseq n * t) * KFejer lam (ξ - t) *
              (t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t)
            ≤ Real.exp (-εseq n * t) * lam *
              (t ^ (p + 1) * vFun l γ 0 * Real.exp (-a * t) * |α t|) :=
              mul_le_mul h1 h2 (hJ_nonneg t ht0) (mul_nonneg (Real.exp_pos _).le hlam.le)
          _ = lam * vFun l γ 0 * (Real.exp (-(a + εseq n) * t) * t ^ (p + 1) * |α t|) := by
              rw [← hexp]; ring
    have hlint_eq : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (KFejer lam (ξ - t) * J t) =
        ENNReal.ofReal L := by
      have hsup : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
          ENNReal.ofReal (KFejer lam (ξ - t) * J t) =
            ⨆ n : ℕ, ENNReal.ofReal (Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t) := by
        refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 ≤ t := ht
        have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t)) := by
          intro m n hmn
          refine ENNReal.ofReal_le_ofReal ?_
          have hεle : εseq n ≤ εseq m := by
            dsimp only [εseq]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          have h1 : Real.exp (-εseq m * t) ≤ Real.exp (-εseq n * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (KFejer_nonneg hlam _)) (hJ_nonneg t ht0)
        have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t))
            atTop (nhds (ENNReal.ofReal (KFejer lam (ξ - t) * J t))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hc : Continuous (fun ε : ℝ => Real.exp (-ε * t) * KFejer lam (ξ - t) * J t) := by fun_prop
          have h0 : Real.exp (-(0 : ℝ) * t) * KFejer lam (ξ - t) * J t = KFejer lam (ξ - t) * J t := by simp
          rw [← h0]
          exact (hc.continuousAt (x := (0 : ℝ))).tendsto.comp
            (hε_lim.mono_right nhdsWithin_le_nhds)
        exact tendsto_nhds_unique htend (tendsto_atTop_iSup hmono)
      rw [lintegral_congr_ae hsup]
      have hmono_ae : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
          Monotone (fun n : ℕ => ENNReal.ofReal (Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t)) := by
        refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht m n hmn => ?_)
        have ht0 : 0 ≤ t := ht
        refine ENNReal.ofReal_le_ofReal ?_
        have hεle : εseq n ≤ εseq m := by
          dsimp only [εseq]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (KFejer_nonneg hlam _))
          (hJ_nonneg t ht0)
      rw [lintegral_iSup' (fun n => (hfn_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hmono_ae]
      have hlint_n : ∀ n : ℕ,
          ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t) =
            ENNReal.ofReal (∫ t in Ici (0 : ℝ), Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t) := by
        intro n
        exact (ofReal_integral_eq_lintegral_ofReal (hfn_int n)
          ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht =>
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (KFejer_nonneg hlam _)) (hJ_nonneg t ht)))).symm
      simp_rw [hlint_n]
      have hmono_int : Monotone (fun n : ℕ =>
          ENNReal.ofReal (∫ t in Ici (0 : ℝ), Real.exp (-εseq n * t) * KFejer lam (ξ - t) * J t)) := by
        intro m n hmn
        dsimp only
        rw [← hlint_n m, ← hlint_n n]
        exact lintegral_mono_ae (hmono_ae.mono fun t ht => ht hmn)
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hseq_lim)
    have hKJ_int : IntegrableOn (fun t : ℝ => KFejer lam (ξ - t) * J t) (Ici 0) := by
      refine ⟨hKJ_meas, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun t : ℝ => (‖KFejer lam (ξ - t) * J t‖ₑ)) =ᵐ[volume.restrict (Ici (0 : ℝ))]
          fun t : ℝ => ENNReal.ofReal (KFejer lam (ξ - t) * J t) := by
        refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
        dsimp only
        rw [Real.enorm_eq_ofReal (mul_nonneg (KFejer_nonneg hlam _) (hJ_nonneg t ht))]
      rw [lintegral_congr_ae heq, hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hKJ_int, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hKJ_int
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht =>
        mul_nonneg (KFejer_nonneg hlam _) (hJ_nonneg t ht)))
    rw [hlint_eq] at h1
    have hnn_int : 0 ≤ ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * J t :=
      setIntegral_nonneg measurableSet_Ici fun t ht =>
        mul_nonneg (KFejer_nonneg hlam _) (hJ_nonneg t ht)
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_int hL_nn).mp h1
  refine ⟨fun ξ => (hMCT ξ).1, ?_⟩
  -- Step 3: Let ξ → +∞ using Riemann–Lebesgue + DCT
  have h1_lim : Tendsto
      (fun ξ : ℝ => (∫ y in (-2 * lam)..(2 * lam),
        g y * (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))).re)
      atTop (nhds 0) := by
    have h0 := riemann_lebesgue_Ioc hlam (f := fun y => g y * (kFejer lam y : ℂ))
    have h1 : Tendsto
        (fun ξ : ℝ => (∫ y in (-2 * lam)..(2 * lam),
          g y * (kFejer lam y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))).re)
        atTop (nhds (0 : ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp h0
    simpa using h1
  have h2_lim : Tendsto
      (fun ξ : ℝ => ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * Q t)
      atTop (nhds (∫ u : ℝ, K1 u)) := by
    rw [← KFejer_integral_eq hlam]
    have hrew : ∀ ξ : ℝ, ∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * Q t =
        ∫ u : ℝ, KFejer lam u * (if -ξ ≤ u then Q (ξ + u) else 0) := by
      intro ξ
      rw [← integral_indicator measurableSet_Ici]
      have hshift := integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ => Set.indicator (Ici (0 : ℝ)) (fun t => KFejer lam (ξ - t) * Q t) t) ξ
      rw [← hshift]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [Set.indicator, mem_Ici]
      have hsub : ξ - (ξ + u) = -u := by ring
      rw [hsub, KFejer_even]
      by_cases h : -ξ ≤ u
      · have h0 : 0 ≤ ξ + u := by linarith
        simp [h, h0]
      · have h0 : ¬ (0 ≤ ξ + u) := by linarith
        simp [h, h0]
    simp_rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence (fun u => KFejer lam u * B) ?_ ?_
      ((KFejer_integrable hlam).mul_const B) ?_
    · filter_upwards with ξ
      have hQ_shift : AEStronglyMeasurable (fun u : ℝ => if -ξ ≤ u then Q (ξ + u) else 0) volume := by
        have hind : (fun u : ℝ => if -ξ ≤ u then Q (ξ + u) else 0) =
            (fun t : ℝ => Set.indicator (Ici (0 : ℝ)) Q t) ∘ (fun u : ℝ => ξ + u) := by
          ext u; simp only [Function.comp_def, Set.indicator, mem_Ici]
          by_cases h : -ξ ≤ u
          · simp [h, show 0 ≤ ξ + u by linarith]
          · simp [h, show ¬ (0 ≤ ξ + u) by linarith]
        rw [hind]
        have h1 : AEStronglyMeasurable (Set.indicator (Ici (0 : ℝ)) Q) volume :=
          (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hQ_meas
        exact h1.comp_quasiMeasurePreserving (measurePreserving_add_left (volume : Measure ℝ) ξ).quasiMeasurePreserving
      exact ((K1_continuous.comp (continuous_const.mul continuous_id)).const_mul lam).aestronglyMeasurable.mul
        hQ_shift
    · filter_upwards with ξ
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (KFejer_nonneg hlam u)]
      refine mul_le_mul_of_nonneg_left ?_ (KFejer_nonneg hlam u)
      split_ifs with h
      · exact hB (ξ + u) (by linarith)
      · rw [abs_zero]; exact hB_pos.le
    · refine Eventually.of_forall fun u => ?_
      have h1 : Tendsto (fun ξ : ℝ => Q (ξ + u)) atTop (nhds 1) :=
        hQ_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hev : (fun ξ : ℝ => KFejer lam u * (if -ξ ≤ u then Q (ξ + u) else 0)) =ᶠ[atTop]
          fun ξ : ℝ => KFejer lam u * Q (ξ + u) := by
        filter_upwards [eventually_ge_atTop (-u)] with ξ hξ
        rw [if_pos (by linarith)]
      simpa using (h1.const_mul (KFejer lam u)).congr' hev.symm
  have hsum := h1_lim.add (h2_lim.const_mul A)
  rw [zero_add] at hsum
  exact hsum.congr fun ξ => ((hMCT ξ).2).symm

/-! ## Section 6: Monotone pinching (`J(t) → A`) and Delange's Theorem I (Delange §3.4) -/

theorem delange_theorem_I
    (a A l : ℝ) (p : ℕ) (α β γ : ℝ → ℝ)
    (ha : 0 < a) (hA : 0 < A) (hl : 0 < l)
    (hα_mono : MonotoneOn α (Ici 0))
    (hα_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hα_int : ∀ s : ℂ, a < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Ici 0))
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Ici 0)))
    (hβ_bdd : ∀ T₀ : ℝ, 0 ≤ T₀ → ∃ C : ℝ, ∀ t ∈ Icc 0 T₀, |β t| ≤ C)
    (hβ_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Ici 0))
    (hγ_cont : ContinuousOn γ (Icc 0 l))
    (hγ_mono : MonotoneOn γ (Icc 0 l))
    (hγ_pos : ∀ u ∈ Ioc 0 l, 0 < γ u)
    (_hγ_log_int : IntegrableOn (fun u : ℝ => Real.log (1 / γ u)) (Ioc 0 l))
    (hβγ_lim : Tendsto (fun t : ℝ => t ^ (p + 1) * β t * ∫ u in (0 : ℝ)..l, Real.exp (-t * u) * γ u)
      atTop (nhds 1))
    (hF_lim : ∀ y : ℝ, y ≠ 0 →
      ∃ L : ℂ,
        Tendsto
          (iteratedDeriv p (fun s : ℂ => laplace α s - (A : ℂ) * laplace β (s - (a : ℂ))))
          (nhdsWithin ((a : ℂ) + (y : ℂ) * Complex.I) {s : ℂ | a < s.re})
          (nhds L))
    (hF_sing : ∃ (T : ℝ) (ψ : ℝ → ℝ),
      0 < T ∧ T ≤ l ∧
      (∀ t ∈ Ioc 0 T, 0 < ψ t) ∧
      AntitoneOn ψ (Ioc 0 T) ∧
      IntegrableOn ψ (Ioc 0 T) ∧
      IntegrableOn (fun t : ℝ => ψ t * Real.log (1 / γ t)) (Ioc 0 T) ∧
      (fun s : ℂ =>
        iteratedDeriv p (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
          ((a : ℂ) + s))
        =O[nhdsWithin 0 {s : ℂ | 0 < s.re}]
        (fun s : ℂ => ψ ‖s‖ / γ ‖s‖)) :
    Tendsto (fun t : ℝ => α t / (A * Real.exp (a * t) * β t)) atTop (nhds 1) := by
  obtain ⟨T, ψ, hT0, hTl, hψ_pos, hψ_anti, hψ_int, hψ_log_int, hF_bigO⟩ := hF_sing
  set J : ℝ → ℝ := fun t => t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t
  set CK : ℝ := ∫ u : ℝ, K1 u
  have hCK_pos : 0 < CK := K1_integral_pos
  have hv_pos : ∀ t, 0 < vFun l γ t := vFun_pos hl hγ_cont hγ_pos
  have hv_anti : Antitone (vFun l γ) := vFun_antitone hl hγ_cont hγ_pos
  have hJ_nn : ∀ t, 0 ≤ t → 0 ≤ J t := fun t ht =>
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) (hv_pos t).le) (Real.exp_pos _).le)
      (hα_nonneg t ht)
  have hconv := fejer_conv_tendsto ha hA hl hT0 hTl p hα_mono hα_nonneg hα_int
    hβ_meas hβ_bdd hβ_int hγ_cont hγ_mono hγ_pos hβγ_lim hF_lim hψ_pos hψ_anti hψ_int hψ_log_int hF_bigO
  -- Helper: ∫_{-L}^{L} K1 u du → CK as L → +∞
  have hK1_trunc : Tendsto (fun L : ℝ => ∫ u in Icc (-L) L, K1 u) atTop (nhds CK) := by
    have hrew : ∀ L : ℝ, ∫ u in Icc (-L) L, K1 u = ∫ u : ℝ, Set.indicator (Icc (-L) L) K1 u :=
      fun L => (integral_indicator measurableSet_Icc).symm
    simp_rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence K1 ?_ ?_ K1_integrable ?_
    · filter_upwards with L
      exact K1_continuous.aestronglyMeasurable.indicator measurableSet_Icc
    · filter_upwards with L
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => K1_nonneg _) u)]
      exact Set.indicator_le_self' (fun _ _ => K1_nonneg _) u
    · refine Eventually.of_forall fun u => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |u|] with L hL
      have hu_mem : u ∈ Icc (-L) L := abs_le.mp hL
      exact (Set.indicator_of_mem hu_mem K1).symm
  -- Helper: ∫_{ξ-h}^{ξ+h} KFejer lam (ξ - t) dt = ∫_{Icc (-lam*h) (lam*h)} K1 u du
  have hK_win : ∀ (lam h ξ : ℝ), 0 < lam → 0 < h →
      ∫ t in Icc (ξ - h) (ξ + h), KFejer lam (ξ - t) = ∫ u in Icc (-lam * h) (lam * h), K1 u := by
    intro lam h ξ hlam hh
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : ξ - h ≤ ξ + h)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by nlinarith : -lam * h ≤ lam * h)]
    have h1 : ∫ t in (ξ - h)..(ξ + h), KFejer lam (ξ - t) =
        ∫ v in (-h)..h, KFejer lam v := by
      have hsub := intervalIntegral.integral_comp_sub_left (f := KFejer lam) ξ (a := ξ - h) (b := ξ + h)
      have heq1 : ξ - (ξ + h) = -h := by ring
      have heq2 : ξ - (ξ - h) = h := by ring
      rw [heq1, heq2] at hsub
      exact hsub
    rw [h1]
    unfold KFejer
    rw [intervalIntegral.integral_const_mul]
    have h4 := intervalIntegral.integral_comp_mul_left (f := K1) (a := -h) (b := h) hlam.ne'
    rw [smul_eq_mul] at h4
    have h5 : lam * (lam⁻¹ * ∫ u in (lam * -h)..(lam * h), K1 u) = ∫ u in (-lam * h)..(lam * h), K1 u := by
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
      have heq : lam * -h = -lam * h := by ring
      rw [heq]
    rw [← h4] at h5
    exact h5
  -- Helper: vFun shift ratio at ξ ± h
  have hv_ratio : ∀ h : ℝ, 0 < h →
      Tendsto (fun ξ : ℝ => vFun l γ (ξ + h) / vFun l γ (ξ - h)) atTop (nhds 1) := by
    intro h hh
    have h1 := vFun_shift_tendsto hl hγ_cont hγ_pos (h := 2 * h) (by linarith)
    have h2 := h1.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -h)))
    refine h2.congr fun ξ => ?_
    change vFun l γ (ξ + -h + 2 * h) / vFun l γ (ξ + -h) = vFun l γ (ξ + h) / vFun l γ (ξ - h)
    have heq1 : ξ + -h + 2 * h = ξ + h := by ring
    have heq2 : ξ + -h = ξ - h := by ring
    rw [heq1, heq2]
  -- Step 6.1: Upper bound: ∀ δ > 0, ∀ᶠ t in atTop, J t ≤ A + δ (Delange §3.4.1)
  have hJ_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, J t ≤ A + δ := by
    intro δ hδ
    have hexp_lim : Tendsto (fun h : ℝ => Real.exp (2 * a * h) * A) (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds A) := by
      have hc : Continuous (fun h : ℝ => Real.exp (2 * a * h) * A) := by fun_prop
      have h1 : Tendsto (fun h : ℝ => Real.exp (2 * a * h) * A) (nhdsWithin 0 (Ioi (0 : ℝ)))
          (nhds (Real.exp (2 * a * 0) * A)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have : (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨h, hh_exp, hh0⟩ := ((hexp_lim.eventually (Iio_mem_nhds (by linarith : A < A + δ / 2))).and
      self_mem_nhdsWithin).exists
    have hfrac_lim : Tendsto (fun lam : ℝ => Real.exp (2 * a * h) * (A * CK) / ∫ u in Icc (-lam * h) (lam * h), K1 u)
        atTop (nhds (Real.exp (2 * a * h) * A)) := by
      have h1 : Tendsto (fun lam : ℝ => ∫ u in Icc (-lam * h) (lam * h), K1 u) atTop (nhds CK) := by
        have hcomp := hK1_trunc.comp (Tendsto.atTop_mul_const hh0 tendsto_id)
        refine hcomp.congr fun lam => ?_; dsimp only [Function.comp_def]; congr 1; ext u; simp [neg_mul]
      have h2 := (tendsto_const_nhds (x := Real.exp (2 * a * h) * (A * CK))).div h1 hCK_pos.ne'
      have hval : Real.exp (2 * a * h) * (A * CK) / CK = Real.exp (2 * a * h) * A := by
        field_simp [hCK_pos.ne']
      rwa [hval] at h2
    obtain ⟨lam, hlam0, hlam_lt, hwin_pos⟩ :
        ∃ lam : ℝ, 0 < lam ∧
          Real.exp (2 * a * h) * (A * CK) / ∫ u in Icc (-lam * h) (lam * h), K1 u < A + 3 * δ / 4 ∧
          0 < ∫ u in Icc (-lam * h) (lam * h), K1 u := by
      have h1 : Tendsto (fun lam : ℝ => ∫ u in Icc (-lam * h) (lam * h), K1 u) atTop (nhds CK) := by
        have hcomp := hK1_trunc.comp (Tendsto.atTop_mul_const hh0 tendsto_id)
        refine hcomp.congr fun lam => ?_; dsimp only [Function.comp_def]; congr 1; ext u; simp [neg_mul]
      obtain ⟨lam, ⟨hlam_gt, hlt⟩, hpos⟩ :=
        (((eventually_gt_atTop (0 : ℝ)).and
          (hfrac_lim.eventually (Iio_mem_nhds (by linarith : Real.exp (2 * a * h) * A < A + 3 * δ / 4)))).and
          (h1.eventually (Ioi_mem_nhds (by linarith : 0 < CK)))).exists
      exact ⟨lam, hlam_gt, hlt, hpos⟩
    set win := ∫ u in Icc (-lam * h) (lam * h), K1 u
    have hmain_lim : Tendsto
        (fun ξ : ℝ => Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) *
          ((∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * J t) / win))
        atTop (nhds (Real.exp (2 * a * h) * (A * CK) / win)) := by
      have hr : Tendsto (fun ξ : ℝ => vFun l γ (ξ - h) / vFun l γ (ξ + h)) atTop (nhds 1) := by
        have h1 := (hv_ratio h hh0).inv₀ one_ne_zero
        simpa [inv_div] using h1
      have hc := ((hconv lam hlam0).2.div_const win)
      have hprod := (hr.const_mul (Real.exp (2 * a * h))).mul hc
      simpa [J, CK, mul_one, mul_div_assoc] using hprod
    have hev_ξ : ∀ᶠ ξ : ℝ in atTop,
        h ≤ ξ ∧
        Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) *
          ((∫ t in Ici (0 : ℝ), KFejer lam (ξ - t) * J t) / win) < A + δ :=
      (eventually_ge_atTop h).and (hmain_lim.eventually (Iio_mem_nhds (by linarith)))
    have hev_t := (tendsto_id.atTop_add (tendsto_const_nhds (x := h))).eventually hev_ξ
    filter_upwards [hev_t] with t ⟨ht_ge, ht_bound⟩
    dsimp only [id] at ht_ge ht_bound
    set ξ := t + h
    have hξh : ξ - h = t := by dsimp [ξ]; ring
    have ht0 : 0 ≤ t := by linarith
    have hsub : Icc (ξ - h) (ξ + h) ⊆ Ici (0 : ℝ) := fun s hs => by
      show (0 : ℝ) ≤ s; linarith [hs.1]
    have hpt_lo : ∀ s ∈ Icc (ξ - h) (ξ + h),
        J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
          KFejer lam (ξ - s) ≤ KFejer lam (ξ - s) * J s := by
      intro s hs
      have hs0 : 0 ≤ s := hsub hs
      have hJ_lo : J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) ≤ J s := by
        have hpow : (ξ - h) ^ (p + 1) ≤ s ^ (p + 1) := pow_le_pow_left₀ (by linarith) hs.1 _
        have hv : vFun l γ (ξ + h) ≤ vFun l γ s := hv_anti hs.2
        have hexp : Real.exp (-a * (ξ + h)) ≤ Real.exp (-a * s) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2])
        have hα : α (ξ - h) ≤ α s := hα_mono (show (0 : ℝ) ≤ ξ - h by linarith) hs0 hs.1
        have hEq : J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) =
            (ξ - h) ^ (p + 1) * vFun l γ (ξ + h) * Real.exp (-a * (ξ + h)) * α (ξ - h) := by
          dsimp only [J]
          have hvne : vFun l γ (ξ - h) ≠ 0 := (hv_pos _).ne'
          have hexp2 : Real.exp (-a * (ξ - h)) * Real.exp (-2 * a * h) = Real.exp (-a * (ξ + h)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (ξ - h) ^ (p + 1) * vFun l γ (ξ - h) * Real.exp (-a * (ξ - h)) * α (ξ - h) *
                Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h))
              = (ξ - h) ^ (p + 1) * (vFun l γ (ξ - h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h))) *
                  (Real.exp (-a * (ξ - h)) * Real.exp (-2 * a * h)) * α (ξ - h) := by ring
            _ = (ξ - h) ^ (p + 1) * vFun l γ (ξ + h) * Real.exp (-a * (ξ + h)) * α (ξ - h) := by
                rw [mul_div_cancel₀ _ hvne, hexp2]
        rw [hEq]; dsimp only [J]
        have h1 : (ξ - h) ^ (p + 1) * vFun l γ (ξ + h) ≤ s ^ (p + 1) * vFun l γ s :=
          mul_le_mul hpow hv (hv_pos _).le (pow_nonneg hs0 _)
        have h2 : (ξ - h) ^ (p + 1) * vFun l γ (ξ + h) * Real.exp (-a * (ξ + h)) ≤
            s ^ (p + 1) * vFun l γ s * Real.exp (-a * s) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (mul_nonneg (pow_nonneg hs0 _) (hv_pos s).le)
        exact mul_le_mul h2 hα (hα_nonneg _ (by linarith))
          (mul_nonneg (mul_nonneg (pow_nonneg hs0 _) (hv_pos s).le) (Real.exp_pos _).le)
      rw [mul_comm (KFejer lam (ξ - s))]
      exact mul_le_mul_of_nonneg_right hJ_lo (KFejer_nonneg hlam0 _)
    have hint_win : IntegrableOn (fun s => KFejer lam (ξ - s) * J s) (Icc (ξ - h) (ξ + h)) :=
      ((hconv lam hlam0).1 ξ).mono_set hsub
    have hK_cont_shift : Continuous (fun s => KFejer lam (ξ - s)) :=
      (K1_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul lam
    have hint_lo : IntegrableOn
        (fun s => J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
          KFejer lam (ξ - s)) (Icc (ξ - h) (ξ + h)) :=
      (hK_cont_shift.continuousOn.integrableOn_Icc).const_mul _
    have hineq : J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win ≤
        ∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s := by
      calc J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win
          = ∫ s in Icc (ξ - h) (ξ + h),
              J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
                KFejer lam (ξ - s) := by
            rw [integral_const_mul, hK_win lam h ξ hlam0 hh0]
        _ ≤ ∫ s in Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s :=
            setIntegral_mono_on hint_lo hint_win measurableSet_Icc hpt_lo
        _ ≤ ∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s :=
            setIntegral_mono_set ((hconv lam hlam0).1 ξ)
              ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs =>
                mul_nonneg (KFejer_nonneg hlam0 _) (hJ_nn s hs))) hsub.eventuallyLE
    have hJ_le : J (ξ - h) ≤ Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) *
        ((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) / win) := by
      have hpos_fac : 0 < Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win :=
        mul_pos (mul_pos (Real.exp_pos _) (div_pos (hv_pos _) (hv_pos _))) hwin_pos
      have h1 : J (ξ - h) * (Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win) ≤
          ∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s := by
        linarith [show J (ξ - h) * (Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win) =
          J (ξ - h) * Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win by ring]
      have h2 := (le_div_iff₀ hpos_fac).mpr h1
      have hinv : (∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) /
            (Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) * win) =
          Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) *
            ((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) / win) := by
        have hv1 : vFun l γ (ξ + h) ≠ 0 := (hv_pos _).ne'
        have hv2 : vFun l γ (ξ - h) ≠ 0 := (hv_pos _).ne'
        have hexp : Real.exp (-(2 * a * h)) * Real.exp (2 * a * h) = 1 := by
          rw [← Real.exp_add]; simp
        field_simp [hv1, hv2, hwin_pos.ne', (Real.exp_pos (-2 * a * h)).ne']
        rw [mul_assoc, hexp, mul_one]
      rwa [hinv] at h2
    rw [hξh] at hJ_le
    exact hJ_le.trans (by simpa [ξ, hξh] using ht_bound.le)
  -- Step 6.2: J is globally bounded on [0, ∞) (Delange §3.4.2)
  have hJ_bdd : ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 ≤ t → J t ≤ R := by
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hJ_upper 1 zero_lt_one)
    set T₁ := max T₀ 0
    have hT₁0 : (0 : ℝ) ≤ T₁ := le_max_right _ _
    refine ⟨max (T₁ ^ (p + 1) * vFun l γ 0 * α T₁) (A + 1), by positivity, fun t ht => ?_⟩
    by_cases hle : t ≤ T₁
    · dsimp only [J]
      have h1 : t ^ (p + 1) ≤ T₁ ^ (p + 1) := pow_le_pow_left₀ ht hle _
      have h2 : vFun l γ t ≤ vFun l γ 0 := hv_anti ht
      have h3 : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h4 : α t ≤ α T₁ := hα_mono ht hT₁0 hle
      have hprod : t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) * α t ≤
          T₁ ^ (p + 1) * vFun l γ 0 * 1 * α T₁ := by
        have h12 : t ^ (p + 1) * vFun l γ t ≤ T₁ ^ (p + 1) * vFun l γ 0 :=
          mul_le_mul h1 h2 (hv_pos t).le (pow_nonneg hT₁0 _)
        have h123 : t ^ (p + 1) * vFun l γ t * Real.exp (-a * t) ≤ T₁ ^ (p + 1) * vFun l γ 0 * 1 :=
          mul_le_mul h12 h3 (Real.exp_pos _).le (mul_nonneg (pow_nonneg hT₁0 _) (hv_pos 0).le)
        exact mul_le_mul h123 h4 (hα_nonneg t ht)
          (mul_nonneg (mul_nonneg (pow_nonneg hT₁0 _) (hv_pos 0).le) zero_le_one)
      rw [mul_one] at hprod
      exact hprod.trans (le_max_left _ _)
    · push Not at hle
      exact (hT₀ t ((le_max_left T₀ 0).trans hle.le)).trans (le_max_right _ _)
  obtain ⟨R, hR_pos, hR⟩ := hJ_bdd
  -- Step 6.3: Lower bound: ∀ δ > 0, ∀ᶠ t in atTop, A - δ ≤ J t (Delange §3.4.2)
  have hJ_lower : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, A - δ ≤ J t := by
    intro δ hδ
    have hexp_lim : Tendsto (fun h : ℝ => Real.exp (-2 * a * h) * A) (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds A) := by
      have hc : Continuous (fun h : ℝ => Real.exp (-2 * a * h) * A) := by fun_prop
      have h1 : Tendsto (fun h : ℝ => Real.exp (-2 * a * h) * A) (nhdsWithin 0 (Ioi (0 : ℝ)))
          (nhds (Real.exp (-2 * a * 0) * A)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have : (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨h, hh_exp, hh0⟩ := ((hexp_lim.eventually (Ioi_mem_nhds (by linarith : A - δ / 2 < A))).and
      self_mem_nhdsWithin).exists
    have hwin_lim : Tendsto (fun lam : ℝ => ∫ u in Icc (-lam * h) (lam * h), K1 u) atTop (nhds CK) := by
      have hcomp := hK1_trunc.comp (Tendsto.atTop_mul_const hh0 tendsto_id)
      refine hcomp.congr fun lam => ?_; dsimp only [Function.comp_def]; congr 1; ext u; simp [neg_mul]
    have hfrac_lim : Tendsto
        (fun lam : ℝ => Real.exp (-2 * a * h) *
          (A * CK - R * (CK - ∫ u in Icc (-lam * h) (lam * h), K1 u)) /
          ∫ u in Icc (-lam * h) (lam * h), K1 u)
        atTop (nhds (Real.exp (-2 * a * h) * A)) := by
      have hnum : Tendsto (fun lam : ℝ => Real.exp (-2 * a * h) *
          (A * CK - R * (CK - ∫ u in Icc (-lam * h) (lam * h), K1 u)))
          atTop (nhds (Real.exp (-2 * a * h) * (A * CK))) := by
        have h1 : Tendsto (fun lam : ℝ => A * CK - R * (CK - ∫ u in Icc (-lam * h) (lam * h), K1 u))
            atTop (nhds (A * CK - R * (CK - CK))) :=
          tendsto_const_nhds.sub ((tendsto_const_nhds.sub hwin_lim).const_mul R)
        rw [sub_self, mul_zero, sub_zero] at h1
        exact h1.const_mul (Real.exp (-2 * a * h))
      have hq := hnum.div hwin_lim hCK_pos.ne'
      have hval : Real.exp (-2 * a * h) * (A * CK) / CK = Real.exp (-2 * a * h) * A := by
        field_simp [hCK_pos.ne']
      rwa [hval] at hq
    obtain ⟨lam, hlam0, hlam_gt, hwin_pos⟩ :
        ∃ lam : ℝ, 0 < lam ∧
          A - 3 * δ / 4 < Real.exp (-2 * a * h) *
            (A * CK - R * (CK - ∫ u in Icc (-lam * h) (lam * h), K1 u)) /
            ∫ u in Icc (-lam * h) (lam * h), K1 u ∧
          0 < ∫ u in Icc (-lam * h) (lam * h), K1 u := by
      obtain ⟨lam, ⟨hlam_gt, hlt⟩, hpos⟩ :=
        (((eventually_gt_atTop (0 : ℝ)).and
          (hfrac_lim.eventually (Ioi_mem_nhds (by linarith : A - 3 * δ / 4 < Real.exp (-2 * a * h) * A)))).and
          (hwin_lim.eventually (Ioi_mem_nhds (by linarith : 0 < CK)))).exists
      exact ⟨lam, hlam_gt, hlt, hpos⟩
    set win := ∫ u in Icc (-lam * h) (lam * h), K1 u
    have hmain_lim : Tendsto
        (fun ξ : ℝ => Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
          (((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win)) / win))
        atTop (nhds (Real.exp (-2 * a * h) * (A * CK - R * (CK - win)) / win)) := by
      have hc := (((hconv lam hlam0).2.sub (tendsto_const_nhds (x := R * (CK - win)))).div_const win)
      have hprod := ((hv_ratio h hh0).const_mul (Real.exp (-2 * a * h))).mul hc
      simpa [J, CK, mul_one, mul_div_assoc] using hprod
    have hev_ξ : ∀ᶠ ξ : ℝ in atTop,
        h ≤ ξ ∧
        A - δ < Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
          (((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win)) / win) :=
      (eventually_ge_atTop h).and (hmain_lim.eventually (Ioi_mem_nhds (by linarith)))
    have hev_t := (tendsto_id.atTop_add (tendsto_const_nhds (x := -h))).eventually hev_ξ
    filter_upwards [hev_t] with t ⟨ht_ge, ht_bound⟩
    dsimp only [id] at ht_ge ht_bound
    set ξ := t + -h
    have hξh : ξ + h = t := by dsimp [ξ]; ring
    have hsub : Icc (ξ - h) (ξ + h) ⊆ Ici (0 : ℝ) := fun s hs => by
      show (0 : ℝ) ≤ s; linarith [hs.1]
    have hK_shift : Integrable (fun s : ℝ => KFejer lam (ξ - s)) :=
      (KFejer_integrable hlam0).comp_sub_left ξ
    have hK_shift_int : ∫ s : ℝ, KFejer lam (ξ - s) = CK := by
      rw [integral_sub_left_eq_self (KFejer lam) volume ξ, KFejer_integral_eq hlam0]
    have hsplit_int : ∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s =
        (∫ s in Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s) +
        (∫ s in Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s) := by
      have hunion : Ici (0 : ℝ) = Icc (ξ - h) (ξ + h) ∪ (Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h)) :=
        (Set.union_sdiff_cancel hsub).symm
      nth_rw 1 [hunion]
      exact setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Ici.diff measurableSet_Icc)
        (((hconv lam hlam0).1 ξ).mono_set hsub)
        (((hconv lam hlam0).1 ξ).mono_set Set.sdiff_subset)
    have htail_le : ∫ s in Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s ≤
        R * (CK - win) := by
      have h1 : ∫ s in Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s ≤
          ∫ s in Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h), R * KFejer lam (ξ - s) := by
        refine setIntegral_mono_on (((hconv lam hlam0).1 ξ).mono_set Set.sdiff_subset)
          ((hK_shift.integrableOn).const_mul R) (measurableSet_Ici.diff measurableSet_Icc)
          fun s hs => ?_
        rw [mul_comm R]
        exact mul_le_mul_of_nonneg_left (hR s hs.1) (KFejer_nonneg hlam0 _)
      have h2 : ∫ s in Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h), R * KFejer lam (ξ - s) ≤
          ∫ s in (Icc (ξ - h) (ξ + h))ᶜ, R * KFejer lam (ξ - s) :=
        setIntegral_mono_set (hK_shift.integrableOn.const_mul R)
          (Eventually.of_forall fun s => mul_nonneg hR_pos.le (KFejer_nonneg hlam0 _))
          (show Ici (0 : ℝ) \ Icc (ξ - h) (ξ + h) ⊆ (Icc (ξ - h) (ξ + h))ᶜ from fun _ hs => hs.2).eventuallyLE
      have h3 : ∫ s in (Icc (ξ - h) (ξ + h))ᶜ, R * KFejer lam (ξ - s) = R * (CK - win) := by
        rw [integral_const_mul]
        have hcomp_add : (∫ s in Icc (ξ - h) (ξ + h), KFejer lam (ξ - s)) +
            (∫ s in (Icc (ξ - h) (ξ + h))ᶜ, KFejer lam (ξ - s)) = ∫ s : ℝ, KFejer lam (ξ - s) :=
          integral_add_compl measurableSet_Icc hK_shift
        rw [hK_win lam h ξ hlam0 hh0, hK_shift_int] at hcomp_add
        have hdiff_c : ∫ s in (Icc (ξ - h) (ξ + h))ᶜ, KFejer lam (ξ - s) = CK - win := by linarith
        rw [hdiff_c]
      exact (h1.trans h2).trans_eq h3
    have hmid_le : ∫ s in Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s ≤
        J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win := by
      have hpt_hi : ∀ s ∈ Icc (ξ - h) (ξ + h),
          KFejer lam (ξ - s) * J s ≤
            J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) *
              KFejer lam (ξ - s) := by
        intro s hs
        have hs0 : 0 ≤ s := hsub hs
        have hJ_hi : J s ≤ J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) := by
          have hpow : s ^ (p + 1) ≤ (ξ + h) ^ (p + 1) := pow_le_pow_left₀ hs0 hs.2 _
          have hv : vFun l γ s ≤ vFun l γ (ξ - h) := hv_anti hs.1
          have hexp : Real.exp (-a * s) ≤ Real.exp (-a * (ξ - h)) :=
            Real.exp_le_exp.mpr (by nlinarith [hs.1])
          have hα : α s ≤ α (ξ + h) := hα_mono hs0 (show (0 : ℝ) ≤ ξ + h by linarith) hs.2
          have hEq : J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) =
              (ξ + h) ^ (p + 1) * vFun l γ (ξ - h) * Real.exp (-a * (ξ - h)) * α (ξ + h) := by
            dsimp only [J]
            have hvne : vFun l γ (ξ + h) ≠ 0 := (hv_pos _).ne'
            have hexp2 : Real.exp (-a * (ξ + h)) * Real.exp (2 * a * h) = Real.exp (-a * (ξ - h)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc (ξ + h) ^ (p + 1) * vFun l γ (ξ + h) * Real.exp (-a * (ξ + h)) * α (ξ + h) *
                  Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h))
                = (ξ + h) ^ (p + 1) * (vFun l γ (ξ + h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h))) *
                    (Real.exp (-a * (ξ + h)) * Real.exp (2 * a * h)) * α (ξ + h) := by ring
              _ = (ξ + h) ^ (p + 1) * vFun l γ (ξ - h) * Real.exp (-a * (ξ - h)) * α (ξ + h) := by
                  rw [mul_div_cancel₀ _ hvne, hexp2]
          rw [hEq]; dsimp only [J]
          have h1 : s ^ (p + 1) * vFun l γ s ≤ (ξ + h) ^ (p + 1) * vFun l γ (ξ - h) :=
            mul_le_mul hpow hv (hv_pos s).le (pow_nonneg (by linarith) _)
          have h2 : s ^ (p + 1) * vFun l γ s * Real.exp (-a * s) ≤
              (ξ + h) ^ (p + 1) * vFun l γ (ξ - h) * Real.exp (-a * (ξ - h)) :=
            mul_le_mul h1 hexp (Real.exp_pos _).le
              (mul_nonneg (pow_nonneg (by linarith) _) (hv_pos _).le)
          exact mul_le_mul h2 hα (hα_nonneg s hs0)
            (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (hv_pos _).le) (Real.exp_pos _).le)
        rw [mul_comm (KFejer lam (ξ - s))]
        exact mul_le_mul_of_nonneg_right hJ_hi (KFejer_nonneg hlam0 _)
      have hK_cont_shift : Continuous (fun s => KFejer lam (ξ - s)) :=
        (K1_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul lam
      calc ∫ s in Icc (ξ - h) (ξ + h), KFejer lam (ξ - s) * J s
          ≤ ∫ s in Icc (ξ - h) (ξ + h),
              J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) *
                KFejer lam (ξ - s) :=
            setIntegral_mono_on (((hconv lam hlam0).1 ξ).mono_set hsub)
              ((hK_cont_shift.continuousOn.integrableOn_Icc).const_mul _) measurableSet_Icc hpt_hi
        _ = J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win := by
            rw [integral_const_mul, hK_win lam h ξ hlam0 hh0]
    have hJ_ge : Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
          (((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win)) / win) ≤
        J (ξ + h) := by
      have hpos_fac : 0 < Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win :=
        mul_pos (mul_pos (Real.exp_pos _) (div_pos (hv_pos _) (hv_pos _))) hwin_pos
      have h1 : (∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win) ≤
          J (ξ + h) * (Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win) := by
        linarith [show J (ξ + h) * (Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win) =
          J (ξ + h) * Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win by ring]
      have h2 := (div_le_iff₀ hpos_fac).mpr h1
      have hinv : ((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win)) /
            (Real.exp (2 * a * h) * (vFun l γ (ξ - h) / vFun l γ (ξ + h)) * win) =
          Real.exp (-2 * a * h) * (vFun l γ (ξ + h) / vFun l γ (ξ - h)) *
            (((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win)) / win) := by
        have hv1 : vFun l γ (ξ + h) ≠ 0 := (hv_pos _).ne'
        have hv2 : vFun l γ (ξ - h) ≠ 0 := (hv_pos _).ne'
        have hexp : Real.exp (2 * a * h) * Real.exp (-(2 * a * h)) = 1 := by
          rw [← Real.exp_add]; simp
        field_simp [hv1, hv2, hwin_pos.ne', (Real.exp_pos (2 * a * h)).ne']
        rw [mul_assoc, hexp, mul_one]
      rwa [hinv] at h2
    rw [hξh] at hJ_ge
    have ht_le : A - δ ≤ Real.exp (-2 * a * h) * (vFun l γ t / vFun l γ (ξ - h)) *
        (((∫ s in Ici (0 : ℝ), KFejer lam (ξ - s) * J s) - R * (CK - win)) / win) := by
      simpa [ξ, hξh] using ht_bound.le
    exact ht_le.trans hJ_ge
  -- Step 6.4: Combine upper and lower bounds to get J(t) → A
  have hJ_lim : Tendsto J atTop (nhds A) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hJ_upper (δ / 2) (by linarith))
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (hJ_lower (δ / 2) (by linarith))
    refine ⟨max T₁ T₂, fun t ht => ?_⟩
    have h1 := hT₁ t ((le_max_left _ _).trans ht)
    have h2 := hT₂ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Step 6.5: Conclude α(t) / (A * e^{at} * β(t)) → 1
  have hdiv_lim : Tendsto (fun t : ℝ => J t / (A * (t ^ (p + 1) * β t * vFun l γ t))) atTop (nhds 1) := by
    have hden : Tendsto (fun t : ℝ => A * (t ^ (p + 1) * β t * vFun l γ t)) atTop (nhds A) := by
      have h1 : Tendsto (fun t : ℝ => A * (t ^ (p + 1) * β t * vFun l γ t)) atTop (nhds (A * 1)) :=
        hβγ_lim.const_mul A
      rwa [mul_one] at h1
    have hq : Tendsto (fun t : ℝ => J t / (A * (t ^ (p + 1) * β t * vFun l γ t))) atTop (nhds (A / A)) :=
      hJ_lim.div hden hA.ne'
    rwa [div_self hA.ne'] at hq
  refine hdiv_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [J]
  have hpow_ne : t ^ (p + 1) ≠ 0 := pow_ne_zero _ ht.ne'
  have hv_ne : vFun l γ t ≠ 0 := (hv_pos t).ne'
  have hexp_eq : Real.exp (-a * t) = (Real.exp (a * t))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hexp_eq]
  field_simp [hpow_ne, hv_ne, (Real.exp_pos (a * t)).ne']

end OMA.P_mo_398287

theorem OMA.solution : type_of% @OMA.S_mo_398287.main :=
  OMA.P_mo_398287.delange_theorem_I
