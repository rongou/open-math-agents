-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_76563

namespace MO76563

open Set Filter Topology

/-! ### Section 1: Analyticity, Local Normal Form, and Half-Branch Pairing -/

private lemma analyticAt_re {f : ℝ → ℂ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun x => (f x).re) t :=
  (Complex.reCLM.analyticAt (f t)).comp hf

private lemma analyticAt_im {f : ℝ → ℂ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun x => (f x).im) t :=
  (Complex.imCLM.analyticAt (f t)).comp hf

private lemma not_eventuallyEq_const {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ¬ ∀ᶠ t in 𝓝 t₀, γ t = γ t₀ := by
  intro hev
  have heq : EqOn γ (fun _ => γ t₀) (Icc 0 1) :=
    hγ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc ht₀ hev
  obtain ⟨s, hs, t, ht, hne⟩ := hnc
  exact hne ((heq hs).trans (heq ht).symm)

private lemma not_eventuallyEq_zero_deriv {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ¬ ∀ᶠ t in 𝓝 t₀, deriv γ t = 0 := by
  intro hev
  have hderiv_an : AnalyticOnNhd ℝ (deriv γ) (Icc 0 1) := hγ.deriv
  have hzero : EqOn (deriv γ) (fun _ => (0 : ℂ)) (Icc 0 1) :=
    hderiv_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc ht₀ hev
  have hdiff : DifferentiableOn ℝ γ (Icc 0 1) :=
    fun t ht => (hγ t ht).differentiableAt.differentiableWithinAt
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t := by
    intro s hs t ht
    refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff (fun x hx => ?_) hs ht
    have hdw : derivWithin γ (Icc 0 1) x = 0 := by
      rw [(hγ x hx).differentiableAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)]
      exact hzero hx
    ext1
    change fderivWithin ℝ γ (Icc 0 1) x 1 = 0
    exact hdw
  obtain ⟨s, hs, t, ht, hne⟩ := hnc
  exact hne (hconst s hs t ht)

private lemma finite_zeros_on_Icc {f : ℝ → ℂ}
    (hf : AnalyticOnNhd ℝ f (Icc 0 1))
    (hnz : ∀ t₀ ∈ Icc (0 : ℝ) 1, ¬ ∀ᶠ t in 𝓝 t₀, f t = 0) :
    {t ∈ Icc (0 : ℝ) 1 | f t = 0}.Finite := by
  by_contra hinf
  have hS : {t ∈ Icc (0 : ℝ) 1 | f t = 0}.Infinite := hinf
  obtain ⟨t₀, ht₀, hacc⟩ :=
    isCompact_Icc.isCountablyCompact.exists_accPt_of_infinite (fun _ hx => hx.1) hS
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, f t = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono fun t ht => ht.2
  exact hnz t₀ ht₀ ((hf t₀ ht₀).frequently_zero_iff_eventually_zero.mp hfreq)

private lemma finite_preimage {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t)
    (q : ℂ) :
    {t ∈ Icc (0 : ℝ) 1 | γ t = q}.Finite := by
  have hsub : {t ∈ Icc (0 : ℝ) 1 | γ t = q} = {t ∈ Icc (0 : ℝ) 1 | γ t - q = 0} := by
    ext t; simp [sub_eq_zero]
  rw [hsub]
  refine finite_zeros_on_Icc (hγ.sub analyticOnNhd_const) fun t₀ ht₀ hev => ?_
  have hq : γ t₀ = q := sub_eq_zero.mp hev.self_of_nhds
  apply not_eventuallyEq_const hγ hnc ht₀
  filter_upwards [hev] with t ht
  rw [hq, sub_eq_zero.mp ht]

private lemma finite_critical {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t) :
    {t ∈ Icc (0 : ℝ) 1 | deriv γ t = 0}.Finite :=
  finite_zeros_on_Icc hγ.deriv (fun _ ht₀ => not_eventuallyEq_zero_deriv hγ hnc ht₀)

private lemma analyticAt_rpow_of_pos {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : 0 < g 0) (a : ℝ) :
    AnalyticAt ℝ (fun u => (g u) ^ a) 0 := by
  have hbase : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ a) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hinner : AnalyticAt ℝ (fun u : ℝ => g u / g 0 - 1) 0 :=
    (hg.div analyticAt_const hg0.ne').sub analyticAt_const
  have h0 : g 0 / g 0 - 1 = 0 := by simp [div_self hg0.ne']
  have hcomp : AnalyticAt ℝ (fun u : ℝ => (g 0) ^ a * (1 + (g u / g 0 - 1)) ^ a) 0 :=
    analyticAt_const.mul (hbase.comp_of_eq hinner h0)
  refine hcomp.congr ?_
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < g u := hg.continuousAt.eventually (lt_mem_nhds hg0)
  filter_upwards [hpos] with u hu
  have h1 : 1 + (g u / g 0 - 1) = g u / g 0 := by ring
  rw [h1, ← Real.mul_rpow hg0.le (div_pos hu hg0).le, mul_div_cancel₀ _ hg0.ne']

private structure LocalNormalForm (γ : ℝ → ℂ) (t₀ σ : ℝ) where
  k : ℕ
  hk : 1 ≤ k
  ω : ℂ
  hω : ‖ω‖ = 1
  ψ : ℝ → ℝ
  φ : ℝ → ℝ
  Y : ℝ → ℝ
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  η : ℝ
  hη : 0 < η
  hψ_an : AnalyticAt ℝ ψ 0
  hφ_an : AnalyticAt ℝ φ 0
  hY_an : AnalyticAt ℝ Y 0
  hψ0 : ψ 0 = 0
  hφ0 : φ 0 = 0
  hψ_mono : StrictMonoOn ψ (Ioo (-δ₀) δ₀)
  hφ_mono : StrictMonoOn φ (Ioo (-η) η)
  hψ_cont : ContinuousOn ψ (Ioo (-δ₀) δ₀)
  hφ_cont : ContinuousOn φ (Ioo (-η) η)
  hφψ : ∀ u ∈ Ioo (-δ₀) δ₀, φ (ψ u) = u
  hφ_maps : ∀ v ∈ Ioo (-η) η, φ v ∈ Ioo (-δ₀) δ₀
  hψφ : ∀ v ∈ Ioo (-η) η, ψ (φ v) = v
  hre : ∀ v ∈ Ioo (-η) η, (ω⁻¹ * (γ (t₀ + σ * φ v) - γ t₀)).re = v ^ k
  him : ∀ v ∈ Ioo (-η) η, (ω⁻¹ * (γ (t₀ + σ * φ v) - γ t₀)).im = Y v
  htendsto : Tendsto (fun u => (γ (t₀ + σ * u) - γ t₀) / (‖γ (t₀ + σ * u) - γ t₀‖ : ℂ))
    (𝓝[>] 0) (𝓝 ω)

private lemma exists_localNormalForm {γ : ℝ → ℂ} {t₀ σ : ℝ}
    (hγ : AnalyticAt ℝ γ t₀)
    (hnc : ¬ ∀ᶠ t in 𝓝 t₀, γ t = γ t₀)
    (hσ : σ = 1 ∨ σ = -1) :
    Nonempty (LocalNormalForm γ t₀ σ) := by
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let f : ℝ → ℂ := fun u => γ (t₀ + σ * u) - γ t₀
  have hlin : AnalyticAt ℝ (fun u : ℝ => t₀ + σ * u) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hf : AnalyticAt ℝ f 0 := (hγ.comp_of_eq hlin (by simp)).sub analyticAt_const
  have hf0 : f 0 = 0 := by simp [f]
  have hfnz : ¬ ∀ᶠ u in 𝓝 (0 : ℝ), f u = 0 := by
    intro hev
    apply hnc
    have hcont : ContinuousAt (fun t : ℝ => σ * (t - t₀)) t₀ := by fun_prop
    have h0 : σ * (t₀ - t₀) = 0 := by ring
    have hev' : ∀ᶠ t in 𝓝 t₀, f (σ * (t - t₀)) = 0 := hcont.tendsto.eventually (by rwa [h0])
    filter_upwards [hev'] with t ht
    have harg : t₀ + σ * (σ * (t - t₀)) = t := by
      calc t₀ + σ * (σ * (t - t₀)) = t₀ + (σ * σ) * (t - t₀) := by ring
      _ = t₀ + 1 * (t - t₀) := by rw [hσ_sq]
      _ = t := by ring
    simp only [f, harg, sub_eq_zero] at ht
    exact ht
  obtain ⟨k, g, hg_an, hg0, hg_eq⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hfnz
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    have h0eq : f 0 = (0 - 0 : ℝ) ^ k • g 0 := hg_eq.self_of_nhds
    simp [hf0, hk'] at h0eq
    exact hg0 h0eq.symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℂ := g 0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hg0
  let ω : ℂ := c / (‖c‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    simp [ω, Complex.norm_real, div_self hc_pos.ne']
  have hωc : ω⁻¹ * c = (‖c‖ : ℂ) := by
    simp only [ω, inv_div]
    exact div_mul_cancel₀ _ hg0
  let gR : ℝ → ℝ := fun u => (ω⁻¹ * g u).re
  have hgR_an : AnalyticAt ℝ gR 0 := analyticAt_re (analyticAt_const.mul hg_an)
  have hgR0 : gR 0 = ‖c‖ := by
    change (ω⁻¹ * c).re = ‖c‖
    rw [hωc]
    exact Complex.ofReal_re ‖c‖
  have hgR0_pos : 0 < gR 0 := by rwa [hgR0]
  let h : ℝ → ℝ := fun u => (gR u) ^ ((k : ℝ)⁻¹)
  have hh_an : AnalyticAt ℝ h 0 := analyticAt_rpow_of_pos hgR_an hgR0_pos (k : ℝ)⁻¹
  have hh0_pos : 0 < h 0 := Real.rpow_pos_of_pos hgR0_pos _
  let ψ : ℝ → ℝ := fun u => u * h u
  have hψ_an : AnalyticAt ℝ ψ 0 := analyticAt_id.mul hh_an
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_hd : HasDerivAt ψ (h 0) 0 := by
    have hmul : HasDerivAt (fun u : ℝ => u * h u) (1 * h 0 + 0 * deriv h 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul hh_an.differentiableAt.hasDerivAt
    simpa [ψ] using hmul
  have hψ'_eq : deriv ψ 0 = h 0 := hψ_hd.deriv
  have hψ'_ne : deriv ψ 0 ≠ 0 := by rw [hψ'_eq]; exact hh0_pos.ne'
  let φ : ℝ → ℝ := hψ_an.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'_ne
  have hφ_an : AnalyticAt ℝ φ 0 := by
    simpa [hψ0] using hψ_an.analyticAt_localInverse hψ'_ne
  have hφ0 : φ 0 = 0 := by
    have := HasStrictFDerivAt.localInverse_apply_image (hf := hψ_an.hasStrictDerivAt)
      (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv ψ 0) hψ'_ne))
    simpa [φ, hψ0] using this
  have hφ_hd : HasStrictDerivAt φ (deriv ψ 0)⁻¹ 0 := by
    simpa [hψ0] using hψ_an.hasStrictDerivAt.to_localInverse hψ'_ne
  have hφ'_pos : 0 < deriv φ 0 := by
    rw [hφ_hd.hasDerivAt.deriv, hψ'_eq]
    exact inv_pos.mpr hh0_pos
  have hφψ_ev : ∀ᶠ u in 𝓝 (0 : ℝ), φ (ψ u) = u :=
    hψ_an.hasStrictDerivAt.eventually_left_inverse hψ'_ne
  have hψφ_ev : ∀ᶠ v in 𝓝 (0 : ℝ), ψ (φ v) = v := by
    simpa [hψ0] using hψ_an.hasStrictDerivAt.eventually_right_inverse hψ'_ne
  have hψ_diff_ev : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ u :=
    hψ_an.eventually_analyticAt.mono fun _ hu => hu.differentiableAt
  have hψ'_pos_ev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < deriv ψ u :=
    hψ_an.deriv.continuousAt.eventually (lt_mem_nhds (by rwa [hψ'_eq]))
  have hgR_pos_ev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < gR u :=
    hgR_an.continuousAt.eventually (lt_mem_nhds hgR0_pos)
  have hall_u : ∀ᶠ u in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ ψ u ∧ 0 < deriv ψ u ∧ φ (ψ u) = u ∧ 0 < gR u ∧ f u = u ^ k • g u := by
    filter_upwards [hψ_diff_ev, hψ'_pos_ev, hφψ_ev, hgR_pos_ev, hg_eq] with u h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, by simpa using h5⟩
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.eventually_nhds_iff.mp hall_u
  have hδ₀_ioo : ∀ u ∈ Ioo (-δ₀) δ₀,
      DifferentiableAt ℝ ψ u ∧ 0 < deriv ψ u ∧ φ (ψ u) = u ∧ 0 < gR u ∧ f u = u ^ k • g u := by
    intro u hu
    apply hδ₀_prop
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hu
  have hψ_mono : StrictMonoOn ψ (Ioo (-δ₀) δ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₀) δ₀) ?_ ?_
    · exact fun u hu => (hδ₀_ioo u hu).1.continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      exact (hδ₀_ioo u hu).2.1
  have hψ_cont : ContinuousOn ψ (Ioo (-δ₀) δ₀) :=
    fun u hu => (hδ₀_ioo u hu).1.continuousAt.continuousWithinAt
  have hφ_diff_ev : ∀ᶠ v in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ v :=
    hφ_an.eventually_analyticAt.mono fun _ hv => hv.differentiableAt
  have hφ'_pos_ev : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < deriv φ v :=
    hφ_an.deriv.continuousAt.eventually (lt_mem_nhds hφ'_pos)
  have hφ_maps_ev : ∀ᶠ v in 𝓝 (0 : ℝ), φ v ∈ Ioo (-δ₀) δ₀ := by
    have h0mem : φ 0 ∈ Ioo (-δ₀) δ₀ := by rw [hφ0]; exact ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
    exact hφ_an.continuousAt.eventually (isOpen_Ioo.mem_nhds h0mem)
  have hall_v : ∀ᶠ v in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ φ v ∧ 0 < deriv φ v ∧ φ v ∈ Ioo (-δ₀) δ₀ ∧ ψ (φ v) = v := by
    filter_upwards [hφ_diff_ev, hφ'_pos_ev, hφ_maps_ev, hψφ_ev] with v h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨η, hη, hη_prop⟩ := Metric.eventually_nhds_iff.mp hall_v
  have hη_ioo : ∀ v ∈ Ioo (-η) η,
      DifferentiableAt ℝ φ v ∧ 0 < deriv φ v ∧ φ v ∈ Ioo (-δ₀) δ₀ ∧ ψ (φ v) = v := by
    intro v hv
    apply hη_prop
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hv
  have hφ_mono : StrictMonoOn φ (Ioo (-η) η) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-η) η) ?_ ?_
    · exact fun v hv => (hη_ioo v hv).1.continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ioo] at hv
      exact (hη_ioo v hv).2.1
  have hφ_cont : ContinuousOn φ (Ioo (-η) η) :=
    fun v hv => (hη_ioo v hv).1.continuousAt.continuousWithinAt
  let Y : ℝ → ℝ := fun v => (ω⁻¹ * f (φ v)).im
  have hY_an : AnalyticAt ℝ Y 0 :=
    analyticAt_im (analyticAt_const.mul (hf.comp_of_eq hφ_an hφ0))
  have hre : ∀ v ∈ Ioo (-η) η, (ω⁻¹ * (γ (t₀ + σ * φ v) - γ t₀)).re = v ^ k := by
    intro v hv
    have hv' := hη_ioo v hv
    have hu' := hδ₀_ioo (φ v) hv'.2.2.1
    change (ω⁻¹ * f (φ v)).re = v ^ k
    rw [hu'.2.2.2.2]
    have hsmul : ω⁻¹ * ((φ v) ^ k • g (φ v)) = ((φ v) ^ k : ℝ) • (ω⁻¹ * g (φ v)) := by
      simp [Algebra.smul_def, mul_left_comm]
    rw [hsmul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hpow : v ^ k = (φ v) ^ k * gR (φ v) := by
      calc v ^ k = (ψ (φ v)) ^ k := by rw [hv'.2.2.2]
      _ = (φ v * (gR (φ v)) ^ ((k : ℝ)⁻¹)) ^ k := rfl
      _ = (φ v) ^ k * ((gR (φ v)) ^ ((k : ℝ)⁻¹)) ^ k := mul_pow _ _ _
      _ = (φ v) ^ k * (gR (φ v)) ^ (((k : ℝ)⁻¹) * (k : ℝ)) := by
            rw [← Real.rpow_natCast ((gR (φ v)) ^ ((k : ℝ)⁻¹)) k, ← Real.rpow_mul hu'.2.2.2.1.le]
      _ = (φ v) ^ k * gR (φ v) := by rw [inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    exact hpow.symm
  have htendsto : Tendsto (fun u => (γ (t₀ + σ * u) - γ t₀) / (‖γ (t₀ + σ * u) - γ t₀‖ : ℂ))
      (𝓝[>] 0) (𝓝 ω) := by
    have hg_tend : Tendsto (fun u => g u / (‖g u‖ : ℂ)) (𝓝[>] 0) (𝓝 ω) := by
      have h1 : Tendsto g (𝓝[>] 0) (𝓝 c) :=
        hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u => (‖g u‖ : ℂ)) (𝓝[>] 0) (𝓝 (‖c‖ : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp h1)
      exact h1.div h2 (by exact_mod_cast hc_pos.ne')
    refine hg_tend.congr' ?_
    have hmem : Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀
    filter_upwards [hmem] with u hu
    have hu' := hδ₀_ioo u ⟨by linarith [hu.1], hu.2⟩
    have hupos : 0 < u ^ k := pow_pos hu.1 k
    have hfu : γ (t₀ + σ * u) - γ t₀ = ((u ^ k : ℝ) : ℂ) * g u := by
      simpa [f, Complex.real_smul] using hu'.2.2.2.2
    have hnorm : ‖γ (t₀ + σ * u) - γ t₀‖ = u ^ k * ‖g u‖ := by
      rw [hfu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hupos.le]
    rw [hnorm, hfu, Complex.ofReal_mul]
    have hupos_c : ((u ^ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hupos.ne'
    rw [mul_div_mul_left _ _ hupos_c]
  exact ⟨⟨k, hk, ω, hω_norm, ψ, φ, Y, δ₀, hδ₀, η, hη, hψ_an, hφ_an, hY_an,
    hψ0, hφ0, hψ_mono, hφ_mono, hψ_cont, hφ_cont,
    fun u hu => (hδ₀_ioo u hu).2.2.1,
    fun v hv => (hη_ioo v hv).2.2.1,
    fun v hv => (hη_ioo v hv).2.2.2,
    hre, fun _ _ => rfl, htendsto⟩⟩

private lemma image_Ioo_of_strictMonoOn_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    f '' Ioo a b = Ioo (f a) (f b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
      hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩
  · rintro ⟨hy1, hy2⟩
    have hmem : y ∈ Icc (f a) (f b) := ⟨hy1.le, hy2.le⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le hcont hmem
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · exact lt_of_le_of_ne hx.1 fun hxa => by rw [← hxa] at hy1; exact lt_irrefl _ hy1
    · exact lt_of_le_of_ne hx.2 fun hxb => by rw [hxb] at hy2; exact lt_irrefl _ hy2

private lemma one_sided_injOn {γ : ℝ → ℂ} {t₀ σ : ℝ}
    (hγ : AnalyticAt ℝ γ t₀) (hnc : ¬ ∀ᶠ t in 𝓝 t₀, γ t = γ t₀) (hσ : σ = 1 ∨ σ = -1) :
    ∃ δ > 0, InjOn (fun u => γ (t₀ + σ * u)) (Ioo 0 δ) := by
  obtain ⟨nf⟩ := exists_localNormalForm hγ hnc hσ
  have hη' : 0 < nf.η / 2 := half_pos nf.hη
  have hsub : Icc 0 (nf.η / 2) ⊆ Ioo (-nf.η) nf.η :=
    fun v hv => ⟨by linarith [hv.1, nf.hη], by linarith [hv.2, nf.hη]⟩
  have hδ : 0 < nf.φ (nf.η / 2) := by
    rw [← nf.hφ0]
    exact nf.hφ_mono (hsub (left_mem_Icc.mpr hη'.le)) (hsub (right_mem_Icc.mpr hη'.le)) hη'
  refine ⟨nf.φ (nf.η / 2), hδ, fun u₁ hu₁ u₂ hu₂ heq => ?_⟩
  have himg : nf.φ '' Ioo 0 (nf.η / 2) = Ioo 0 (nf.φ (nf.η / 2)) := by
    simpa [nf.hφ0] using image_Ioo_of_strictMonoOn_continuousOn hη' (nf.hφ_cont.mono hsub) (nf.hφ_mono.mono hsub)
  obtain ⟨v₁, hv₁, rfl⟩ := himg ▸ hu₁
  obtain ⟨v₂, hv₂, rfl⟩ := himg ▸ hu₂
  dsimp only at heq
  have hv₁' : v₁ ∈ Ioo (-nf.η) nf.η := hsub (Ioo_subset_Icc_self hv₁)
  have hv₂' : v₂ ∈ Ioo (-nf.η) nf.η := hsub (Ioo_subset_Icc_self hv₂)
  have hpow : v₁ ^ nf.k = v₂ ^ nf.k := by
    rw [← nf.hre v₁ hv₁', ← nf.hre v₂ hv₂', heq]
  have hk0 : nf.k ≠ 0 := by have := nf.hk; omega
  rw [(pow_left_inj₀ hv₁.1.le hv₂.1.le hk0).mp hpow]

private def HalfBranchIntersects (γ : ℝ → ℂ) (t₁ σ₁ t₂ σ₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ u ∈ Ioo (0 : ℝ) ε, ∃ v ∈ Ioo (0 : ℝ) ε, γ (t₁ + σ₁ * u) = γ (t₂ + σ₂ * v)

private lemma halfBranch_coincidence_and_pairing {γ : ℝ → ℂ} {t₁ σ₁ t₂ σ₂ : ℝ}
    (hγ₁ : AnalyticAt ℝ γ t₁) (hnc₁ : ¬ ∀ᶠ t in 𝓝 t₁, γ t = γ t₁) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (hγ₂ : AnalyticAt ℝ γ t₂) (hnc₂ : ¬ ∀ᶠ t in 𝓝 t₂, γ t = γ t₂) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (heq₀ : γ t₁ = γ t₂)
    (hint : HalfBranchIntersects γ t₁ σ₁ t₂ σ₂) :
    (∃ δ₁ > 0, ∃ δ₂ > 0, ∃ τ : ℝ → ℝ,
      InjOn (fun u => γ (t₁ + σ₁ * u)) (Ioo 0 δ₁) ∧
      InjOn (fun v => γ (t₂ + σ₂ * v)) (Ioo 0 δ₂) ∧
      ContinuousOn τ (Ioo 0 δ₁) ∧
      StrictMonoOn τ (Ioo 0 δ₁) ∧
      τ '' Ioo 0 δ₁ = Ioo 0 δ₂ ∧
      ∀ u ∈ Ioo 0 δ₁, γ (t₁ + σ₁ * u) = γ (t₂ + σ₂ * τ u)) ∧
    (HalfBranchIntersects γ t₁ (-σ₁) t₁ σ₁ ∨
     HalfBranchIntersects γ t₂ (-σ₂) t₂ σ₂ ∨
     HalfBranchIntersects γ t₁ (-σ₁) t₂ (-σ₂)) := by
  obtain ⟨nf₁⟩ := exists_localNormalForm hγ₁ hnc₁ hσ₁
  obtain ⟨nf₂⟩ := exists_localNormalForm hγ₂ hnc₂ hσ₂
  have hseq : ∀ n : ℕ, ∃ u ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      ∃ v ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), γ (t₁ + σ₁ * u) = γ (t₂ + σ₂ * v) :=
    fun n => hint (1 / ((n : ℝ) + 1)) (by positivity)
  choose u_seq hu_mem v_seq hv_mem huv_eq using hseq
  have hu_tend : Tendsto u_seq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hu_mem n).1⟩
    refine squeeze_zero (fun n => (hu_mem n).1.le) (fun n => (hu_mem n).2.le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hv_tend : Tendsto v_seq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hv_mem n).1⟩
    refine squeeze_zero (fun n => (hv_mem n).1.le) (fun n => (hv_mem n).2.le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hω_eq : nf₁.ω = nf₂.ω := by
    have h1 := nf₁.htendsto.comp hu_tend
    have h2 := nf₂.htendsto.comp hv_tend
    have h1' : Tendsto ((fun u => (γ (t₂ + σ₂ * u) - γ t₂) / (‖γ (t₂ + σ₂ * u) - γ t₂‖ : ℂ)) ∘ v_seq)
        atTop (𝓝 nf₁.ω) := h1.congr fun n => by simp [huv_eq n, heq₀]
    exact tendsto_nhds_unique h1' h2
  have hω₁_ne : nf₁.ω ≠ 0 := by
    intro h0; have := nf₁.hω; rw [h0, norm_zero] at this; norm_num at this
  let d := Nat.gcd nf₁.k nf₂.k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left nf₂.k (by have := nf₁.hk; omega)
  let a := nf₁.k / d
  let b := nf₂.k / d
  have hda : d * a = nf₁.k := Nat.mul_div_cancel' (Nat.gcd_dvd_left nf₁.k nf₂.k)
  have hdb : d * b = nf₂.k := Nat.mul_div_cancel' (Nat.gcd_dvd_right nf₁.k nf₂.k)
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with ha0 | h
    · rw [ha0, mul_zero] at hda; have := nf₁.hk; omega
    · exact h
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb0 | h
    · rw [hb0, mul_zero] at hdb; have := nf₂.hk; omega
    · exact h
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hY_ev : ∀ᶠ r in 𝓝 (0 : ℝ), nf₁.Y (r ^ b) = nf₂.Y (r ^ a) := by
    have hY₁_an : AnalyticAt ℝ (fun r : ℝ => nf₁.Y (r ^ b)) 0 :=
      nf₁.hY_an.comp_of_eq (analyticAt_id.pow b) (zero_pow hb_pos.ne')
    have hY₂_an : AnalyticAt ℝ (fun r : ℝ => nf₂.Y (r ^ a)) 0 :=
      nf₂.hY_an.comp_of_eq (analyticAt_id.pow a) (zero_pow ha_pos.ne')
    rw [← AnalyticAt.frequently_eq_iff_eventually_eq hY₁_an hY₂_an]
    have hψ₁_tend : Tendsto (fun n => nf₁.ψ (u_seq n)) atTop (𝓝 0) := by
      have := nf₁.hψ_an.continuousAt.tendsto.comp (hu_tend.mono_right nhdsWithin_le_nhds)
      simpa [Function.comp_def, nf₁.hψ0] using this
    have hψ₂_tend : Tendsto (fun n => nf₂.ψ (v_seq n)) atTop (𝓝 0) := by
      have := nf₂.hψ_an.continuousAt.tendsto.comp (hv_tend.mono_right nhdsWithin_le_nhds)
      simpa [Function.comp_def, nf₂.hψ0] using this
    let r_seq : ℕ → ℝ := fun n => (nf₁.ψ (u_seq n)) ^ ((b : ℝ)⁻¹)
    have hr_tend : Tendsto r_seq atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ ((b : ℝ)⁻¹) = 0 := Real.zero_rpow (inv_ne_zero hb_rpos.ne')
      rw [← h0]
      exact (Real.continuousAt_rpow_const 0 ((b : ℝ)⁻¹) (Or.inr (inv_pos.mpr hb_rpos).le)).tendsto.comp hψ₁_tend
    have hr_ev_prop : ∀ᶠ n in atTop,
        r_seq n ≠ 0 ∧ nf₁.Y ((r_seq n) ^ b) = nf₂.Y ((r_seq n) ^ a) := by
      have h1 : ∀ᶠ n in atTop, u_seq n ∈ Ioo (0 : ℝ) nf₁.δ₀ :=
        hu_tend (Ioo_mem_nhdsGT nf₁.hδ₀)
      have h2 : ∀ᶠ n in atTop, v_seq n ∈ Ioo (0 : ℝ) nf₂.δ₀ :=
        hv_tend (Ioo_mem_nhdsGT nf₂.hδ₀)
      have h3 : ∀ᶠ n in atTop, nf₁.ψ (u_seq n) ∈ Ioo (-nf₁.η) nf₁.η :=
        hψ₁_tend (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr nf₁.hη, nf₁.hη⟩)
      have h4 : ∀ᶠ n in atTop, nf₂.ψ (v_seq n) ∈ Ioo (-nf₂.η) nf₂.η :=
        hψ₂_tend (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr nf₂.hη, nf₂.hη⟩)
      filter_upwards [h1, h2, h3, h4] with n hu1 hv1 hψ1 hψ2
      have hψ1_pos : 0 < nf₁.ψ (u_seq n) := by
        rw [← nf₁.hψ0]
        exact nf₁.hψ_mono ⟨neg_lt_zero.mpr nf₁.hδ₀, nf₁.hδ₀⟩ ⟨by linarith [hu1.1, nf₁.hδ₀], hu1.2⟩ hu1.1
      have hψ2_pos : 0 < nf₂.ψ (v_seq n) := by
        rw [← nf₂.hψ0]
        exact nf₂.hψ_mono ⟨neg_lt_zero.mpr nf₂.hδ₀, nf₂.hδ₀⟩ ⟨by linarith [hv1.1, nf₂.hδ₀], hv1.2⟩ hv1.1
      have hr_pos : 0 < r_seq n := Real.rpow_pos_of_pos hψ1_pos _
      have hr_b : (r_seq n) ^ b = nf₁.ψ (u_seq n) := by
        dsimp only [r_seq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hψ1_pos.le, inv_mul_cancel₀ hb_rpos.ne', Real.rpow_one]
      have hφψ1 : nf₁.φ (nf₁.ψ (u_seq n)) = u_seq n :=
        nf₁.hφψ (u_seq n) ⟨by linarith [hu1.1, nf₁.hδ₀], hu1.2⟩
      have hφψ2 : nf₂.φ (nf₂.ψ (v_seq n)) = v_seq n :=
        nf₂.hφψ (v_seq n) ⟨by linarith [hv1.1, nf₂.hδ₀], hv1.2⟩
      have hre_eq : (nf₁.ψ (u_seq n)) ^ nf₁.k = (nf₂.ψ (v_seq n)) ^ nf₂.k := by
        rw [← nf₁.hre _ hψ1, ← nf₂.hre _ hψ2, hφψ1, hφψ2, huv_eq n, heq₀, hω_eq]
      have hr_a : (r_seq n) ^ a = nf₂.ψ (v_seq n) := by
        have hpow_eq : ((r_seq n) ^ a) ^ nf₂.k = (nf₂.ψ (v_seq n)) ^ nf₂.k := by
          calc ((r_seq n) ^ a) ^ nf₂.k = (r_seq n) ^ (a * nf₂.k) := by rw [← pow_mul]
          _ = (r_seq n) ^ (b * nf₁.k) := by
            congr 1
            have : a * (d * b) = b * (d * a) := by ring
            rwa [hdb, hda] at this
          _ = ((r_seq n) ^ b) ^ nf₁.k := by rw [pow_mul]
          _ = (nf₁.ψ (u_seq n)) ^ nf₁.k := by rw [hr_b]
          _ = (nf₂.ψ (v_seq n)) ^ nf₂.k := hre_eq
        exact (pow_left_inj₀ (pow_nonneg hr_pos.le a) hψ2_pos.le (by have := nf₂.hk; omega)).mp hpow_eq
      refine ⟨hr_pos.ne', ?_⟩
      rw [hr_b, hr_a, ← nf₁.him _ hψ1, ← nf₂.him _ hψ2, hφψ1, hφψ2, huv_eq n, heq₀, hω_eq]
    have hr_tendNE : Tendsto r_seq atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hr_tend, hr_ev_prop.mono fun _ h => h.1⟩
    rw [Filter.frequently_iff]
    intro U hU
    have hUev : ∀ᶠ n in atTop, r_seq n ∈ U := hr_tendNE hU
    obtain ⟨n, hnU, _, hnY⟩ := (hUev.and hr_ev_prop).exists
    exact ⟨r_seq n, hnU, hnY⟩
  obtain ⟨R₀, hR₀, hR₀_eq⟩ := Metric.eventually_nhds_iff.mp hY_ev
  have hR_exists : ∃ R > 0, R < R₀ ∧ R ^ b < nf₁.η / 2 ∧ R ^ a < nf₂.η / 2 := by
    have h1 : Tendsto (fun r : ℝ => r ^ b) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow hb_pos.ne'] using (continuous_pow b).tendsto (0 : ℝ)
    have h2 : Tendsto (fun r : ℝ => r ^ a) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow ha_pos.ne'] using (continuous_pow a).tendsto (0 : ℝ)
    have hev1 : ∀ᶠ r in 𝓝 (0 : ℝ), r ^ b < nf₁.η / 2 := h1 (gt_mem_nhds (half_pos nf₁.hη))
    have hev2 : ∀ᶠ r in 𝓝 (0 : ℝ), r ^ a < nf₂.η / 2 := h2 (gt_mem_nhds (half_pos nf₂.hη))
    obtain ⟨R₁, hR₁, hR₁_prop⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
    let R := min (R₀ / 2) (R₁ / 2)
    have hR : 0 < R := lt_min (half_pos hR₀) (half_pos hR₁)
    have hR_lt1 : dist R 0 < R₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hR]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR₁)
    exact ⟨R, hR, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀), (hR₁_prop hR_lt1).1, (hR₁_prop hR_lt1).2⟩
  obtain ⟨R, hR, hR_lt, hRb_lt, hRa_lt⟩ := hR_exists
  have hY_ioo : ∀ r ∈ Ioo (-R) R, nf₁.Y (r ^ b) = nf₂.Y (r ^ a) := by
    intro r hr
    apply hR₀_eq
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hr.1, hR_lt], by linarith [hr.2, hR_lt]⟩
  have hsub₁ : Icc (-R ^ b) (R ^ b) ⊆ Ioo (-nf₁.η) nf₁.η := fun v hv =>
    ⟨by linarith [hv.1, hRb_lt, nf₁.hη], by linarith [hv.2, hRb_lt, nf₁.hη]⟩
  have hsub₂ : Icc (-R ^ a) (R ^ a) ⊆ Ioo (-nf₂.η) nf₂.η := fun v hv =>
    ⟨by linarith [hv.1, hRa_lt, nf₂.hη], by linarith [hv.2, hRa_lt, nf₂.hη]⟩
  have hsub₁_pos : Icc 0 (R ^ b) ⊆ Ioo (-nf₁.η) nf₁.η :=
    Subset.trans (Icc_subset_Icc_left (by linarith [pow_pos hR b])) hsub₁
  have hsub₂_pos : Icc 0 (R ^ a) ⊆ Ioo (-nf₂.η) nf₂.η :=
    Subset.trans (Icc_subset_Icc_left (by linarith [pow_pos hR a])) hsub₂
  let δ₁ := nf₁.φ (R ^ b)
  let δ₂ := nf₂.φ (R ^ a)
  have hδ₁ : 0 < δ₁ := by
    rw [← nf₁.hφ0]
    exact nf₁.hφ_mono (hsub₁_pos (left_mem_Icc.mpr (pow_pos hR b).le))
      (hsub₁_pos (right_mem_Icc.mpr (pow_pos hR b).le)) (pow_pos hR b)
  have hδ₂ : 0 < δ₂ := by
    rw [← nf₂.hφ0]
    exact nf₂.hφ_mono (hsub₂_pos (left_mem_Icc.mpr (pow_pos hR a).le))
      (hsub₂_pos (right_mem_Icc.mpr (pow_pos hR a).le)) (pow_pos hR a)
  have himg₁ : nf₁.φ '' Ioo 0 (R ^ b) = Ioo 0 δ₁ := by
    simpa [nf₁.hφ0, δ₁] using image_Ioo_of_strictMonoOn_continuousOn (pow_pos hR b)
      (nf₁.hφ_cont.mono hsub₁_pos) (nf₁.hφ_mono.mono hsub₁_pos)
  have himg₂ : nf₂.φ '' Ioo 0 (R ^ a) = Ioo 0 δ₂ := by
    simpa [nf₂.hφ0, δ₂] using image_Ioo_of_strictMonoOn_continuousOn (pow_pos hR a)
      (nf₂.hφ_cont.mono hsub₂_pos) (nf₂.hφ_mono.mono hsub₂_pos)
  have hδ₁_sub : Ioo 0 δ₁ ⊆ Ioo (-nf₁.δ₀) nf₁.δ₀ := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := himg₁ ▸ hu
    exact nf₁.hφ_maps v (hsub₁_pos (Ioo_subset_Icc_self hv))
  let τ : ℝ → ℝ := fun u => nf₂.φ ((nf₁.ψ u) ^ ((a : ℝ) / (b : ℝ)))
  have hψ₁_maps : ∀ u ∈ Ioo 0 δ₁, nf₁.ψ u ∈ Ioo 0 (R ^ b) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := himg₁ ▸ hu
    rwa [nf₁.hψφ v (hsub₁_pos (Ioo_subset_Icc_self hv))]
  have hpow_maps : ∀ x ∈ Ioo 0 (R ^ b), x ^ ((a : ℝ) / (b : ℝ)) ∈ Ioo 0 (R ^ a) := by
    intro x hx
    have hpos : 0 < (a : ℝ) / (b : ℝ) := div_pos ha_rpos hb_rpos
    refine ⟨Real.rpow_pos_of_pos hx.1 _, ?_⟩
    calc x ^ ((a : ℝ) / (b : ℝ)) < (R ^ b) ^ ((a : ℝ) / (b : ℝ)) :=
          Real.rpow_lt_rpow hx.1.le hx.2 hpos
      _ = R ^ a := by
          rw [← Real.rpow_natCast R b, ← Real.rpow_mul hR.le,
            mul_div_cancel₀ _ hb_rpos.ne', Real.rpow_natCast]
  have hpartA : ∃ δ₁ > 0, ∃ δ₂ > 0, ∃ τ : ℝ → ℝ,
      InjOn (fun u => γ (t₁ + σ₁ * u)) (Ioo 0 δ₁) ∧
      InjOn (fun v => γ (t₂ + σ₂ * v)) (Ioo 0 δ₂) ∧
      ContinuousOn τ (Ioo 0 δ₁) ∧
      StrictMonoOn τ (Ioo 0 δ₁) ∧
      τ '' Ioo 0 δ₁ = Ioo 0 δ₂ ∧
      ∀ u ∈ Ioo 0 δ₁, γ (t₁ + σ₁ * u) = γ (t₂ + σ₂ * τ u) := by
    refine ⟨δ₁, hδ₁, δ₂, hδ₂, τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨v₁, hv₁, rfl⟩ := himg₁ ▸ hu₁
      obtain ⟨v₂, hv₂, rfl⟩ := himg₁ ▸ hu₂
      dsimp only at heq
      have hv₁' := hsub₁_pos (Ioo_subset_Icc_self hv₁)
      have hv₂' := hsub₁_pos (Ioo_subset_Icc_self hv₂)
      have hpow : v₁ ^ nf₁.k = v₂ ^ nf₁.k := by rw [← nf₁.hre v₁ hv₁', ← nf₁.hre v₂ hv₂', heq]
      rw [(pow_left_inj₀ hv₁.1.le hv₂.1.le (by have := nf₁.hk; omega)).mp hpow]
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨w₁, hw₁, rfl⟩ := himg₂ ▸ hv₁
      obtain ⟨w₂, hw₂, rfl⟩ := himg₂ ▸ hv₂
      dsimp only at heq
      have hw₁' := hsub₂_pos (Ioo_subset_Icc_self hw₁)
      have hw₂' := hsub₂_pos (Ioo_subset_Icc_self hw₂)
      have hpow : w₁ ^ nf₂.k = w₂ ^ nf₂.k := by rw [← nf₂.hre w₁ hw₁', ← nf₂.hre w₂ hw₂', heq]
      rw [(pow_left_inj₀ hw₁.1.le hw₂.1.le (by have := nf₂.hk; omega)).mp hpow]
    · have hc1 : ContinuousOn nf₁.ψ (Ioo 0 δ₁) := nf₁.hψ_cont.mono hδ₁_sub
      have hc2 : ContinuousOn (fun u => (nf₁.ψ u) ^ ((a : ℝ) / (b : ℝ))) (Ioo 0 δ₁) :=
        hc1.rpow_const fun u hu => Or.inl (hψ₁_maps u hu).1.ne'
      exact nf₂.hφ_cont.comp hc2 fun u hu =>
        hsub₂_pos (Ioo_subset_Icc_self (hpow_maps _ (hψ₁_maps u hu)))
    · intro u₁ hu₁ u₂ hu₂ hlt
      have h1 : nf₁.ψ u₁ < nf₁.ψ u₂ := nf₁.hψ_mono (hδ₁_sub hu₁) (hδ₁_sub hu₂) hlt
      have h2 : (nf₁.ψ u₁) ^ ((a : ℝ) / (b : ℝ)) < (nf₁.ψ u₂) ^ ((a : ℝ) / (b : ℝ)) :=
        Real.rpow_lt_rpow (hψ₁_maps u₁ hu₁).1.le h1 (div_pos ha_rpos hb_rpos)
      exact nf₂.hφ_mono (hsub₂_pos (Ioo_subset_Icc_self (hpow_maps _ (hψ₁_maps u₁ hu₁))))
        (hsub₂_pos (Ioo_subset_Icc_self (hpow_maps _ (hψ₁_maps u₂ hu₂)))) h2
    · ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact himg₂ ▸ ⟨_, hpow_maps _ (hψ₁_maps u hu), rfl⟩
      · intro hy
        obtain ⟨w, hw, rfl⟩ := himg₂ ▸ hy
        let r := w ^ ((a : ℝ)⁻¹)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hw.1 _
        have hr_lt : r < R := by
          have : r ^ a < R ^ a := by
            dsimp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hw.1.le, inv_mul_cancel₀ ha_rpos.ne', Real.rpow_one]
            exact hw.2
          exact lt_of_pow_lt_pow_left₀ a hR.le this
        have hrb_mem : r ^ b ∈ Ioo 0 (R ^ b) := ⟨pow_pos hr_pos b, pow_lt_pow_left₀ hr_lt hr_pos.le hb_pos.ne'⟩
        refine ⟨nf₁.φ (r ^ b), himg₁ ▸ ⟨r ^ b, hrb_mem, rfl⟩, ?_⟩
        dsimp only [τ]
        rw [nf₁.hψφ (r ^ b) (hsub₁_pos (Ioo_subset_Icc_self hrb_mem))]
        congr 1
        rw [← Real.rpow_natCast r b, ← Real.rpow_mul hr_pos.le,
          mul_div_cancel₀ _ hb_rpos.ne', Real.rpow_natCast]
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hw.1.le, inv_mul_cancel₀ ha_rpos.ne', Real.rpow_one]
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := himg₁ ▸ hu
      let r := v ^ ((b : ℝ)⁻¹)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hv.1 _
      have hr_lt : r < R := by
        have : r ^ b < R ^ b := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hv.1.le, inv_mul_cancel₀ hb_rpos.ne', Real.rpow_one]
          exact hv.2
        exact lt_of_pow_lt_pow_left₀ b hR.le this
      have hrb : r ^ b = v := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv.1.le, inv_mul_cancel₀ hb_rpos.ne', Real.rpow_one]
      have hra : r ^ a = (nf₁.ψ (nf₁.φ v)) ^ ((a : ℝ) / (b : ℝ)) := by
        rw [nf₁.hψφ v (hsub₁_pos (Ioo_subset_Icc_self hv))]
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv.1.le, div_eq_inv_mul, mul_comm ((b : ℝ)⁻¹)]
      have hra_mem : r ^ a ∈ Ioo 0 (R ^ a) := ⟨pow_pos hr_pos a, pow_lt_pow_left₀ hr_lt hr_pos.le ha_pos.ne'⟩
      have hre_eq : (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ v) - γ t₁)).re =
          (nf₁.ω⁻¹ * (γ (t₂ + σ₂ * τ (nf₁.φ v)) - γ t₂)).re := by
        dsimp only [τ]
        rw [← hra, nf₁.hre v (hsub₁_pos (Ioo_subset_Icc_self hv)), hω_eq,
          nf₂.hre (r ^ a) (hsub₂_pos (Ioo_subset_Icc_self hra_mem)), ← hrb, ← pow_mul, ← pow_mul]
        congr 1
        have : b * (d * a) = a * (d * b) := by ring
        rwa [hda, hdb] at this
      have him_eq : (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ v) - γ t₁)).im =
          (nf₁.ω⁻¹ * (γ (t₂ + σ₂ * τ (nf₁.φ v)) - γ t₂)).im := by
        dsimp only [τ]
        rw [← hra, nf₁.him v (hsub₁_pos (Ioo_subset_Icc_self hv)), hω_eq,
          nf₂.him (r ^ a) (hsub₂_pos (Ioo_subset_Icc_self hra_mem)), ← hrb]
        exact hY_ioo r ⟨by linarith [hr_pos, hR], hr_lt⟩
      have hceq : nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ v) - γ t₁) =
          nf₁.ω⁻¹ * (γ (t₂ + σ₂ * τ (nf₁.φ v)) - γ t₂) := Complex.ext hre_eq him_eq
      have hsub_eq := mul_left_cancel₀ (inv_ne_zero hω₁_ne) hceq
      rw [heq₀] at hsub_eq
      exact sub_left_inj.mp hsub_eq
  have hpartB : HalfBranchIntersects γ t₁ (-σ₁) t₁ σ₁ ∨
      HalfBranchIntersects γ t₂ (-σ₂) t₂ σ₂ ∨
      HalfBranchIntersects γ t₁ (-σ₁) t₂ (-σ₂) := by
    have hneg_φ₁ : ∀ v ∈ Ioo 0 (R ^ b), nf₁.φ (-v) < 0 := fun v hv => by
      rw [← nf₁.hφ0]
      exact nf₁.hφ_mono (hsub₁ ⟨by linarith [hv.2], by linarith [hv.1, pow_pos hR b]⟩)
        (hsub₁ ⟨by linarith [pow_pos hR b], (pow_pos hR b).le⟩) (neg_lt_zero.mpr hv.1)
    have hpos_φ₁ : ∀ v ∈ Ioo 0 (R ^ b), 0 < nf₁.φ v := fun v hv => by
      rw [← nf₁.hφ0]
      exact nf₁.hφ_mono (hsub₁ ⟨by linarith [pow_pos hR b], (pow_pos hR b).le⟩)
        (hsub₁ ⟨by linarith [hv.1, pow_pos hR b], hv.2.le⟩) hv.1
    have hneg_φ₂ : ∀ v ∈ Ioo 0 (R ^ a), nf₂.φ (-v) < 0 := fun v hv => by
      rw [← nf₂.hφ0]
      exact nf₂.hφ_mono (hsub₂ ⟨by linarith [hv.2], by linarith [hv.1, pow_pos hR a]⟩)
        (hsub₂ ⟨by linarith [pow_pos hR a], (pow_pos hR a).le⟩) (neg_lt_zero.mpr hv.1)
    have hpos_φ₂ : ∀ v ∈ Ioo 0 (R ^ a), 0 < nf₂.φ v := fun v hv => by
      rw [← nf₂.hφ0]
      exact nf₂.hφ_mono (hsub₂ ⟨by linarith [pow_pos hR a], (pow_pos hR a).le⟩)
        (hsub₂ ⟨by linarith [hv.1, pow_pos hR a], hv.2.le⟩) hv.1
    by_cases ha_ev : Even a
    · left
      have hb_odd : Odd b := by
        rcases Nat.even_or_odd b with hb_ev | hb_odd
        · exfalso
          have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_ev
          have h2b : 2 ∣ b := even_iff_two_dvd.mp hb_ev
          have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
          rw [hcop.gcd_eq_one] at h2g
          omega
        · exact hb_odd
      have hk1_ev : Even nf₁.k := by rw [← hda]; exact ha_ev.mul_left d
      intro ε hε
      have hc_neg : Tendsto (fun r : ℝ => -nf₁.φ (-(r ^ b))) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => -(r ^ b)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [zero_pow hb_pos.ne'] using ((continuous_pow b).tendsto (0 : ℝ)).neg
        have h2 := continuous_neg.continuousAt.tendsto.comp (nf₁.hφ_an.continuousAt.tendsto.comp h1)
        simpa [Function.comp_def, nf₁.hφ0] using h2
      have hc_pos : Tendsto (fun r : ℝ => nf₁.φ (r ^ b)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => r ^ b) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [zero_pow hb_pos.ne'] using (continuous_pow b).tendsto (0 : ℝ)
        have h2 := nf₁.hφ_an.continuousAt.tendsto.comp h1
        simpa [Function.comp_def, nf₁.hφ0] using h2
      have hev1 : ∀ᶠ r in 𝓝 (0 : ℝ), -nf₁.φ (-(r ^ b)) < ε := hc_neg (gt_mem_nhds hε)
      have hev2 : ∀ᶠ r in 𝓝 (0 : ℝ), nf₁.φ (r ^ b) < ε := hc_pos (gt_mem_nhds hε)
      obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
      let r := min (R / 2) (r₀ / 2)
      have hr : 0 < r := lt_min (half_pos hR) (half_pos hr₀)
      have hr_ltR : r < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
      have hr_dist : dist r 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
      have hrb_mem : r ^ b ∈ Ioo 0 (R ^ b) := ⟨pow_pos hr b, pow_lt_pow_left₀ hr_ltR hr.le hb_pos.ne'⟩
      refine ⟨-nf₁.φ (-(r ^ b)), ⟨neg_pos.mpr (hneg_φ₁ _ hrb_mem), (hr₀_prop hr_dist).1⟩,
        nf₁.φ (r ^ b), ⟨hpos_φ₁ _ hrb_mem, (hr₀_prop hr_dist).2⟩, ?_⟩
      have harg : t₁ + -σ₁ * -nf₁.φ (-(r ^ b)) = t₁ + σ₁ * nf₁.φ (-(r ^ b)) := by ring
      rw [harg]
      have hm1 : -(r ^ b) ∈ Ioo (-nf₁.η) nf₁.η :=
        hsub₁ ⟨by linarith [hrb_mem.2], by linarith [hrb_mem.1, pow_pos hR b]⟩
      have hm2 : r ^ b ∈ Ioo (-nf₁.η) nf₁.η := hsub₁_pos (Ioo_subset_Icc_self hrb_mem)
      have hre_eq : (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ (-(r ^ b))) - γ t₁)).re =
          (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ (r ^ b)) - γ t₁)).re := by
        rw [nf₁.hre _ hm1, nf₁.hre _ hm2, hk1_ev.neg_pow]
      have him_eq : (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ (-(r ^ b))) - γ t₁)).im =
          (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ (r ^ b)) - γ t₁)).im := by
        rw [nf₁.him _ hm1, nf₁.him _ hm2, ← hb_odd.neg_pow,
          hY_ioo (-r) ⟨by linarith [hr_ltR], by linarith [hr, hR]⟩, ha_ev.neg_pow,
          ← hY_ioo r ⟨by linarith [hr, hR], hr_ltR⟩]
      have hceq := Complex.ext hre_eq him_eq
      have hsub_eq := mul_left_cancel₀ (inv_ne_zero hω₁_ne) hceq
      exact sub_left_inj.mp hsub_eq
    · by_cases hb_ev : Even b
      · right; left
        have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_ev
        have hk2_ev : Even nf₂.k := by rw [← hdb]; exact hb_ev.mul_left d
        intro ε hε
        have hc_neg : Tendsto (fun r : ℝ => -nf₂.φ (-(r ^ a))) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ => -(r ^ a)) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa [zero_pow ha_pos.ne'] using ((continuous_pow a).tendsto (0 : ℝ)).neg
          have h2 := continuous_neg.continuousAt.tendsto.comp (nf₂.hφ_an.continuousAt.tendsto.comp h1)
          simpa [Function.comp_def, nf₂.hφ0] using h2
        have hc_pos : Tendsto (fun r : ℝ => nf₂.φ (r ^ a)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ => r ^ a) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa [zero_pow ha_pos.ne'] using (continuous_pow a).tendsto (0 : ℝ)
          have h2 := nf₂.hφ_an.continuousAt.tendsto.comp h1
          simpa [Function.comp_def, nf₂.hφ0] using h2
        have hev1 : ∀ᶠ r in 𝓝 (0 : ℝ), -nf₂.φ (-(r ^ a)) < ε := hc_neg (gt_mem_nhds hε)
        have hev2 : ∀ᶠ r in 𝓝 (0 : ℝ), nf₂.φ (r ^ a) < ε := hc_pos (gt_mem_nhds hε)
        obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
        let r := min (R / 2) (r₀ / 2)
        have hr : 0 < r := lt_min (half_pos hR) (half_pos hr₀)
        have hr_ltR : r < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
        have hr_dist : dist r 0 < r₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
        have hra_mem : r ^ a ∈ Ioo 0 (R ^ a) := ⟨pow_pos hr a, pow_lt_pow_left₀ hr_ltR hr.le ha_pos.ne'⟩
        refine ⟨-nf₂.φ (-(r ^ a)), ⟨neg_pos.mpr (hneg_φ₂ _ hra_mem), (hr₀_prop hr_dist).1⟩,
          nf₂.φ (r ^ a), ⟨hpos_φ₂ _ hra_mem, (hr₀_prop hr_dist).2⟩, ?_⟩
        have harg : t₂ + -σ₂ * -nf₂.φ (-(r ^ a)) = t₂ + σ₂ * nf₂.φ (-(r ^ a)) := by ring
        rw [harg]
        have hm1 : -(r ^ a) ∈ Ioo (-nf₂.η) nf₂.η :=
          hsub₂ ⟨by linarith [hra_mem.2], by linarith [hra_mem.1, pow_pos hR a]⟩
        have hm2 : r ^ a ∈ Ioo (-nf₂.η) nf₂.η := hsub₂_pos (Ioo_subset_Icc_self hra_mem)
        have hre_eq : (nf₂.ω⁻¹ * (γ (t₂ + σ₂ * nf₂.φ (-(r ^ a))) - γ t₂)).re =
            (nf₂.ω⁻¹ * (γ (t₂ + σ₂ * nf₂.φ (r ^ a)) - γ t₂)).re := by
          rw [nf₂.hre _ hm1, nf₂.hre _ hm2, hk2_ev.neg_pow]
        have him_eq : (nf₂.ω⁻¹ * (γ (t₂ + σ₂ * nf₂.φ (-(r ^ a))) - γ t₂)).im =
            (nf₂.ω⁻¹ * (γ (t₂ + σ₂ * nf₂.φ (r ^ a)) - γ t₂)).im := by
          rw [nf₂.him _ hm1, nf₂.him _ hm2, ← ha_odd.neg_pow,
            ← hY_ioo (-r) ⟨by linarith [hr_ltR], by linarith [hr, hR]⟩, hb_ev.neg_pow,
            hY_ioo r ⟨by linarith [hr, hR], hr_ltR⟩]
        have hceq := Complex.ext hre_eq him_eq
        have hω₂_ne : nf₂.ω ≠ 0 := hω_eq ▸ hω₁_ne
        have hsub_eq := mul_left_cancel₀ (inv_ne_zero hω₂_ne) hceq
        exact sub_left_inj.mp hsub_eq
      · right; right
        have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_ev
        have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_ev
        intro ε hε
        have hc1 : Tendsto (fun r : ℝ => -nf₁.φ (-(r ^ b))) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ => -(r ^ b)) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa [zero_pow hb_pos.ne'] using ((continuous_pow b).tendsto (0 : ℝ)).neg
          have h2 := continuous_neg.continuousAt.tendsto.comp (nf₁.hφ_an.continuousAt.tendsto.comp h1)
          simpa [Function.comp_def, nf₁.hφ0] using h2
        have hc2 : Tendsto (fun r : ℝ => -nf₂.φ (-(r ^ a))) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ => -(r ^ a)) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa [zero_pow ha_pos.ne'] using ((continuous_pow a).tendsto (0 : ℝ)).neg
          have h2 := continuous_neg.continuousAt.tendsto.comp (nf₂.hφ_an.continuousAt.tendsto.comp h1)
          simpa [Function.comp_def, nf₂.hφ0] using h2
        have hev1 : ∀ᶠ r in 𝓝 (0 : ℝ), -nf₁.φ (-(r ^ b)) < ε := hc1 (gt_mem_nhds hε)
        have hev2 : ∀ᶠ r in 𝓝 (0 : ℝ), -nf₂.φ (-(r ^ a)) < ε := hc2 (gt_mem_nhds hε)
        obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
        let r := min (R / 2) (r₀ / 2)
        have hr : 0 < r := lt_min (half_pos hR) (half_pos hr₀)
        have hr_ltR : r < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
        have hr_dist : dist r 0 < r₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
        have hrb_mem : r ^ b ∈ Ioo 0 (R ^ b) := ⟨pow_pos hr b, pow_lt_pow_left₀ hr_ltR hr.le hb_pos.ne'⟩
        have hra_mem : r ^ a ∈ Ioo 0 (R ^ a) := ⟨pow_pos hr a, pow_lt_pow_left₀ hr_ltR hr.le ha_pos.ne'⟩
        refine ⟨-nf₁.φ (-(r ^ b)), ⟨neg_pos.mpr (hneg_φ₁ _ hrb_mem), (hr₀_prop hr_dist).1⟩,
          -nf₂.φ (-(r ^ a)), ⟨neg_pos.mpr (hneg_φ₂ _ hra_mem), (hr₀_prop hr_dist).2⟩, ?_⟩
        have harg1 : t₁ + -σ₁ * -nf₁.φ (-(r ^ b)) = t₁ + σ₁ * nf₁.φ (-(r ^ b)) := by ring
        have harg2 : t₂ + -σ₂ * -nf₂.φ (-(r ^ a)) = t₂ + σ₂ * nf₂.φ (-(r ^ a)) := by ring
        rw [harg1, harg2]
        have hm1 : -(r ^ b) ∈ Ioo (-nf₁.η) nf₁.η :=
          hsub₁ ⟨by linarith [hrb_mem.2], by linarith [hrb_mem.1, pow_pos hR b]⟩
        have hm2 : -(r ^ a) ∈ Ioo (-nf₂.η) nf₂.η :=
          hsub₂ ⟨by linarith [hra_mem.2], by linarith [hra_mem.1, pow_pos hR a]⟩
        have hre_eq : (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ (-(r ^ b))) - γ t₁)).re =
            (nf₁.ω⁻¹ * (γ (t₂ + σ₂ * nf₂.φ (-(r ^ a))) - γ t₂)).re := by
          rw [nf₁.hre _ hm1, hω_eq, nf₂.hre _ hm2, ← hb_odd.neg_pow, ← ha_odd.neg_pow,
            ← pow_mul, ← pow_mul]
          congr 1
          have : b * (d * a) = a * (d * b) := by ring
          rwa [hda, hdb] at this
        have him_eq : (nf₁.ω⁻¹ * (γ (t₁ + σ₁ * nf₁.φ (-(r ^ b))) - γ t₁)).im =
            (nf₁.ω⁻¹ * (γ (t₂ + σ₂ * nf₂.φ (-(r ^ a))) - γ t₂)).im := by
          rw [nf₁.him _ hm1, hω_eq, nf₂.him _ hm2, ← hb_odd.neg_pow, ← ha_odd.neg_pow]
          exact hY_ioo (-r) ⟨by linarith [hr_ltR], by linarith [hr, hR]⟩
        have hceq := Complex.ext hre_eq him_eq
        have hsub_eq := mul_left_cancel₀ (inv_ne_zero hω₁_ne) hceq
        rw [heq₀] at hsub_eq
        exact sub_left_inj.mp hsub_eq
  exact ⟨hpartA, hpartB⟩

/-! ### Section 2: Vertex Set, Partition of [0, 1], and Arc Disjointness -/

private def SameLocalImage (γ : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    γ '' Ioo (s - δ) (s + δ) ⊆ γ '' Ioo (t - ε) (t + ε) ∧
    γ '' Ioo (t - δ) (t + δ) ⊆ γ '' Ioo (s - ε) (s + ε)

private lemma sameLocalImage_of_homeo {γ : ℝ → ℂ} {t₁ σ₁ t₂ σ₂ δ₁ u₀ : ℝ} {τ : ℝ → ℝ}
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (hcont : ContinuousOn τ (Ioo 0 δ₁)) (hmono : StrictMonoOn τ (Ioo 0 δ₁))
    (heq : ∀ u ∈ Ioo 0 δ₁, γ (t₁ + σ₁ * u) = γ (t₂ + σ₂ * τ u))
    (hu₀ : u₀ ∈ Ioo 0 δ₁) :
    SameLocalImage γ (t₁ + σ₁ * u₀) (t₂ + σ₂ * τ u₀) := by
  have hσ₁_sq : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ₁_abs : |σ₁| = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_abs : |σ₂| = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  intro ε hε
  have hcontAt : ContinuousAt τ u₀ := hcont.continuousAt (isOpen_Ioo.mem_nhds hu₀)
  obtain ⟨ρ₁, hρ₁, hρ₁_prop⟩ := Metric.continuousAt_iff.mp hcontAt ε hε
  let ρ := min (min ρ₁ ε) (min u₀ (δ₁ - u₀))
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hε) (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
  let a := u₀ - ρ / 2
  let b := u₀ + ρ / 2
  have ha_pos : 0 < a := by
    have : ρ ≤ u₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [a]; linarith
  have hb_lt : b < δ₁ := by
    have : ρ ≤ δ₁ - u₀ := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp only [b]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub : Icc a b ⊆ Ioo 0 δ₁ := fun u hu => ⟨by linarith [hu.1, ha_pos], by linarith [hu.2, hb_lt]⟩
  have hτa_lt : τ a < τ u₀ := hmono (hsub (left_mem_Icc.mpr hab.le)) hu₀ (by dsimp only [a]; linarith)
  have hτb_gt : τ u₀ < τ b := hmono hu₀ (hsub (right_mem_Icc.mpr hab.le)) (by dsimp only [b]; linarith)
  have hτ_img : τ '' Ioo a b = Ioo (τ a) (τ b) :=
    image_Ioo_of_strictMonoOn_continuousOn hab (hcont.mono hsub) (hmono.mono hsub)
  have hρ_le_ε : ρ ≤ ε := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_le_ρ₁ : ρ ≤ ρ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  let δ := min (ρ / 2) (min (τ u₀ - τ a) (τ b - τ u₀))
  have hδ : 0 < δ := lt_min (half_pos hρ) (lt_min (sub_pos.mpr hτa_lt) (sub_pos.mpr hτb_gt))
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    let u := σ₁ * (x - t₁)
    have hxu : t₁ + σ₁ * u = x := by
      calc t₁ + σ₁ * (σ₁ * (x - t₁)) = t₁ + (σ₁ * σ₁) * (x - t₁) := by ring
      _ = t₁ + 1 * (x - t₁) := by rw [hσ₁_sq]
      _ = x := by ring
    have hdiff : |u - u₀| < ρ / 2 := by
      have : u - u₀ = σ₁ * (x - (t₁ + σ₁ * u₀)) := by
        calc σ₁ * (x - t₁) - u₀ = σ₁ * (x - t₁) - (σ₁ * σ₁) * u₀ := by rw [hσ₁_sq]; ring
        _ = σ₁ * (x - (t₁ + σ₁ * u₀)) := by ring
      rw [this, abs_mul, hσ₁_abs, one_mul, abs_lt]
      have hδ1 : δ ≤ ρ / 2 := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hu_ab : u ∈ Ioo a b := by
      rw [abs_lt] at hdiff
      exact ⟨by dsimp only [a]; linarith [hdiff.1], by dsimp only [b]; linarith [hdiff.2]⟩
    have hu_dist : dist u u₀ < ρ₁ := by
      rw [Real.dist_eq]; linarith [hdiff, hρ_le_ρ₁]
    have hτ_dist : |τ u - τ u₀| < ε := by simpa [Real.dist_eq] using hρ₁_prop hu_dist
    refine ⟨t₂ + σ₂ * τ u, ?_, ?_⟩
    · have : |t₂ + σ₂ * τ u - (t₂ + σ₂ * τ u₀)| < ε := by
        have hrew : t₂ + σ₂ * τ u - (t₂ + σ₂ * τ u₀) = σ₂ * (τ u - τ u₀) := by ring
        rw [hrew, abs_mul, hσ₂_abs, one_mul]
        exact hτ_dist
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [← heq u (hsub (Ioo_subset_Icc_self hu_ab)), hxu]
  · rintro _ ⟨y, hy, rfl⟩
    let v := σ₂ * (y - t₂)
    have hyv : t₂ + σ₂ * v = y := by
      calc t₂ + σ₂ * (σ₂ * (y - t₂)) = t₂ + (σ₂ * σ₂) * (y - t₂) := by ring
      _ = t₂ + 1 * (y - t₂) := by rw [hσ₂_sq]
      _ = y := by ring
    have hv_diff : |v - τ u₀| < min (τ u₀ - τ a) (τ b - τ u₀) := by
      have : v - τ u₀ = σ₂ * (y - (t₂ + σ₂ * τ u₀)) := by
        calc σ₂ * (y - t₂) - τ u₀ = σ₂ * (y - t₂) - (σ₂ * σ₂) * τ u₀ := by rw [hσ₂_sq]; ring
        _ = σ₂ * (y - (t₂ + σ₂ * τ u₀)) := by ring
      rw [this, abs_mul, hσ₂_abs, one_mul, abs_lt]
      have hδ2 : δ ≤ min (τ u₀ - τ a) (τ b - τ u₀) := min_le_right _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hv_mem : v ∈ Ioo (τ a) (τ b) := by
      rw [abs_lt] at hv_diff
      exact ⟨by linarith [hv_diff.1, min_le_left (τ u₀ - τ a) (τ b - τ u₀)],
        by linarith [hv_diff.2, min_le_right (τ u₀ - τ a) (τ b - τ u₀)]⟩
    obtain ⟨u, hu_ab, hτu⟩ := hτ_img ▸ hv_mem
    refine ⟨t₁ + σ₁ * u, ?_, ?_⟩
    · have : |t₁ + σ₁ * u - (t₁ + σ₁ * u₀)| < ε := by
        have hrew : t₁ + σ₁ * u - (t₁ + σ₁ * u₀) = σ₁ * (u - u₀) := by ring
        rw [hrew, abs_mul, hσ₁_abs, one_mul, abs_lt]
        exact ⟨by dsimp only [a] at hu_ab; linarith [hu_ab.1, hρ_le_ε],
          by dsimp only [b] at hu_ab; linarith [hu_ab.2, hρ_le_ε]⟩
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [heq u (hsub (Ioo_subset_Icc_self hu_ab)), hτu, hyv]

private def V₀ (γ : ℝ → ℂ) : Set ℂ := {γ 0, γ 1}
private def V₁ (γ : ℝ → ℂ) : Set ℂ := γ '' {t ∈ Icc (0 : ℝ) 1 | deriv γ t = 0}
private def V₂ (γ : ℝ → ℂ) : Set ℂ :=
  {q ∈ γ '' Icc (0 : ℝ) 1 |
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      γ s = q ∧ γ t = q ∧ deriv γ s ≠ 0 ∧ deriv γ t ≠ 0 ∧ ¬ SameLocalImage γ s t}
private def Vertices (γ : ℝ → ℂ) : Set ℂ := V₀ γ ∪ V₁ γ ∪ V₂ γ

private lemma vertices_subset_image (γ : ℝ → ℂ) : Vertices γ ⊆ γ '' Icc (0 : ℝ) 1 := by
  rintro q ((hq | hq) | hq)
  · rcases hq with rfl | rfl
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rcases hq with ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, rfl⟩
  · exact hq.1

private lemma finite_V₂ {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t) :
    (V₂ γ).Finite := by
  by_contra hinf
  have : Infinite (V₂ γ) := Set.infinite_coe_iff.mpr hinf
  let emb := Infinite.natEmbedding (V₂ γ)
  let q : ℕ → ℂ := fun n => (emb n).1
  have hq_inj : Function.Injective q := Subtype.val_injective.comp emb.injective
  have hq_mem : ∀ n, q n ∈ V₂ γ := fun n => (emb n).2
  choose s hs_ioo t ht_ioo hγs hγt _hds _hdt hnotSame using fun n => (hq_mem n).2
  have hpair_mem : ∀ n, (s n, t n) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun n => ⟨Ioo_subset_Icc_self (hs_ioo n), Ioo_subset_Icc_self (ht_ioo n)⟩
  obtain ⟨⟨s0, t0⟩, ⟨hs0, ht0⟩, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpair_mem
  let s' := s ∘ φ
  let t' := t ∘ φ
  have hs'_tend : Tendsto s' atTop (𝓝 s0) := (continuous_fst.tendsto _).comp hφ_tend
  have ht'_tend : Tendsto t' atTop (𝓝 t0) := (continuous_snd.tendsto _).comp hφ_tend
  have hs'_inj : Function.Injective s' := by
    intro m n h
    have hqeq : q (φ m) = q (φ n) := by rw [← hγs, ← hγs]; exact congrArg γ h
    exact hφ_mono.injective (hq_inj hqeq)
  have ht'_inj : Function.Injective t' := by
    intro m n h
    have hqeq : q (φ m) = q (φ n) := by rw [← hγt, ← hγt]; exact congrArg γ h
    exact hφ_mono.injective (hq_inj hqeq)
  have hγ_eq0 : γ s0 = γ t0 := by
    have h1 : Tendsto (fun n => γ (s' n)) atTop (𝓝 (γ s0)) :=
      (hγ s0 hs0).continuousAt.tendsto.comp hs'_tend
    have h2 : Tendsto (fun n => γ (t' n)) atTop (𝓝 (γ t0)) :=
      (hγ t0 ht0).continuousAt.tendsto.comp ht'_tend
    have h1' : Tendsto (fun n => γ (t' n)) atTop (𝓝 (γ s0)) :=
      h1.congr fun n => by dsimp only [s', t', Function.comp_def]; rw [hγs, hγt]
    exact tendsto_nhds_unique h1' h2
  have hne_ev : ∀ᶠ n in atTop, s' n ≠ s0 ∧ t' n ≠ t0 := by
    have h1 : ∀ᶠ n in atTop, s' n ≠ s0 := by
      by_cases hex : ∃ m, s' m = s0
      · obtain ⟨m, hm⟩ := hex
        rw [eventually_atTop]
        exact ⟨m + 1, fun n hn h => by have := hs'_inj (h.trans hm.symm); omega⟩
      · push Not at hex
        exact Eventually.of_forall hex
    have h2 : ∀ᶠ n in atTop, t' n ≠ t0 := by
      by_cases hex : ∃ m, t' m = t0
      · obtain ⟨m, hm⟩ := hex
        rw [eventually_atTop]
        exact ⟨m + 1, fun n hn h => by have := ht'_inj (h.trans hm.symm); omega⟩
      · push Not at hex
        exact Eventually.of_forall hex
    exact h1.and h2
  have hsigns : ∃ σ₁ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧ ∃ σ₂ : ℝ, (σ₂ = 1 ∨ σ₂ = -1) ∧
      ∃ᶠ n in atTop, 0 < σ₁ * (s' n - s0) ∧ 0 < σ₂ * (t' n - t0) := by
    have h4 : ∀ᶠ n in atTop,
        (0 < 1 * (s' n - s0) ∧ 0 < 1 * (t' n - t0)) ∨
        (0 < 1 * (s' n - s0) ∧ 0 < (-1) * (t' n - t0)) ∨
        (0 < (-1) * (s' n - s0) ∧ 0 < 1 * (t' n - t0)) ∨
        (0 < (-1) * (s' n - s0) ∧ 0 < (-1) * (t' n - t0)) := by
      filter_upwards [hne_ev] with n ⟨hns, hnt⟩
      rcases lt_or_gt_of_ne hns with h1 | h1 <;> rcases lt_or_gt_of_ne hnt with h2 | h2
      · right; right; right; exact ⟨by linarith, by linarith⟩
      · right; right; left; exact ⟨by linarith, by linarith⟩
      · right; left; exact ⟨by linarith, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩
    have h4f := h4.frequently
    rcases frequently_or_distrib.mp h4f with h | h
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, h⟩
    · rcases frequently_or_distrib.mp h with h | h
      · exact ⟨1, Or.inl rfl, -1, Or.inr rfl, h⟩
      · rcases frequently_or_distrib.mp h with h | h
        · exact ⟨-1, Or.inr rfl, 1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, -1, Or.inr rfl, h⟩
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hfreq⟩ := hsigns
  have hσ₁_sq : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ₁_abs : |σ₁| = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_abs : |σ₂| = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hint : HalfBranchIntersects γ s0 σ₁ t0 σ₂ := by
    intro ε hε
    have hev1 : ∀ᶠ n in atTop, |s' n - s0| < ε := by
      simpa [Real.dist_eq] using hs'_tend (Metric.ball_mem_nhds s0 hε)
    have hev2 : ∀ᶠ n in atTop, |t' n - t0| < ε := by
      simpa [Real.dist_eq] using ht'_tend (Metric.ball_mem_nhds t0 hε)
    obtain ⟨n, ⟨hu, hv⟩, ⟨h1, h2⟩⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
    refine ⟨σ₁ * (s' n - s0), ⟨hu, ?_⟩, σ₂ * (t' n - t0), ⟨hv, ?_⟩, ?_⟩
    · have : σ₁ * (s' n - s0) = |σ₁ * (s' n - s0)| := (abs_of_pos hu).symm
      rw [this, abs_mul, hσ₁_abs, one_mul]; exact h1
    · have : σ₂ * (t' n - t0) = |σ₂ * (t' n - t0)| := (abs_of_pos hv).symm
      rw [this, abs_mul, hσ₂_abs, one_mul]; exact h2
    · have ha1 : s0 + σ₁ * (σ₁ * (s' n - s0)) = s' n := by
        calc s0 + σ₁ * (σ₁ * (s' n - s0)) = s0 + (σ₁ * σ₁) * (s' n - s0) := by ring
        _ = s' n := by rw [hσ₁_sq]; ring
      have ha2 : t0 + σ₂ * (σ₂ * (t' n - t0)) = t' n := by
        calc t0 + σ₂ * (σ₂ * (t' n - t0)) = t0 + (σ₂ * σ₂) * (t' n - t0) := by ring
        _ = t' n := by rw [hσ₂_sq]; ring
      rw [ha1, ha2]
      dsimp only [s', t', Function.comp_def]
      rw [hγs, hγt]
  obtain ⟨⟨δ₁, hδ₁, δ₂, hδ₂, τ, _, hinj₂, hτ_cont, hτ_mono, hτ_img, hτ_eq⟩, _⟩ :=
    halfBranch_coincidence_and_pairing (hγ s0 hs0) (not_eventuallyEq_const hγ hnc hs0) hσ₁
      (hγ t0 ht0) (not_eventuallyEq_const hγ hnc ht0) hσ₂ hγ_eq0 hint
  have hev1 : ∀ᶠ n in atTop, |s' n - s0| < δ₁ := by
    simpa [Real.dist_eq] using hs'_tend (Metric.ball_mem_nhds s0 hδ₁)
  have hev2 : ∀ᶠ n in atTop, |t' n - t0| < δ₂ := by
    simpa [Real.dist_eq] using ht'_tend (Metric.ball_mem_nhds t0 hδ₂)
  obtain ⟨n, ⟨hu_pos, hv_pos⟩, ⟨h1, h2⟩⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
  let u₀ := σ₁ * (s' n - s0)
  let v₀ := σ₂ * (t' n - t0)
  have hu₀_mem : u₀ ∈ Ioo 0 δ₁ := by
    refine ⟨hu_pos, ?_⟩
    have : u₀ = |u₀| := (abs_of_pos hu_pos).symm
    rw [this]; dsimp only [u₀]; rw [abs_mul, hσ₁_abs, one_mul]; exact h1
  have hv₀_mem : v₀ ∈ Ioo 0 δ₂ := by
    refine ⟨hv_pos, ?_⟩
    have : v₀ = |v₀| := (abs_of_pos hv_pos).symm
    rw [this]; dsimp only [v₀]; rw [abs_mul, hσ₂_abs, one_mul]; exact h2
  have hs_eq : s0 + σ₁ * u₀ = s' n := by
    dsimp only [u₀]
    calc s0 + σ₁ * (σ₁ * (s' n - s0)) = s0 + (σ₁ * σ₁) * (s' n - s0) := by ring
    _ = s' n := by rw [hσ₁_sq]; ring
  have ht_eq : t0 + σ₂ * v₀ = t' n := by
    dsimp only [v₀]
    calc t0 + σ₂ * (σ₂ * (t' n - t0)) = t0 + (σ₂ * σ₂) * (t' n - t0) := by ring
    _ = t' n := by rw [hσ₂_sq]; ring
  have hτu₀_mem : τ u₀ ∈ Ioo 0 δ₂ := hτ_img ▸ ⟨u₀, hu₀_mem, rfl⟩
  have hv₀_eq : v₀ = τ u₀ := by
    apply hinj₂ hv₀_mem hτu₀_mem
    dsimp only
    rw [ht_eq, ← hτ_eq u₀ hu₀_mem, hs_eq]
    dsimp only [s', t', Function.comp_def]
    rw [hγs, hγt]
  have hsame : SameLocalImage γ (s' n) (t' n) := by
    rw [← hs_eq, ← ht_eq, hv₀_eq]
    exact sameLocalImage_of_homeo hσ₁ hσ₂ hτ_cont hτ_mono hτ_eq hu₀_mem
  exact hnotSame (φ n) hsame

private lemma finite_vertices {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t) :
    (Vertices γ).Finite := by
  have h0 : (V₀ γ).Finite := (finite_singleton (γ 1)).insert (γ 0)
  have h1 : (V₁ γ).Finite := (finite_critical hγ hnc).image γ
  have h2 : (V₂ γ).Finite := finite_V₂ hγ hnc
  exact (h0.union h1).union h2

private lemma local_injOn_of_deriv_ne_zero {γ : ℝ → ℂ} {t₀ : ℝ}
    (hγ : AnalyticAt ℝ γ t₀) (hd : deriv γ t₀ ≠ 0) :
    ∃ ε > 0, InjOn γ (Ioo (t₀ - ε) (t₀ + ε)) := by
  have hdiff_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t :=
    hγ.eventually_analyticAt.mono fun _ ht => ht.differentiableAt
  have hne : (deriv γ t₀).re ≠ 0 ∨ (deriv γ t₀).im ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Complex.ext h.1 h.2)
  rcases hne with hre | him
  · have hre_deriv : ∀ t, DifferentiableAt ℝ γ t → deriv (fun x => (γ x).re) t = (deriv γ t).re := by
      intro t ht
      have := Complex.reCLM.hasFDerivAt.comp t ht.hasDerivAt.hasFDerivAt
      simpa [Function.comp_def] using this.hasDerivAt.deriv
    have hcont : ContinuousAt (fun x => (deriv γ x).re) t₀ :=
      Complex.continuous_re.continuousAt.comp hγ.deriv.continuousAt
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · have hev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t ∧ (deriv γ t).re < 0 :=
        hdiff_ev.and (hcont.eventually (gt_mem_nhds hneg))
      obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ε, hε, ?_⟩
      have hanti : StrictAntiOn (fun x => (γ x).re) (Ioo (t₀ - ε) (t₀ + ε)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
        · intro x hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (Complex.continuous_re.continuousAt.comp (hε_prop hx').1.continuousAt).continuousWithinAt
        · intro x hx
          rw [interior_Ioo] at hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [hre_deriv x (hε_prop hx').1]
          exact (hε_prop hx').2
      exact fun x hx y hy hxy => hanti.injOn hx hy (congrArg Complex.re hxy)
    · have hev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t ∧ 0 < (deriv γ t).re :=
        hdiff_ev.and (hcont.eventually (lt_mem_nhds hpos))
      obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ε, hε, ?_⟩
      have hmono : StrictMonoOn (fun x => (γ x).re) (Ioo (t₀ - ε) (t₀ + ε)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
        · intro x hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (Complex.continuous_re.continuousAt.comp (hε_prop hx').1.continuousAt).continuousWithinAt
        · intro x hx
          rw [interior_Ioo] at hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [hre_deriv x (hε_prop hx').1]
          exact (hε_prop hx').2
      exact fun x hx y hy hxy => hmono.injOn hx hy (congrArg Complex.re hxy)
  · have him_deriv : ∀ t, DifferentiableAt ℝ γ t → deriv (fun x => (γ x).im) t = (deriv γ t).im := by
      intro t ht
      have := Complex.imCLM.hasFDerivAt.comp t ht.hasDerivAt.hasFDerivAt
      simpa [Function.comp_def] using this.hasDerivAt.deriv
    have hcont : ContinuousAt (fun x => (deriv γ x).im) t₀ :=
      Complex.continuous_im.continuousAt.comp hγ.deriv.continuousAt
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t ∧ (deriv γ t).im < 0 :=
        hdiff_ev.and (hcont.eventually (gt_mem_nhds hneg))
      obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ε, hε, ?_⟩
      have hanti : StrictAntiOn (fun x => (γ x).im) (Ioo (t₀ - ε) (t₀ + ε)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
        · intro x hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (Complex.continuous_im.continuousAt.comp (hε_prop hx').1.continuousAt).continuousWithinAt
        · intro x hx
          rw [interior_Ioo] at hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [him_deriv x (hε_prop hx').1]
          exact (hε_prop hx').2
      exact fun x hx y hy hxy => hanti.injOn hx hy (congrArg Complex.im hxy)
    · have hev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t ∧ 0 < (deriv γ t).im :=
        hdiff_ev.and (hcont.eventually (lt_mem_nhds hpos))
      obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ε, hε, ?_⟩
      have hmono : StrictMonoOn (fun x => (γ x).im) (Ioo (t₀ - ε) (t₀ + ε)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
        · intro x hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (Complex.continuous_im.continuousAt.comp (hε_prop hx').1.continuousAt).continuousWithinAt
        · intro x hx
          rw [interior_Ioo] at hx
          have hx' : dist x t₀ < ε := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [him_deriv x (hε_prop hx').1]
          exact (hε_prop hx').2
      exact fun x hx y hy hxy => hmono.injOn hx hy (congrArg Complex.im hxy)

private lemma regular_props {γ : ℝ → ℂ} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : γ s = γ t) (hnV : γ s ∉ Vertices γ) :
    s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ deriv γ s ≠ 0 ∧ deriv γ t ≠ 0 ∧
      SameLocalImage γ s t := by
  have hs0 : s ≠ 0 := fun h => hnV (Or.inl (Or.inl (by rw [h]; exact Or.inl rfl)))
  have hs1 : s ≠ 1 := fun h => hnV (Or.inl (Or.inl (by rw [h]; exact Or.inr rfl)))
  have ht0 : t ≠ 0 := fun h => hnV (Or.inl (Or.inl (by rw [heq, h]; exact Or.inl rfl)))
  have ht1 : t ≠ 1 := fun h => hnV (Or.inl (Or.inl (by rw [heq, h]; exact Or.inr rfl)))
  have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩
  have hds : deriv γ s ≠ 0 := fun h => hnV (Or.inl (Or.inr ⟨s, ⟨hs, h⟩, rfl⟩))
  have hdt : deriv γ t ≠ 0 := fun h => hnV (Or.inl (Or.inr ⟨t, ⟨ht, h⟩, heq.symm⟩))
  have hsame : SameLocalImage γ s t := by
    by_contra hns
    exact hnV (Or.inr ⟨⟨s, hs, rfl⟩, s, hs_ioo, t, ht_ioo, rfl, heq.symm, hds, hdt, hns⟩)
  exact ⟨hs_ioo, ht_ioo, hds, hdt, hsame⟩

private lemma injOn_interval {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t)
    {l r : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l < r)
    (hlV : γ l ∈ Vertices γ) (hrV : γ r ∈ Vertices γ)
    (havoid : ∀ t ∈ Ioo l r, γ t ∉ Vertices γ) :
    InjOn γ (Ioo l r) := by
  classical
  have hsub_icc : Icc l r ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨le_trans hl.1 hx.1, le_trans hx.2 hr.2⟩
  let S : ℝ → Set ℝ := fun u => {v ∈ Ioo l r | γ v = γ u}
  have hS_fin : ∀ u, (S u).Finite := fun u =>
    (finite_preimage hγ hnc (γ u)).subset fun v hv => ⟨hsub_icc (Ioo_subset_Icc_self hv.1), hv.2⟩
  have hlocal : ∀ u₀ ∈ Ioo l r, ∀ ε₀ > 0,
      ∃ ε ∈ Ioo (0 : ℝ) ε₀, ∃ η > 0, Ioo (u₀ - η) (u₀ + η) ⊆ Ioo l r ∧
      (∀ t₁ ∈ S u₀, ∀ t₂ ∈ S u₀, t₁ ≠ t₂ → Disjoint (Ioo (t₁ - ε) (t₁ + ε)) (Ioo (t₂ - ε) (t₂ + ε))) ∧
      (∀ u ∈ Ioo (u₀ - η) (u₀ + η),
        (∀ v ∈ S u, ∃ t ∈ S u₀, v ∈ Ioo (t - ε) (t + ε)) ∧
        (∀ t ∈ S u₀, ∃! v, v ∈ S u ∧ v ∈ Ioo (t - ε) (t + ε))) := by
    intro u₀ hu₀ ε₀ hε₀
    let F : Finset ℝ := (hS_fin u₀).toFinset
    have hF_mem : ∀ t, t ∈ F ↔ t ∈ S u₀ := fun t => (hS_fin u₀).mem_toFinset
    have hu₀_reg : ∀ t ∈ F, deriv γ t ≠ 0 ∧ SameLocalImage γ u₀ t := by
      intro t ht
      have htS : t ∈ S u₀ := (hF_mem t).mp ht
      have hreg := regular_props (hsub_icc (Ioo_subset_Icc_self hu₀))
        (hsub_icc (Ioo_subset_Icc_self htS.1)) htS.2.symm (havoid u₀ hu₀)
      exact ⟨hreg.2.2.2.1, hreg.2.2.2.2⟩
    have hε_each : ∀ t ∈ F, ∃ ε_t > 0,
        Ioo (t - ε_t) (t + ε_t) ⊆ Ioo l r ∧ InjOn γ (Ioo (t - ε_t) (t + ε_t)) := by
      intro t ht
      have htS : t ∈ S u₀ := (hF_mem t).mp ht
      obtain ⟨e₁, he₁, hinj⟩ := local_injOn_of_deriv_ne_zero
        (hγ t (hsub_icc (Ioo_subset_Icc_self htS.1))) (hu₀_reg t ht).1
      let e := min e₁ (min (t - l) (r - t))
      have he : 0 < e := lt_min he₁ (lt_min (sub_pos.mpr htS.1.1) (sub_pos.mpr htS.1.2))
      refine ⟨e, he, ?_, hinj.mono ?_⟩
      · intro x hx
        exact ⟨by linarith [hx.1, min_le_right e₁ (min (t - l) (r - t)), min_le_left (t - l) (r - t)],
          by linarith [hx.2, min_le_right e₁ (min (t - l) (r - t)), min_le_right (t - l) (r - t)]⟩
      · intro x hx
        exact ⟨by linarith [hx.1, min_le_left e₁ (min (t - l) (r - t))],
          by linarith [hx.2, min_le_left e₁ (min (t - l) (r - t))]⟩
    choose ε_f hε_f_pos hε_f_sub hε_f_inj using fun (t : F) => hε_each t.1 t.2
    let pairs := (F.product F).filter (fun p => p.1 ≠ p.2)
    have hε_exists : ∃ ε ∈ Ioo (0 : ℝ) ε₀,
        (∀ t : F, ε ≤ ε_f t) ∧ (∀ p ∈ pairs, ε < |p.1 - p.2| / 2) := by
      let S₁ : Finset ℝ := Finset.univ.image (fun t : F => ε_f t)
      let S₂ : Finset ℝ := pairs.image (fun p => |p.1 - p.2| / 3)
      let Vall : Finset ℝ := insert (ε₀ / 2) (S₁ ∪ S₂)
      have hne : Vall.Nonempty := Finset.insert_nonempty _ _
      let ε := Vall.min' hne
      have hε_pos : 0 < ε := by
        rw [Finset.lt_min'_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact half_pos hε₀
        · rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hε_f_pos t
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
            have hne' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            have : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne')
            linarith
      have hε_lt : ε < ε₀ := lt_of_le_of_lt (Finset.min'_le Vall _ (Finset.mem_insert_self _ _)) (half_lt_self hε₀)
      refine ⟨ε, ⟨hε_pos, hε_lt⟩, ?_, ?_⟩
      · intro t
        exact Finset.min'_le Vall _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)))
      · intro p hp
        have hle : ε ≤ |p.1 - p.2| / 3 := Finset.min'_le Vall _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
        have hne' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne')
        linarith
    obtain ⟨ε, hε_ioo, hε_le, hε_sep⟩ := hε_exists
    have hdisj : ∀ t₁ ∈ S u₀, ∀ t₂ ∈ S u₀, t₁ ≠ t₂ →
        Disjoint (Ioo (t₁ - ε) (t₁ + ε)) (Ioo (t₂ - ε) (t₂ + ε)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hmem : (t₁, t₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hF_mem t₁).mpr ht₁, (hF_mem t₂).mpr ht₂⟩, hne⟩
      have hsep := hε_sep (t₁, t₂) hmem
      have : |t₁ - t₂| < 2 * ε := by
        rw [abs_lt]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
      linarith
    let K : Set ℝ := Icc l r \ ⋃ t ∈ F, Ioo (t - ε) (t + ε)
    have hK_comp : IsCompact K :=
      isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
    have hγK_closed : IsClosed (γ '' K) :=
      (hK_comp.image_of_continuousOn (hγ.continuousOn.mono (Subset.trans sdiff_subset hsub_icc))).isClosed
    have hnotmem : γ u₀ ∉ γ '' K := by
      rintro ⟨x, ⟨hx_icc, hx_not⟩, hγx⟩
      have hx_ioo : x ∈ Ioo l r := by
        refine ⟨lt_of_le_of_ne hx_icc.1 ?_, lt_of_le_of_ne hx_icc.2 ?_⟩
        · intro h; exact havoid u₀ hu₀ (hγx ▸ h ▸ hlV)
        · intro h; exact havoid u₀ hu₀ (hγx ▸ h.symm ▸ hrV)
      have hxF : x ∈ F := (hF_mem x).mpr ⟨hx_ioo, hγx⟩
      exact hx_not (mem_biUnion hxF ⟨by linarith [hε_ioo.1], by linarith [hε_ioo.1]⟩)
    have hev_out : ∀ᶠ u in 𝓝 u₀, γ u ∉ γ '' K :=
      (hγ u₀ (hsub_icc (Ioo_subset_Icc_self hu₀))).continuousAt.eventually
        (hγK_closed.isOpen_compl.mem_nhds hnotmem)
    obtain ⟨η₀, hη₀, hη₀_prop⟩ := Metric.eventually_nhds_iff.mp hev_out
    choose δ_f hδ_f_pos hδ_f_sub using fun (t : F) => (hu₀_reg t.1 t.2).2 ε hε_ioo.1
    let Dset : Finset ℝ := insert (min η₀ (min (u₀ - l) (r - u₀))) (Finset.univ.image δ_f)
    let η := Dset.min' (Finset.insert_nonempty _ _)
    have hη_pos : 0 < η := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact lt_min hη₀ (lt_min (sub_pos.mpr hu₀.1) (sub_pos.mpr hu₀.2))
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hδ_f_pos t
    have hη_le0 : η ≤ min η₀ (min (u₀ - l) (r - u₀)) :=
      Finset.min'_le Dset _ (Finset.mem_insert_self _ _)
    have hη_sub : Ioo (u₀ - η) (u₀ + η) ⊆ Ioo l r := fun u hu =>
      ⟨by linarith [hu.1, le_trans hη_le0 (min_le_right _ _), min_le_left (u₀ - l) (r - u₀)],
       by linarith [hu.2, le_trans hη_le0 (min_le_right _ _), min_le_right (u₀ - l) (r - u₀)]⟩
    refine ⟨ε, hε_ioo, η, hη_pos, hη_sub, hdisj, fun u hu => ⟨?_, ?_⟩⟩
    · intro v hv
      have hu_dist : dist u u₀ < η₀ := by
        rw [Real.dist_eq, abs_lt]
        have hle : η ≤ η₀ := le_trans hη_le0 (min_le_left _ _)
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hnotK : v ∉ K := fun hvK => hη₀_prop hu_dist ⟨v, hvK, hv.2⟩
      have hv_in : v ∈ ⋃ t ∈ F, Ioo (t - ε) (t + ε) := by
        by_contra hni
        exact hnotK ⟨Ioo_subset_Icc_self hv.1, hni⟩
      obtain ⟨t, htF, hvt⟩ := mem_iUnion₂.mp hv_in
      exact ⟨t, (hF_mem t).mp htF, hvt⟩
    · intro t htS
      let tf : F := ⟨t, (hF_mem t).mpr htS⟩
      have hη_let : η ≤ δ_f tf := Finset.min'_le Dset _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨tf, Finset.mem_univ tf, rfl⟩))
      have hu_in_δ : u ∈ Ioo (u₀ - δ_f tf) (u₀ + δ_f tf) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨v, hv_ioo, hγv⟩ := (hδ_f_sub tf).1 ⟨u, hu_in_δ, rfl⟩
      have hioo_sub : Ioo (t - ε) (t + ε) ⊆ Ioo (t - ε_f tf) (t + ε_f tf) :=
        Ioo_subset_Ioo (by linarith [hε_le tf]) (by linarith [hε_le tf])
      have hv_sub_lr : Ioo (t - ε) (t + ε) ⊆ Ioo l r := Subset.trans hioo_sub (hε_f_sub tf)
      have hinj_t : InjOn γ (Ioo (t - ε) (t + ε)) := (hε_f_inj tf).mono hioo_sub
      refine ⟨v, ⟨⟨hv_sub_lr hv_ioo, hγv⟩, hv_ioo⟩, fun v' ⟨hv'S, hv'ioo⟩ => ?_⟩
      exact hinj_t hv'ioo hv_ioo (hv'S.2.trans hγv.symm)
  let cardS : ℝ → ℕ := fun u => (hS_fin u).toFinset.card
  have hcard_loc : ∀ u₀ ∈ Ioo l r, ∃ η > 0, ∀ u ∈ Ioo (u₀ - η) (u₀ + η), cardS u = cardS u₀ := by
    intro u₀ hu₀
    obtain ⟨ε, _, η, hη, _, hdisj, hprop⟩ := hlocal u₀ hu₀ 1 zero_lt_one
    refine ⟨η, hη, fun u hu => ?_⟩
    obtain ⟨hcover, huniq⟩ := hprop u hu
    dsimp only [cardS]
    refine Finset.card_bij (fun v hv => (hcover v ((hS_fin u).mem_toFinset.mp hv)).choose)
      (fun v hv => (hS_fin u₀).mem_toFinset.mpr (hcover v ((hS_fin u).mem_toFinset.mp hv)).choose_spec.1)
      (fun v₁ hv₁ v₂ hv₂ heq => ?_) (fun t ht => ?_)
    · have h1 := (hcover v₁ ((hS_fin u).mem_toFinset.mp hv₁)).choose_spec
      have h2 := (hcover v₂ ((hS_fin u).mem_toFinset.mp hv₂)).choose_spec
      set t := (hcover v₁ ((hS_fin u).mem_toFinset.mp hv₁)).choose
      rw [← heq] at h2
      obtain ⟨v, _, hv_uniq⟩ := huniq t h1.1
      have e1 := hv_uniq v₁ ⟨(hS_fin u).mem_toFinset.mp hv₁, h1.2⟩
      have e2 := hv_uniq v₂ ⟨(hS_fin u).mem_toFinset.mp hv₂, h2.2⟩
      exact e1.trans e2.symm
    · have htS : t ∈ S u₀ := (hS_fin u₀).mem_toFinset.mp ht
      obtain ⟨v, ⟨hvS, hvt⟩, _⟩ := huniq t htS
      refine ⟨v, (hS_fin u).mem_toFinset.mpr hvS, ?_⟩
      have hspec := (hcover v hvS).choose_spec
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ hspec.1 t htS hne) hspec.2 hvt
  let m := cardS ((l + r) / 2)
  have hcard_const : ∀ u ∈ Ioo l r, cardS u = m := by
    let A : Set ℝ := {u ∈ Ioo l r | cardS u = m}
    have hA_open : IsOpen A := by
      rw [Metric.isOpen_iff]
      intro u₀ hu₀
      obtain ⟨η, hη, hη_eq⟩ := hcard_loc u₀ hu₀.1
      let ρ := min η (min (u₀ - l) (r - u₀))
      refine ⟨ρ, lt_min hη (lt_min (sub_pos.mpr hu₀.1.1) (sub_pos.mpr hu₀.1.2)), fun u hu => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      have hu_ioo : u ∈ Ioo l r :=
        ⟨by linarith [hu.1, min_le_right η (min (u₀ - l) (r - u₀)), min_le_left (u₀ - l) (r - u₀)],
         by linarith [hu.2, min_le_right η (min (u₀ - l) (r - u₀)), min_le_right (u₀ - l) (r - u₀)]⟩
      have hu_η : u ∈ Ioo (u₀ - η) (u₀ + η) :=
        ⟨by linarith [hu.1, min_le_left η (min (u₀ - l) (r - u₀))],
         by linarith [hu.2, min_le_left η (min (u₀ - l) (r - u₀))]⟩
      exact ⟨hu_ioo, (hη_eq u hu_η).trans hu₀.2⟩
    have hAc_open : IsOpen {u ∈ Ioo l r | cardS u ≠ m} := by
      rw [Metric.isOpen_iff]
      intro u₀ hu₀
      obtain ⟨η, hη, hη_eq⟩ := hcard_loc u₀ hu₀.1
      let ρ := min η (min (u₀ - l) (r - u₀))
      refine ⟨ρ, lt_min hη (lt_min (sub_pos.mpr hu₀.1.1) (sub_pos.mpr hu₀.1.2)), fun u hu => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      have hu_ioo : u ∈ Ioo l r :=
        ⟨by linarith [hu.1, min_le_right η (min (u₀ - l) (r - u₀)), min_le_left (u₀ - l) (r - u₀)],
         by linarith [hu.2, min_le_right η (min (u₀ - l) (r - u₀)), min_le_right (u₀ - l) (r - u₀)]⟩
      have hu_η : u ∈ Ioo (u₀ - η) (u₀ + η) :=
        ⟨by linarith [hu.1, min_le_left η (min (u₀ - l) (r - u₀))],
         by linarith [hu.2, min_le_left η (min (u₀ - l) (r - u₀))]⟩
      exact ⟨hu_ioo, fun h => hu₀.2 ((hη_eq u hu_η).symm.trans h)⟩
    have hsub : Ioo l r ⊆ A ∪ {u ∈ Ioo l r | cardS u ≠ m} := by
      intro u hu
      by_cases h : cardS u = m
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    have hmid : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
    have hneA : (Ioo l r ∩ A).Nonempty := ⟨(l + r) / 2, hmid, hmid, rfl⟩
    have hempty : ¬ (Ioo l r ∩ {u ∈ Ioo l r | cardS u ≠ m}).Nonempty := by
      intro hneB
      obtain ⟨u, _, h1, h2⟩ := isPreconnected_Ioo _ _ hA_open hAc_open hsub hneA hneB
      exact h2.2 h1.2
    intro u hu
    by_contra hne
    exact hempty ⟨u, hu, hu, hne⟩
  have hm_ge1 : 1 ≤ m := by
    have hmid : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
    have hmem : (l + r) / 2 ∈ (hS_fin ((l + r) / 2)).toFinset :=
      (hS_fin _).mem_toFinset.mpr ⟨hmid, rfl⟩
    exact Finset.one_le_card.mpr ⟨_, hmem⟩
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    have hm_ge2 : 2 ≤ m := by omega
    obtain ⟨δl, hδl, hinj_l⟩ := one_sided_injOn (hγ l hl) (not_eventuallyEq_const hγ hnc hl) (Or.inl rfl)
    obtain ⟨δr, hδr, hinj_r⟩ := one_sided_injOn (hγ r hr) (not_eventuallyEq_const hγ hnc hr) (Or.inr rfl)
    let δ := min (min δl δr) ((r - l) / 3)
    have hδ : 0 < δ := lt_min (lt_min hδl hδr) (by linarith)
    have hK'_sub : Icc (l + δ) (r - δ) ⊆ Ioo l r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hγK'_closed : IsClosed (γ '' Icc (l + δ) (r - δ)) :=
      (isCompact_Icc.image_of_continuousOn
        (hγ.continuousOn.mono (Subset.trans (Subset.trans hK'_sub Ioo_subset_Icc_self) hsub_icc))).isClosed
    have hγl_not : γ l ∉ γ '' Icc (l + δ) (r - δ) := by
      rintro ⟨x, hx, hγx⟩
      exact havoid x (hK'_sub hx) (hγx.symm ▸ hlV)
    have hev_l : ∀ᶠ u in 𝓝 l, γ u ∉ γ '' Icc (l + δ) (r - δ) :=
      (hγ l hl).continuousAt.eventually (hγK'_closed.isOpen_compl.mem_nhds hγl_not)
    obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.eventually_nhds_iff.mp hev_l
    let u₁ := l + min (δ / 2) (δ' / 2)
    have hu₁_l : u₁ ∈ Ioo l (l + δ) := by
      dsimp only [u₁]
      exact ⟨by linarith [lt_min (half_pos hδ) (half_pos hδ')],
        by linarith [min_le_left (δ / 2) (δ' / 2), hδ]⟩
    have hu₁_lr : u₁ ∈ Ioo l r := by
      have : δ ≤ (r - l) / 3 := min_le_right _ _
      exact ⟨hu₁_l.1, by linarith [hu₁_l.2]⟩
    have hu₁_notK : γ u₁ ∉ γ '' Icc (l + δ) (r - δ) := by
      apply hδ'_prop
      rw [Real.dist_eq]
      have : u₁ - l = min (δ / 2) (δ' / 2) := by dsimp only [u₁]; ring
      rw [this, abs_of_pos (lt_min (half_pos hδ) (half_pos hδ'))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ')
    have hS_u₁_sub : ∀ v ∈ S u₁, v = u₁ ∨ v ∈ Ioo (r - δ) r := by
      intro v hv
      by_cases hvl : v < l + δ
      · left
        have h1 : v - l ∈ Ioo 0 δl :=
          ⟨sub_pos.mpr hv.1.1, lt_of_lt_of_le (by linarith) (le_trans (min_le_left _ _) (min_le_left _ _))⟩
        have h2 : u₁ - l ∈ Ioo 0 δl :=
          ⟨sub_pos.mpr hu₁_l.1, lt_of_lt_of_le (by linarith [hu₁_l.2])
            (le_trans (min_le_left _ _) (min_le_left _ _))⟩
        have heq : γ (l + 1 * (v - l)) = γ (l + 1 * (u₁ - l)) := by
          have e1 : l + 1 * (v - l) = v := by ring
          have e2 : l + 1 * (u₁ - l) = u₁ := by ring
          rw [e1, e2]; exact hv.2
        have := hinj_l h1 h2 heq
        linarith
      · right
        push Not at hvl
        have hvr : r - δ < v := by
          by_contra hle
          push Not at hle
          exact hu₁_notK ⟨v, ⟨hvl, hle⟩, hv.2⟩
        exact ⟨hvr, hv.1.2⟩
    have hS_u₁_r_subsingleton : ∀ v₁ ∈ S u₁, ∀ v₂ ∈ S u₁,
        v₁ ∈ Ioo (r - δ) r → v₂ ∈ Ioo (r - δ) r → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ h1 h2
      have h1' : r - v₁ ∈ Ioo 0 δr :=
        ⟨sub_pos.mpr h1.2, lt_of_lt_of_le (by linarith [h1.1]) (le_trans (min_le_left _ _) (min_le_right _ _))⟩
      have h2' : r - v₂ ∈ Ioo 0 δr :=
        ⟨sub_pos.mpr h2.2, lt_of_lt_of_le (by linarith [h2.1]) (le_trans (min_le_left _ _) (min_le_right _ _))⟩
      have heq : γ (r + (-1) * (r - v₁)) = γ (r + (-1) * (r - v₂)) := by
        have e1 : r + (-1) * (r - v₁) = v₁ := by ring
        have e2 : r + (-1) * (r - v₂) = v₂ := by ring
        rw [e1, e2]; exact hv₁.2.trans hv₂.2.symm
      have := hinj_r h1' h2' heq
      linarith
    have hm_le2 : m ≤ 2 := by
      have hcard : (hS_fin u₁).toFinset.card = m := hcard_const u₁ hu₁_lr
      rw [← hcard]
      have hex_r : ∃ v₀ ∈ S u₁, v₀ ≠ u₁ := by
        have hgt : 1 < (hS_fin u₁).toFinset.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        by_cases hau : a = u₁
        · exact ⟨b, (hS_fin u₁).mem_toFinset.mp hb, fun h => hab (hau.trans h.symm)⟩
        · exact ⟨a, (hS_fin u₁).mem_toFinset.mp ha, hau⟩
      obtain ⟨v₀, hv₀S, hv₀_ne⟩ := hex_r
      have hv₀_r : v₀ ∈ Ioo (r - δ) r := (hS_u₁_sub v₀ hv₀S).resolve_left hv₀_ne
      have hsub2 : (hS_fin u₁).toFinset ⊆ {u₁, v₀} := by
        intro v hv
        have hvS := (hS_fin u₁).mem_toFinset.mp hv
        rcases hS_u₁_sub v hvS with rfl | hvr
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hS_u₁_r_subsingleton v hvS v₀ hv₀S hvr hv₀_r))
      exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
    have hm_eq2 : m = 2 := by omega
    have hex_other : ∀ u ∈ Ioo l r, ∃! v, v ∈ S u ∧ v ≠ u := by
      intro u hu
      have hcard : ((hS_fin u).toFinset.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem ((hS_fin u).mem_toFinset.mpr ⟨hu, rfl⟩)]
        change cardS u - 1 = 1
        rw [hcard_const u hu, hm_eq2]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      refine ⟨v, ?_, ?_⟩
      · have hmem : v ∈ (hS_fin u).toFinset.erase u := by rw [hv]; exact Finset.mem_singleton_self v
        exact ⟨(hS_fin u).mem_toFinset.mp (Finset.mem_of_mem_erase hmem), Finset.ne_of_mem_erase hmem⟩
      · intro v' ⟨hv'S, hv'ne⟩
        have hmem : v' ∈ (hS_fin u).toFinset.erase u :=
          Finset.mem_erase.mpr ⟨hv'ne, (hS_fin u).mem_toFinset.mpr hv'S⟩
        rw [hv] at hmem
        exact Finset.mem_singleton.mp hmem
    let σ_fn : ℝ → ℝ := fun u =>
      if hu : u ∈ Ioo l r then (hex_other u hu).choose else 0
    have hσ_spec : ∀ u ∈ Ioo l r, σ_fn u ∈ S u ∧ σ_fn u ≠ u := by
      intro u hu
      dsimp only [σ_fn]
      rw [dif_pos hu]
      exact (hex_other u hu).choose_spec.1
    have hσ_uniq : ∀ u ∈ Ioo l r, ∀ v ∈ S u, v ≠ u → v = σ_fn u := by
      intro u hu v hv hne
      dsimp only [σ_fn]
      rw [dif_pos hu]
      exact (hex_other u hu).choose_spec.2 v ⟨hv, hne⟩
    have hσ_invol : ∀ u ∈ Ioo l r, σ_fn (σ_fn u) = u := by
      intro u hu
      have h1 := hσ_spec u hu
      exact (hσ_uniq (σ_fn u) h1.1.1 u ⟨hu, h1.1.2.symm⟩ h1.2.symm).symm
    have hσ_cont : ContinuousOn σ_fn (Ioo l r) := by
      intro u₀ hu₀
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε₀ hε₀
      obtain ⟨ε, hε_ioo, η, hη, hη_sub, hdisj, hprop⟩ := hlocal u₀ hu₀ ε₀ hε₀
      let η' := min η ε
      have hη' : 0 < η' := lt_min hη hε_ioo.1
      refine ⟨η', hη', fun u hu => ?_⟩
      rw [Real.dist_eq, abs_lt] at hu
      have hu_η : u ∈ Ioo (u₀ - η) (u₀ + η) :=
        ⟨by linarith [hu.1, min_le_left η ε], by linarith [hu.2, min_le_left η ε]⟩
      have hu_ε : u ∈ Ioo (u₀ - ε) (u₀ + ε) :=
        ⟨by linarith [hu.1, min_le_right η ε], by linarith [hu.2, min_le_right η ε]⟩
      have hu_lr : u ∈ Ioo l r := hη_sub hu_η
      have hσ0 := hσ_spec u₀ hu₀
      obtain ⟨_, huniq⟩ := hprop u hu_η
      obtain ⟨v, ⟨hvS, hv_ioo⟩, _⟩ := huniq (σ_fn u₀) hσ0.1
      have hv_ne : v ≠ u := by
        intro hvu
        rw [hvu] at hv_ioo
        exact Set.disjoint_left.mp (hdisj u₀ ⟨hu₀, rfl⟩ (σ_fn u₀) hσ0.1 hσ0.2.symm) hu_ε hv_ioo
      have hv_eq : v = σ_fn u := hσ_uniq u hu_lr v hvS hv_ne
      rw [← hv_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hv_ioo.1, hε_ioo.2], by linarith [hv_ioo.2, hε_ioo.2]⟩
    have hu₁_lt : u₁ < σ_fn u₁ := by
      have h1 := hσ_spec u₁ hu₁_lr
      have h2 := (hS_u₁_sub (σ_fn u₁) h1.1).resolve_left h1.2
      have hδ3 : δ ≤ (r - l) / 3 := min_le_right _ _
      linarith [hu₁_l.2, h2.1]
    let u₂ := σ_fn u₁
    have hu₂_lr : u₂ ∈ Ioo l r := (hσ_spec u₁ hu₁_lr).1.1
    have hsub_12 : Icc u₁ u₂ ⊆ Ioo l r := fun x hx =>
      ⟨lt_of_lt_of_le hu₁_lr.1 hx.1, lt_of_le_of_lt hx.2 hu₂_lr.2⟩
    have hdiff_cont : ContinuousOn (fun x => σ_fn x - x) (Icc u₁ u₂) :=
      (hσ_cont.mono hsub_12).sub continuousOn_id
    have h0_mem : (0 : ℝ) ∈ Icc (σ_fn u₂ - u₂) (σ_fn u₁ - u₁) := by
      have hinv : σ_fn u₂ = u₁ := hσ_invol u₁ hu₁_lr
      exact ⟨by linarith [hinv, hu₁_lt], by linarith [hu₁_lt]⟩
    obtain ⟨u_star, hu_star_icc, hu_star_eq⟩ :=
      intermediate_value_Icc' hu₁_lt.le hdiff_cont h0_mem
    exact (hσ_spec u_star (hsub_12 hu_star_icc)).2 (sub_eq_zero.mp hu_star_eq)
  intro u₁ hu₁ u₂ hu₂ heq
  have hcard : (hS_fin u₁).toFinset.card = 1 := (hcard_const u₁ hu₁).trans hm_eq1
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have h1 : u₁ = w := Finset.mem_singleton.mp (hw ▸ (hS_fin u₁).mem_toFinset.mpr ⟨hu₁, rfl⟩)
  have h2 : u₂ = w := Finset.mem_singleton.mp (hw ▸ (hS_fin u₁).mem_toFinset.mpr ⟨hu₂, heq.symm⟩)
  exact h1.trans h2.symm

private lemma image_interval_eq_or_disjoint {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 1))
    {l₁ r₁ l₂ r₂ : ℝ}
    (hl₁ : l₁ ∈ Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Icc (0 : ℝ) 1)
    (hl₂ : l₂ ∈ Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Icc (0 : ℝ) 1)
    (hl₁V : γ l₁ ∈ Vertices γ) (hr₁V : γ r₁ ∈ Vertices γ)
    (hl₂V : γ l₂ ∈ Vertices γ) (hr₂V : γ r₂ ∈ Vertices γ)
    (ha₁ : ∀ t ∈ Ioo l₁ r₁, γ t ∉ Vertices γ)
    (ha₂ : ∀ t ∈ Ioo l₂ r₂, γ t ∉ Vertices γ) :
    γ '' Ioo l₁ r₁ = γ '' Ioo l₂ r₂ ∨ Disjoint (γ '' Ioo l₁ r₁) (γ '' Ioo l₂ r₂) := by
  have hsub1 : Icc l₁ r₁ ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨le_trans hl₁.1 hx.1, le_trans hx.2 hr₁.2⟩
  have hsub2 : Icc l₂ r₂ ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨le_trans hl₂.1 hx.1, le_trans hx.2 hr₂.2⟩
  have hstep : ∀ {a₁ b₁ a₂ b₂ : ℝ},
      Icc a₁ b₁ ⊆ Icc (0 : ℝ) 1 → Icc a₂ b₂ ⊆ Icc (0 : ℝ) 1 →
      γ a₂ ∈ Vertices γ → γ b₂ ∈ Vertices γ →
      (∀ t ∈ Ioo a₁ b₁, γ t ∉ Vertices γ) →
      (γ '' Ioo a₁ b₁ ∩ γ '' Ioo a₂ b₂).Nonempty →
      γ '' Ioo a₁ b₁ ⊆ γ '' Ioo a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ hs1 hs2 ha₂V hb₂V hav₁ hne
    let U : Set ℝ := {u ∈ Ioo a₁ b₁ | γ u ∈ γ '' Ioo a₂ b₂}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro u ⟨hu, v, hv, hγv⟩
      have hreg := regular_props (hs1 (Ioo_subset_Icc_self hu))
        (hs2 (Ioo_subset_Icc_self hv)) hγv.symm (hav₁ u hu)
      let ε := min (v - a₂) (b₂ - v)
      have hε : 0 < ε := lt_min (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)
      obtain ⟨δ, hδ, hδ_sub, _⟩ := hreg.2.2.2.2 ε hε
      let ρ := min δ (min (u - a₁) (b₁ - u))
      refine ⟨ρ, lt_min hδ (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)), fun u' hu' => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu'
      have hu'_ioo : u' ∈ Ioo a₁ b₁ :=
        ⟨by linarith [hu'.1, min_le_right δ (min (u - a₁) (b₁ - u)), min_le_left (u - a₁) (b₁ - u)],
         by linarith [hu'.2, min_le_right δ (min (u - a₁) (b₁ - u)), min_le_right (u - a₁) (b₁ - u)]⟩
      have hu'_δ : u' ∈ Ioo (u - δ) (u + δ) :=
        ⟨by linarith [hu'.1, min_le_left δ (min (u - a₁) (b₁ - u))],
         by linarith [hu'.2, min_le_left δ (min (u - a₁) (b₁ - u))]⟩
      obtain ⟨v', hv', hγv'⟩ := hδ_sub ⟨u', hu'_δ, rfl⟩
      refine ⟨hu'_ioo, v', ⟨?_, ?_⟩, hγv'⟩
      · linarith [hv'.1, min_le_left (v - a₂) (b₂ - v)]
      · linarith [hv'.2, min_le_right (v - a₂) (b₂ - v)]
    have hUc_open : IsOpen {u ∈ Ioo a₁ b₁ | γ u ∉ γ '' Ioo a₂ b₂} := by
      have hcl : IsClosed (γ '' Icc a₂ b₂) :=
        (isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono hs2)).isClosed
      have heq_set : {u ∈ Ioo a₁ b₁ | γ u ∉ γ '' Ioo a₂ b₂} =
          Ioo a₁ b₁ ∩ γ ⁻¹' (γ '' Icc a₂ b₂)ᶜ := by
        ext u
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
        refine and_congr_right fun hu => not_congr ⟨fun ⟨v, hv, h⟩ => ⟨v, Ioo_subset_Icc_self hv, h⟩, ?_⟩
        rintro ⟨v, hv, h⟩
        refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, h⟩
        · intro he; exact hav₁ u hu (h ▸ he ▸ ha₂V)
        · intro he; exact hav₁ u hu (h ▸ he.symm ▸ hb₂V)
      rw [heq_set, isOpen_iff_mem_nhds]
      intro u ⟨hu, huc⟩
      have h1 : Ioo a₁ b₁ ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
      have h2 : γ ⁻¹' (γ '' Icc a₂ b₂)ᶜ ∈ 𝓝 u :=
        (hγ u (hs1 (Ioo_subset_Icc_self hu))).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds huc)
      exact Filter.inter_mem h1 h2
    have hcov : Ioo a₁ b₁ ⊆ U ∪ {u ∈ Ioo a₁ b₁ | γ u ∉ γ '' Ioo a₂ b₂} := by
      intro u hu
      by_cases h : γ u ∈ γ '' Ioo a₂ b₂
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀2⟩ := hne
    have hneU : (Ioo a₁ b₁ ∩ U).Nonempty := ⟨u₀, hu₀, hu₀, hu₀2⟩
    have hempty : ¬ (Ioo a₁ b₁ ∩ {u ∈ Ioo a₁ b₁ | γ u ∉ γ '' Ioo a₂ b₂}).Nonempty := by
      intro hneB
      obtain ⟨u, _, h1, h2⟩ := isPreconnected_Ioo _ _ hU_open hUc_open hcov hneU hneB
      exact h2.2 h1.2
    rintro _ ⟨u, hu, rfl⟩
    by_contra hnot
    exact hempty ⟨u, hu, hu, hnot⟩
  by_cases hne : (γ '' Ioo l₁ r₁ ∩ γ '' Ioo l₂ r₂).Nonempty
  · left
    exact Subset.antisymm (hstep hsub1 hsub2 hl₂V hr₂V ha₁ hne)
      (hstep hsub2 hsub1 hl₁V hr₁V ha₂ (by rwa [inter_comm]))
  · right
    rwa [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]

private lemma closure_image_Ioo {γ : ℝ → ℂ} {l r : ℝ} (hlr : l < r)
    (hcont : ContinuousOn γ (Icc l r)) :
    closure (γ '' Ioo l r) = γ '' Icc l r := by
  have hcl : IsClosed (γ '' Icc l r) := (isCompact_Icc.image_of_continuousOn hcont).isClosed
  refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) hcl) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hcl_ioo : t ∈ closure (Ioo l r) := by rw [closure_Ioo hlr.ne]; exact ht
  rw [Metric.mem_closure_iff] at hcl_ioo ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht) ε hε
  obtain ⟨s, hs_ioo, hs_dist⟩ := hcl_ioo δ hδ
  exact ⟨γ s, ⟨s, hs_ioo, rfl⟩, by simpa [dist_comm] using hδ_prop (Ioo_subset_Icc_self hs_ioo) (by rwa [dist_comm])⟩

/-! ### Section 3: Topological Gluing for Segments and Circles -/

private lemma homeo_Icc_of_continuous_bij {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1)) (hinj : InjOn f (Icc (0 : ℝ) 1)) :
    Nonempty ((f '' Icc (0 : ℝ) 1 : Set ℂ) ≃ₜ (Icc (0 : ℝ) 1 : Set ℝ)) := by
  let g : (Icc (0 : ℝ) 1 : Set ℝ) → (f '' Icc (0 : ℝ) 1 : Set ℂ) :=
    fun x => ⟨f x.1, x.1, x.2, rfl⟩
  have hg_cont : Continuous g :=
    (hcont.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let e : (Icc (0 : ℝ) 1 : Set ℝ) ≃ (f '' Icc (0 : ℝ) 1 : Set ℂ) := Equiv.ofBijective g hg_bij
  have he_cont : Continuous e := hg_cont
  exact ⟨(he_cont.homeoOfEquivCompactToT2).symm⟩

private lemma homeo_Circle_of_simple_loop {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1)) (hloop : f 0 = f 1) (hinj : InjOn f (Ico (0 : ℝ) 1)) :
    Nonempty ((f '' Icc (0 : ℝ) 1 : Set ℂ) ≃ₜ Circle) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let lift : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco (1 : ℝ) (0 : ℝ) f
  have hlift_cont : Continuous lift :=
    AddCircle.liftIco_continuous (by simpa using hloop) (by simpa using hcont)
  have hlift_mem : ∀ x : AddCircle (1 : ℝ), lift x ∈ f '' Icc (0 : ℝ) 1 := by
    intro x
    let t := AddCircle.equivIco (1 : ℝ) (0 : ℝ) x
    have ht : t.1 ∈ Ico (0 : ℝ) 1 := by simpa using t.2
    exact ⟨t.1, Ico_subset_Icc_self ht, rfl⟩
  let g : AddCircle (1 : ℝ) → (f '' Icc (0 : ℝ) 1 : Set ℂ) := fun x => ⟨lift x, hlift_mem x⟩
  have hg_cont : Continuous g := hlift_cont.subtype_mk _
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y h
      have hfeq : f (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).1 =
          f (AddCircle.equivIco (1 : ℝ) (0 : ℝ) y).1 := congrArg Subtype.val h
      have hx : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).1 ∈ Ico (0 : ℝ) 1 := by
        simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2
      have hy : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) y).1 ∈ Ico (0 : ℝ) 1 := by
        simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) y).2
      exact (AddCircle.equivIco (1 : ℝ) (0 : ℝ)).injective (Subtype.ext (hinj hx hy hfeq))
    · rintro ⟨y, t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), Subtype.ext ?_⟩
        change AddCircle.liftIco (1 : ℝ) (0 : ℝ) f ((0 : ℝ) : AddCircle (1 : ℝ)) = f 1
        rw [AddCircle.liftIco_coe_apply (by simp : (0 : ℝ) ∈ Ico 0 (0 + 1)), hloop]
      · refine ⟨(t : AddCircle (1 : ℝ)), Subtype.ext ?_⟩
        change AddCircle.liftIco (1 : ℝ) (0 : ℝ) f (t : AddCircle (1 : ℝ)) = f t
        rw [AddCircle.liftIco_coe_apply (by simpa using (⟨ht.1, hlt⟩ : t ∈ Ico (0 : ℝ) 1))]
  let e0 : AddCircle (1 : ℝ) ≃ (f '' Icc (0 : ℝ) 1 : Set ℂ) := Equiv.ofBijective g hg_bij
  have he0_cont : Continuous e0 := hg_cont
  let e1 : AddCircle (1 : ℝ) ≃ₜ (f '' Icc (0 : ℝ) 1 : Set ℂ) := he0_cont.homeoOfEquivCompactToT2
  let e2 : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  exact ⟨e1.symm.trans e2⟩

private noncomputable def concatArcs {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ) (t : ℝ) : ℂ :=
  let k := min (M - 1) ⌊(M : ℝ) * t⌋₊
  p ⟨k, by omega⟩ ((M : ℝ) * t - (k : ℝ))

private lemma concatArcs_eq_on {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ)
    (hjoin : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = p ⟨i + 1, hi⟩ 0)
    (i : Fin M) {t : ℝ} (ht : t ∈ Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M)) :
    concatArcs hM p t = p i ((M : ℝ) * t - (i : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlo : (i : ℝ) ≤ (M : ℝ) * t := by
    have := (div_le_iff₀ hMpos).mp ht.1
    linarith
  have hhi : (M : ℝ) * t ≤ (i : ℝ) + 1 := by
    have := (le_div_iff₀ hMpos).mp ht.2
    linarith
  rcases eq_or_lt_of_le hhi with heq | hlt
  · have hfl : ⌊(M : ℝ) * t⌋₊ = i.val + 1 := by
      rw [heq]
      have : (i : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    by_cases hi1 : i.val + 1 < M
    · have hmin : min (M - 1) ⌊(M : ℝ) * t⌋₊ = i.val + 1 := by rw [hfl]; omega
      dsimp only [concatArcs]
      simp only [hmin]
      have hsub0 : (M : ℝ) * t - ((i.val + 1 : ℕ) : ℝ) = 0 := by rw [heq]; push_cast; ring
      have hsub1 : (M : ℝ) * t - (i : ℝ) = 1 := by rw [heq]; ring
      rw [hsub0, hsub1]
      exact (hjoin i.val hi1).symm
    · have him : i.val = M - 1 := by omega
      have hmin : min (M - 1) ⌊(M : ℝ) * t⌋₊ = i.val := by rw [hfl]; omega
      dsimp only [concatArcs]
      simp only [hmin]
  · have hfl : ⌊(M : ℝ) * t⌋₊ = i.val :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i.val) hlo)).mpr ⟨hlo, hlt⟩
    have hmin : min (M - 1) ⌊(M : ℝ) * t⌋₊ = i.val := by rw [hfl]; omega
    dsimp only [concatArcs]
    simp only [hmin]

private lemma concatArcs_continuousOn {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ)
    (hcont : ∀ i : Fin M, ContinuousOn (p i) (Icc 0 1))
    (hjoin : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = p ⟨i + 1, hi⟩ 0) :
    ContinuousOn (concatArcs hM p) (Icc 0 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hind : ∀ n : ℕ, n ≤ M → ContinuousOn (concatArcs hM p) (Icc 0 ((n : ℝ) / M)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, Icc_self]
      exact continuousOn_singleton _ _
    | succ n ih =>
      intro hn
      have hprev : ContinuousOn (concatArcs hM p) (Icc 0 ((n : ℝ) / M)) := ih (by omega)
      have hseg : ContinuousOn (concatArcs hM p) (Icc ((n : ℝ) / M) (((n : ℝ) + 1) / M)) := by
        let i : Fin M := ⟨n, by omega⟩
        have hc : ContinuousOn (fun t : ℝ => p i ((M : ℝ) * t - (i : ℝ)))
            (Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M)) := by
          refine (hcont i).comp (by fun_prop) fun t ht => ?_
          have h1 := (div_le_iff₀ hMpos).mp ht.1
          have h2 := (le_div_iff₀ hMpos).mp ht.2
          exact ⟨by linarith, by linarith⟩
        refine hc.congr fun t ht => concatArcs_eq_on hM p hjoin i ht
      have hunion : Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) / M) =
          Icc 0 ((n : ℝ) / M) ∪ Icc ((n : ℝ) / M) (((n : ℝ) + 1) / M) := by
        have h1 : (0 : ℝ) ≤ (n : ℝ) / M := div_nonneg (Nat.cast_nonneg n) hMpos.le
        have h2 : (n : ℝ) / M ≤ ((n : ℝ) + 1) / M := div_le_div_of_nonneg_right (by linarith) hMpos.le
        rw [Icc_union_Icc_eq_Icc h1 h2]
        congr 1; push_cast; ring
      rw [hunion]
      exact hprev.union_of_isClosed hseg isClosed_Icc isClosed_Icc
  simpa [div_self hMpos.ne'] using hind M le_rfl

private lemma concatArcs_image_Icc {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ)
    (hjoin : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = p ⟨i + 1, hi⟩ 0) :
    concatArcs hM p '' Icc 0 1 = ⋃ i : Fin M, p i '' Icc 0 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    let k := min (M - 1) ⌊(M : ℝ) * t⌋₊
    let i : Fin M := ⟨k, by omega⟩
    have hti : t ∈ Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M) := by
      have hmt0 : 0 ≤ (M : ℝ) * t := mul_nonneg hMpos.le ht.1
      have hmtM : (M : ℝ) * t ≤ (M : ℝ) := by linarith [mul_le_mul_of_nonneg_left ht.2 hMpos.le]
      by_cases hfl : ⌊(M : ℝ) * t⌋₊ < M
      · have hk : k = ⌊(M : ℝ) * t⌋₊ := by omega
        have h1 : (i : ℝ) ≤ (M : ℝ) * t := by
          change (k : ℝ) ≤ (M : ℝ) * t; rw [hk]; exact Nat.floor_le hmt0
        have h2 : (M : ℝ) * t ≤ (i : ℝ) + 1 := by
          change (M : ℝ) * t ≤ (k : ℝ) + 1; rw [hk]; exact (Nat.lt_floor_add_one _).le
        exact ⟨(div_le_iff₀ hMpos).mpr (by linarith), (le_div_iff₀ hMpos).mpr (by linarith)⟩
      · have hk : k = M - 1 := by omega
        have hfl_ge : M ≤ ⌊(M : ℝ) * t⌋₊ := by omega
        have hmt_ge : (M : ℝ) ≤ (M : ℝ) * t := by exact_mod_cast (Nat.le_floor_iff hmt0).mp hfl_ge
        have ht1 : t = 1 := by nlinarith
        subst ht1
        have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          have : M - 1 + 1 = M := by omega
          exact_mod_cast this
        exact ⟨by
          change ((k : ℝ) / M) ≤ 1; rw [hk]
          exact (div_le_one hMpos).mpr (by linarith),
          by change 1 ≤ ((k : ℝ) + 1) / M; rw [hk, hcast, div_self hMpos.ne']⟩
    rw [concatArcs_eq_on hM p hjoin i hti]
    refine mem_iUnion.mpr ⟨i, (M : ℝ) * t - (i : ℝ), ?_, rfl⟩
    have h1 := (div_le_iff₀ hMpos).mp hti.1
    have h2 := (le_div_iff₀ hMpos).mp hti.2
    exact ⟨by linarith, by linarith⟩
  · intro hz
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hz
    let t := ((i : ℝ) + s) / M
    have ht_seg : t ∈ Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M) :=
      ⟨div_le_div_of_nonneg_right (by linarith [hs.1]) hMpos.le,
       div_le_div_of_nonneg_right (by linarith [hs.2]) hMpos.le⟩
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
      have hi1 : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
      exact ⟨le_trans (div_nonneg (Nat.cast_nonneg i.val) hMpos.le) ht_seg.1,
        le_trans ht_seg.2 ((div_le_one hMpos).mpr hi1)⟩
    refine ⟨t, ht_icc, ?_⟩
    rw [concatArcs_eq_on hM p hjoin i ht_seg]
    congr 1
    dsimp only [t]
    field_simp [hMpos.ne']
    ring

private lemma concatArcs_at_grid {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ)
    (hjoin : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = p ⟨i + 1, hi⟩ 0)
    (k : Fin (M + 1)) :
    concatArcs hM p ((k : ℝ) / M) =
      if hk : k.val < M then p ⟨k.val, hk⟩ 0 else p ⟨M - 1, by omega⟩ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hk : k.val < M
  · rw [dif_pos hk]
    let i : Fin M := ⟨k.val, hk⟩
    have ht : (k : ℝ) / M ∈ Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hMpos.le⟩
    rw [concatArcs_eq_on hM p hjoin i ht]
    congr 1
    field_simp [hMpos.ne']
    ring
  · rw [dif_neg hk]
    have hkM : k.val = M := by omega
    let i : Fin M := ⟨M - 1, by omega⟩
    have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
      have : M - 1 + 1 = M := by omega
      exact_mod_cast this
    have ht : (k : ℝ) / M ∈ Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M) := by
      change ((k.val : ℝ) / M) ∈ Icc (((M - 1 : ℕ) : ℝ) / M) ((((M - 1 : ℕ) : ℝ) + 1) / M)
      rw [hkM, hcast]
      exact ⟨div_le_div_of_nonneg_right (by linarith) hMpos.le, le_rfl⟩
    rw [concatArcs_eq_on hM p hjoin i ht]
    congr 1
    change (M : ℝ) * ((k.val : ℝ) / M) - ((M - 1 : ℕ) : ℝ) = 1
    rw [hkM, mul_div_cancel₀ _ hMpos.ne']
    linarith

private lemma concatArcs_injOn_Icc {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ) (V : Set ℂ)
    (v : Fin (M + 1) → ℂ)
    (hv_inj : Function.Injective v)
    (hv_mem : ∀ k, v k ∈ V)
    (hp0 : ∀ i : Fin M, p i 0 = v i.castSucc)
    (hp1 : ∀ i : Fin M, p i 1 = v i.succ)
    (hpinj : ∀ i : Fin M, InjOn (p i) (Ioo 0 1))
    (hpdisjV : ∀ i : Fin M, Disjoint (p i '' Ioo 0 1) V)
    (hpdisj : ∀ i j : Fin M, i ≠ j → Disjoint (p i '' Ioo 0 1) (p j '' Ioo 0 1)) :
    InjOn (concatArcs hM p) (Icc 0 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hjoin : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = p ⟨i + 1, hi⟩ 0 := by
    intro i hi
    rw [hp1, hp0]
    rfl
  have hclassify : ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ k : Fin (M + 1), t = (k : ℝ) / M ∧ concatArcs hM p t = v k) ∨
      (∃ i : Fin M, t ∈ Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M) ∧
        concatArcs hM p t = p i ((M : ℝ) * t - (i : ℝ)) ∧
        (M : ℝ) * t - (i : ℝ) ∈ Ioo (0 : ℝ) 1) := by
    intro t ht
    have hmt0 : 0 ≤ (M : ℝ) * t := mul_nonneg hMpos.le ht.1
    have hmtM : (M : ℝ) * t ≤ (M : ℝ) := by linarith [mul_le_mul_of_nonneg_left ht.2 hMpos.le]
    let k := ⌊(M : ℝ) * t⌋₊
    have hk_le : (k : ℝ) ≤ (M : ℝ) * t := Nat.floor_le hmt0
    have hk_lt : (M : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_ltM1 : k < M + 1 := (Nat.floor_lt hmt0).mpr (by push_cast; linarith)
    have hk_leM : k ≤ M := by omega
    rcases eq_or_lt_of_le hk_le with heq | hgt
    · left
      let kf : Fin (M + 1) := ⟨k, by omega⟩
      refine ⟨kf, ?_, ?_⟩
      · change t = (k : ℝ) / M
        field_simp [hMpos.ne']
        linarith
      · have htk : t = (kf : ℝ) / M := by
          change t = (k : ℝ) / M
          field_simp [hMpos.ne']
          linarith
        rw [htk, concatArcs_at_grid hM p hjoin kf]
        by_cases hkm : kf.val < M
        · rw [dif_pos hkm, hp0]; rfl
        · rw [dif_neg hkm, hp1]
          have hkM : k = M := by
            have : ¬ k < M := hkm
            omega
          congr 1; apply Fin.ext; change M - 1 + 1 = k; omega
    · right
      have hkm : k < M := by
        by_contra hge
        have : k = M := by omega
        rw [this] at hgt
        linarith
      let i : Fin M := ⟨k, hkm⟩
      have hti : t ∈ Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M) :=
        ⟨(div_lt_iff₀ hMpos).mpr (by linarith), (lt_div_iff₀ hMpos).mpr (by linarith)⟩
      refine ⟨i, hti, concatArcs_eq_on hM p hjoin i (Ioo_subset_Icc_self hti), ?_⟩
      exact ⟨by linarith, by linarith⟩
  intro t₁ ht₁ t₂ ht₂ heq
  rcases hclassify t₁ ht₁ with ⟨k₁, rfl, hv₁⟩ | ⟨i₁, hi₁, hp₁, hs₁⟩
  · rcases hclassify t₂ ht₂ with ⟨k₂, rfl, hv₂⟩ | ⟨i₂, hi₂, hp₂, hs₂⟩
    · rw [hv₁, hv₂] at heq
      rw [hv_inj heq]
    · exfalso
      rw [hv₁, hp₂] at heq
      exact Set.disjoint_left.mp (hpdisjV i₂) ⟨_, hs₂, heq.symm⟩ (hv_mem k₁)
  · rcases hclassify t₂ ht₂ with ⟨k₂, rfl, hv₂⟩ | ⟨i₂, hi₂, hp₂, hs₂⟩
    · exfalso
      rw [hp₁, hv₂] at heq
      exact Set.disjoint_left.mp (hpdisjV i₁) ⟨_, hs₁, heq⟩ (hv_mem k₂)
    · rw [hp₁, hp₂] at heq
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hpdisj i₁ i₂ hne) ⟨_, hs₁, rfl⟩ ⟨_, hs₂, heq.symm⟩
      subst hi_eq
      have harg := hpinj i₁ hs₁ hs₂ heq
      have : (M : ℝ) * t₁ = (M : ℝ) * t₂ := by linarith
      exact mul_left_cancel₀ hMpos.ne' this

private lemma concatArcs_injOn_Ico {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ → ℂ) (V : Set ℂ)
    (v : Fin M → ℂ)
    (hv_inj : Function.Injective v)
    (hv_mem : ∀ k, v k ∈ V)
    (hp0 : ∀ i : Fin M, p i 0 = v i)
    (hp1 : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = v ⟨i + 1, hi⟩)
    (hpinj : ∀ i : Fin M, InjOn (p i) (Ioo 0 1))
    (hpdisjV : ∀ i : Fin M, Disjoint (p i '' Ioo 0 1) V)
    (hpdisj : ∀ i j : Fin M, i ≠ j → Disjoint (p i '' Ioo 0 1) (p j '' Ioo 0 1)) :
    InjOn (concatArcs hM p) (Ico 0 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hjoin : ∀ (i : ℕ) (hi : i + 1 < M), p ⟨i, by omega⟩ 1 = p ⟨i + 1, hi⟩ 0 := by
    intro i hi
    rw [hp1 i hi, hp0]
  have hclassify : ∀ t ∈ Ico (0 : ℝ) 1,
      (∃ k : Fin M, t = (k : ℝ) / M ∧ concatArcs hM p t = v k) ∨
      (∃ i : Fin M, t ∈ Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M) ∧
        concatArcs hM p t = p i ((M : ℝ) * t - (i : ℝ)) ∧
        (M : ℝ) * t - (i : ℝ) ∈ Ioo (0 : ℝ) 1) := by
    intro t ht
    have hmt0 : 0 ≤ (M : ℝ) * t := mul_nonneg hMpos.le ht.1
    have hmtM : (M : ℝ) * t < (M : ℝ) := by linarith [mul_lt_mul_of_pos_left ht.2 hMpos]
    let k := ⌊(M : ℝ) * t⌋₊
    have hk_le : (k : ℝ) ≤ (M : ℝ) * t := Nat.floor_le hmt0
    have hk_lt : (M : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkm : k < M := (Nat.floor_lt hmt0).mpr hmtM
    let kf : Fin M := ⟨k, hkm⟩
    rcases eq_or_lt_of_le hk_le with heq | hgt
    · left
      have htk : t = (kf : ℝ) / M := by
        change t = (k : ℝ) / M
        field_simp [hMpos.ne']
        linarith
      refine ⟨kf, htk, ?_⟩
      have hseg : t ∈ Icc ((kf : ℝ) / M) (((kf : ℝ) + 1) / M) := by
        rw [htk]
        exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hMpos.le⟩
      rw [concatArcs_eq_on hM p hjoin kf hseg, htk, mul_div_cancel₀ _ hMpos.ne', sub_self, hp0]
    · right
      have hti : t ∈ Ioo ((kf : ℝ) / M) (((kf : ℝ) + 1) / M) :=
        ⟨(div_lt_iff₀ hMpos).mpr (by linarith), (lt_div_iff₀ hMpos).mpr (by linarith)⟩
      refine ⟨kf, hti, concatArcs_eq_on hM p hjoin kf (Ioo_subset_Icc_self hti), ?_⟩
      exact ⟨by linarith, by linarith⟩
  intro t₁ ht₁ t₂ ht₂ heq
  rcases hclassify t₁ ht₁ with ⟨k₁, rfl, hv₁⟩ | ⟨i₁, hi₁, hp₁, hs₁⟩
  · rcases hclassify t₂ ht₂ with ⟨k₂, rfl, hv₂⟩ | ⟨i₂, hi₂, hp₂, hs₂⟩
    · rw [hv₁, hv₂] at heq
      rw [hv_inj heq]
    · exfalso
      rw [hv₁, hp₂] at heq
      exact Set.disjoint_left.mp (hpdisjV i₂) ⟨_, hs₂, heq.symm⟩ (hv_mem k₁)
  · rcases hclassify t₂ ht₂ with ⟨k₂, rfl, hv₂⟩ | ⟨i₂, hi₂, hp₂, hs₂⟩
    · exfalso
      rw [hp₁, hv₂] at heq
      exact Set.disjoint_left.mp (hpdisjV i₁) ⟨_, hs₁, heq⟩ (hv_mem k₂)
    · rw [hp₁, hp₂] at heq
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hpdisj i₁ i₂ hne) ⟨_, hs₁, rfl⟩ ⟨_, hs₂, heq.symm⟩
      subst hi_eq
      have harg := hpinj i₁ hs₁ hs₂ heq
      have : (M : ℝ) * t₁ = (M : ℝ) * t₂ := by linarith
      exact mul_left_cancel₀ hMpos.ne' this

/-! ### Section 4: Finite Graph, Tree Degree Bound, and Main Theorem -/

private lemma halfBranchIntersects_of_same_arc {γ : ℝ → ℂ}
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hcont₁ : ContinuousOn γ (Icc a₁ b₁)) (hcont₂ : ContinuousOn γ (Icc a₂ b₂))
    (hinj₂ : InjOn γ (Ioo a₂ b₂))
    (himg : γ '' Ioo a₁ b₁ = γ '' Ioo a₂ b₂)
    (hne₂ : γ a₂ ≠ γ b₂)
    (hdisj₂ : γ a₂ ∉ γ '' Ioo a₂ b₂ ∧ γ b₂ ∉ γ '' Ioo a₂ b₂)
    {t₁ σ₁ t₂ σ₂ : ℝ}
    (ht₁ : (t₁ = a₁ ∧ σ₁ = 1) ∨ (t₁ = b₁ ∧ σ₁ = -1))
    (ht₂ : (t₂ = a₂ ∧ σ₂ = 1) ∨ (t₂ = b₂ ∧ σ₂ = -1))
    (heq : γ t₁ = γ t₂) :
    HalfBranchIntersects γ t₁ σ₁ t₂ σ₂ := by
  have hinj₂_icc : InjOn γ (Icc a₂ b₂) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · rfl
      · rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · exact False.elim (hne₂ hxy)
        · exact False.elim (hdisj₂.1 ⟨y, ⟨hy1, hy2⟩, hxy.symm⟩)
    · rcases eq_or_lt_of_le hx.2 with rfl | hx2
      · rcases eq_or_lt_of_le hy.1 with rfl | hy1
        · exact False.elim (hne₂ hxy.symm)
        · rcases eq_or_lt_of_le hy.2 with rfl | hy2
          · rfl
          · exact False.elim (hdisj₂.2 ⟨y, ⟨hy1, hy2⟩, hxy.symm⟩)
      · rcases eq_or_lt_of_le hy.1 with rfl | hy1
        · exact False.elim (hdisj₂.1 ⟨x, ⟨hx1, hx2⟩, hxy⟩)
        · rcases eq_or_lt_of_le hy.2 with rfl | hy2
          · exact False.elim (hdisj₂.2 ⟨x, ⟨hx1, hx2⟩, hxy⟩)
          · exact hinj₂ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hxy
  have hsub₂_compact : CompactSpace (Icc a₂ b₂) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g₂ : (Icc a₂ b₂) → (γ '' Icc a₂ b₂ : Set ℂ) := fun x => ⟨γ x.1, x.1, x.2, rfl⟩
  have hg₂_cont : Continuous g₂ :=
    (hcont₂.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  have hg₂_bij : Function.Bijective g₂ := by
    refine ⟨fun x y h => Subtype.ext (hinj₂_icc x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let e₂ : (Icc a₂ b₂) ≃ (γ '' Icc a₂ b₂ : Set ℂ) := Equiv.ofBijective g₂ hg₂_bij
  have he₂_cont : Continuous e₂ := hg₂_cont
  let h₂ : (Icc a₂ b₂) ≃ₜ (γ '' Icc a₂ b₂ : Set ℂ) := he₂_cont.homeoOfEquivCompactToT2
  have ht₂_icc : t₂ ∈ Icc a₂ b₂ := by
    rcases ht₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact left_mem_Icc.mpr h2.le
    · exact right_mem_Icc.mpr h2.le
  have ht₁_icc : t₁ ∈ Icc a₁ b₁ := by
    rcases ht₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact left_mem_Icc.mpr h1.le
    · exact right_mem_Icc.mpr h1.le
  let pt₂ : (γ '' Icc a₂ b₂ : Set ℂ) := ⟨γ t₂, ⟨t₂, ht₂_icc, rfl⟩⟩
  have h₂_symm_t₂ : (h₂.symm pt₂).1 = t₂ := by
    have : h₂ ⟨t₂, ht₂_icc⟩ = pt₂ := rfl
    rw [← this, Homeomorph.symm_apply_apply]
  intro ε hε
  have hsymm_cont := h₂.symm.continuous.continuousAt (x := pt₂)
  obtain ⟨ρ, hρ, hρ_prop⟩ := Metric.continuousAt_iff.mp hsymm_cont ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hcont₁ t₁ ht₁_icc) ρ hρ
  let u := min (min (ε / 2) (δ / 2)) ((b₁ - a₁) / 2)
  have hu_pos : 0 < u := lt_min (lt_min (half_pos hε) (half_pos hδ)) (half_pos (sub_pos.mpr h1))
  have hu_lt_ε : u < ε := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε)
  have hu_lt_δ : u < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ)
  have hu_lt_len : u < b₁ - a₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr h1))
  have harg₁_ioo : t₁ + σ₁ * u ∈ Ioo a₁ b₁ := by
    rcases ht₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have harg₁_dist : dist (γ (t₁ + σ₁ * u)) (γ t₂) < ρ := by
    rw [← heq]
    apply hδ_prop (Ioo_subset_Icc_self harg₁_ioo)
    rw [Real.dist_eq]
    rcases ht₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : t₁ + 1 * u - t₁ = u := by ring
      rw [this, abs_of_pos hu_pos]; exact hu_lt_δ
    · have : t₁ + (-1) * u - t₁ = -u := by ring
      rw [this, abs_neg, abs_of_pos hu_pos]; exact hu_lt_δ
  have hγu_in₂ : γ (t₁ + σ₁ * u) ∈ γ '' Ioo a₂ b₂ := himg ▸ ⟨t₁ + σ₁ * u, harg₁_ioo, rfl⟩
  obtain ⟨y, hy_ioo, hγy⟩ := hγu_in₂
  let pt : (γ '' Icc a₂ b₂ : Set ℂ) := ⟨γ (t₁ + σ₁ * u), ⟨y, Ioo_subset_Icc_self hy_ioo, hγy⟩⟩
  have hsymm_eq : (h₂.symm pt).1 = y := by
    have : h₂ ⟨y, Ioo_subset_Icc_self hy_ioo⟩ = pt := Subtype.ext hγy
    rw [← this, Homeomorph.symm_apply_apply]
  have hy_close : |y - t₂| < ε := by
    have hpt_dist : dist pt pt₂ < ρ := harg₁_dist
    have hdist := hρ_prop hpt_dist
    change dist (h₂.symm pt).1 (h₂.symm pt₂).1 < ε at hdist
    rwa [hsymm_eq, h₂_symm_t₂, Real.dist_eq] at hdist
  rcases ht₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨u, ⟨hu_pos, hu_lt_ε⟩, y - t₂, ⟨sub_pos.mpr hy_ioo.1, ?_⟩, ?_⟩
    · rwa [abs_of_pos (sub_pos.mpr hy_ioo.1)] at hy_close
    · have : t₂ + 1 * (y - t₂) = y := by ring
      rw [this, hγy]
  · refine ⟨u, ⟨hu_pos, hu_lt_ε⟩, t₂ - y, ⟨sub_pos.mpr hy_ioo.2, ?_⟩, ?_⟩
    · have : |y - t₂| = t₂ - y := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy_ioo.2)]
      rwa [this] at hy_close
    · have : t₂ + (-1) * (t₂ - y) = y := by ring
      rw [this, hγy]

private theorem main_proof : ∀ γ : ℝ → ℂ, AnalyticOnNhd ℝ γ (Icc 0 1) →
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ t) →
    Nonempty ((γ '' Icc (0 : ℝ) 1 : Set ℂ) ≃ₜ (Icc (0 : ℝ) 1 : Set ℝ)) ∨
      ∃ S : Set ℂ, S ⊆ γ '' Icc (0 : ℝ) 1 ∧ Nonempty (S ≃ₜ Circle) := by
  classical
  intro γ hγ hnc
  have hV_fin : (Vertices γ).Finite := finite_vertices hγ hnc
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Vertices γ}
  have hT_fin : T.Finite := by
    have hT_eq : T = ⋃ q ∈ Vertices γ, {t ∈ Icc (0 : ℝ) 1 | γ t = q} := by
      ext t; simp [T]
    rw [hT_eq]
    exact hV_fin.biUnion fun q _ => finite_preimage hγ hnc q
  let Tfin : Finset ℝ := hT_fin.toFinset
  have h0_mem : (0 : ℝ) ∈ Tfin :=
    hT_fin.mem_toFinset.mpr ⟨⟨le_rfl, zero_le_one⟩, Or.inl (Or.inl (Or.inl rfl))⟩
  have h1_mem : (1 : ℝ) ∈ Tfin :=
    hT_fin.mem_toFinset.mpr ⟨⟨zero_le_one, le_rfl⟩, Or.inl (Or.inl (Or.inr rfl))⟩
  have hcard_ge2 : 2 ≤ Tfin.card := by
    have hsub : ({(0 : ℝ), (1 : ℝ)} : Finset ℝ) ⊆ Tfin := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx]; exact h1_mem
    have hpair : ({(0 : ℝ), (1 : ℝ)} : Finset ℝ).card = 2 := by norm_num
    linarith [Finset.card_le_card hsub]
  let N : ℕ := Tfin.card - 1
  have hN_pos : 0 < N := by omega
  have hN_eq : Tfin.card = N + 1 := by omega
  let aEmb : Fin (N + 1) ↪o ℝ := Tfin.orderEmbOfFin hN_eq
  let a : Fin (N + 1) → ℝ := aEmb
  have ha_mono : StrictMono a := aEmb.strictMono
  have ha_memT : ∀ i : Fin (N + 1), a i ∈ T :=
    fun i => hT_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem Tfin hN_eq i)
  have ha_range : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Vertices γ ↔ ∃ i : Fin (N + 1), a i = t := by
    intro t ht
    constructor
    · intro hV
      have ht_fin : t ∈ Tfin := hT_fin.mem_toFinset.mpr ⟨ht, hV⟩
      have hmem : t ∈ Set.range aEmb := by
        rw [Finset.range_orderEmbOfFin]
        exact ht_fin
      exact hmem
    · rintro ⟨i, rfl⟩
      exact (ha_memT i).2
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hle : (0 : ℝ) ≤ a ⟨0, by omega⟩ := (ha_memT _).1.1
    obtain ⟨i0, hi0⟩ := (ha_range 0 ⟨le_rfl, zero_le_one⟩).mp (Or.inl (Or.inl (Or.inl rfl)))
    have hge : a ⟨0, by omega⟩ ≤ 0 := by
      rw [← hi0]
      exact ha_mono.monotone (Fin.zero_le i0)
    linarith
  have ha_last : a ⟨N, by omega⟩ = 1 := by
    have hle : a ⟨N, by omega⟩ ≤ 1 := (ha_memT _).1.2
    obtain ⟨i1, hi1⟩ := (ha_range 1 ⟨zero_le_one, le_rfl⟩).mp (Or.inl (Or.inl (Or.inr rfl)))
    have hge : 1 ≤ a ⟨N, by omega⟩ := by
      rw [← hi1]
      exact ha_mono.monotone (Nat.le_of_lt_succ i1.isLt)
    linarith
  let I : Fin N → Set ℝ := fun j => Ioo (a j.castSucc) (a j.succ)
  let J : Fin N → Set ℝ := fun j => Icc (a j.castSucc) (a j.succ)
  let e : Fin N → Set ℂ := fun j => γ '' I j
  have ha_lt : ∀ j : Fin N, a j.castSucc < a j.succ := fun j => ha_mono (Fin.castSucc_lt_succ (i := j))
  have hI_avoid : ∀ j : Fin N, ∀ t ∈ I j, γ t ∉ Vertices γ := by
    intro j t ht hV
    have ht_icc : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (ha_memT j.castSucc).1.1 ht.1.le, le_trans ht.2.le (ha_memT j.succ).1.2⟩
    obtain ⟨i, rfl⟩ := (ha_range t ht_icc).mp hV
    have h1 : j.castSucc < i := ha_mono.lt_iff_lt.mp ht.1
    have h2 : i < j.succ := ha_mono.lt_iff_lt.mp ht.2
    change j.val < i.val at h1
    change i.val < j.val + 1 at h2
    omega
  have hI_inj : ∀ j : Fin N, InjOn γ (I j) := fun j =>
    injOn_interval hγ hnc (ha_memT j.castSucc).1 (ha_memT j.succ).1 (ha_lt j)
      (ha_memT j.castSucc).2 (ha_memT j.succ).2 (hI_avoid j)
  have he_disjV : ∀ j : Fin N, Disjoint (e j) (Vertices γ) := by
    intro j
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact hI_avoid j t ht
  have he_eq_or_disj : ∀ j k : Fin N, e j = e k ∨ Disjoint (e j) (e k) := fun j k =>
    image_interval_eq_or_disjoint hγ (ha_memT j.castSucc).1 (ha_memT j.succ).1
      (ha_memT k.castSucc).1 (ha_memT k.succ).1
      (ha_memT j.castSucc).2 (ha_memT j.succ).2 (ha_memT k.castSucc).2 (ha_memT k.succ).2
      (hI_avoid j) (hI_avoid k)
  have hIcc_cover : Icc (0 : ℝ) 1 = ⋃ j : Fin N, J j := by
    ext t
    constructor
    · intro ht
      have hge0 : a ⟨0, by omega⟩ ≤ t := by rw [ha_zero]; exact ht.1
      have hleN : t ≤ a ⟨N, by omega⟩ := by rw [ha_last]; exact ht.2
      let Sfin := Finset.univ.filter fun i : Fin (N + 1) => a i ≤ t
      have hSne : Sfin.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
      let m := Sfin.max' hSne
      have hm_le : a m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Sfin hSne)).2
      by_cases hmN : m.val < N
      · refine mem_iUnion.mpr ⟨⟨m.val, hmN⟩, hm_le, ?_⟩
        by_contra hgt
        push Not at hgt
        have hmem : (⟨m.val + 1, by omega⟩ : Fin (N + 1)) ∈ Sfin :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle := Finset.le_max' Sfin _ hmem
        change m.val + 1 ≤ m.val at hle
        omega
      · have hm_lt : m.val < N + 1 := m.isLt
        have hm_eq : m = ⟨N, by omega⟩ := Fin.ext (by change m.val = N; omega)
        have ht1 : t = 1 := by linarith [hm_eq ▸ hm_le, ha_last, ht.2]
        refine mem_iUnion.mpr ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
        · exact le_trans (ha_memT _).1.2 (by linarith)
        · have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, by omega⟩ := Fin.ext (by simp; omega)
          rw [hsucc, ha_last, ht1]
    · intro ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact ⟨le_trans (ha_memT j.castSucc).1.1 hj.1, le_trans hj.2 (ha_memT j.succ).1.2⟩
  have hJ_sub_Icc : ∀ j : Fin N, J j ⊆ Icc (0 : ℝ) 1 := fun j _ ht =>
    ⟨le_trans (ha_memT j.castSucc).1.1 ht.1, le_trans ht.2 (ha_memT j.succ).1.2⟩
  have himg_eq_union : γ '' Icc (0 : ℝ) 1 = Vertices γ ∪ ⋃ j : Fin N, e j := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hV : γ t ∈ Vertices γ
      · exact Or.inl hV
      · right
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hIcc_cover ▸ ht)
        have ht_ioo : t ∈ I j := by
          refine ⟨lt_of_le_of_ne hj.1 ?_, lt_of_le_of_ne hj.2 ?_⟩
          · intro h; exact hV (h ▸ (ha_memT j.castSucc).2)
          · intro h; exact hV (h.symm ▸ (ha_memT j.succ).2)
        exact mem_iUnion.mpr ⟨j, t, ht_ioo, rfl⟩
    · rintro (hV | he)
      · exact vertices_subset_image γ hV
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp he
        exact ⟨t, hJ_sub_Icc j (Ioo_subset_Icc_self ht), rfl⟩
  have hcl_inter_V : ∀ j : Fin N, closure (e j) ∩ Vertices γ = {γ (a j.castSucc), γ (a j.succ)} := by
    intro j
    rw [closure_image_Ioo (ha_lt j) (hγ.continuousOn.mono (hJ_sub_Icc j))]
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hV⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr rfl
        · exact False.elim (hI_avoid j t ⟨h1, h2⟩ hV)
    · rintro (rfl | rfl)
      · exact ⟨⟨a j.castSucc, left_mem_Icc.mpr (ha_lt j).le, rfl⟩, (ha_memT j.castSucc).2⟩
      · exact ⟨⟨a j.succ, right_mem_Icc.mpr (ha_lt j).le, rfl⟩, (ha_memT j.succ).2⟩
  -- Case A: self-loop on some interval
  by_cases hloop : ∃ j : Fin N, γ (a j.castSucc) = γ (a j.succ)
  · right
    obtain ⟨j, hj⟩ := hloop
    let f : ℝ → ℂ := fun t => γ (a j.castSucc + t * (a j.succ - a j.castSucc))
    have hlen : 0 < a j.succ - a j.castSucc := sub_pos.mpr (ha_lt j)
    have hf_cont : ContinuousOn f (Icc 0 1) := by
      refine (hγ.continuousOn.mono (hJ_sub_Icc j)).comp (by fun_prop) fun t ht => ?_
      exact ⟨by nlinarith [ht.1, hlen], by nlinarith [ht.2, hlen]⟩
    have hf_loop : f 0 = f 1 := by
      dsimp only [f]; simp [hj]
    have hf_inj : InjOn f (Ico 0 1) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁pos
      · rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂pos
        · rfl
        · exfalso
          have hmem : a j.castSucc + t₂ * (a j.succ - a j.castSucc) ∈ I j :=
            ⟨by nlinarith, by nlinarith [ht₂.2]⟩
          have hV : γ (a j.castSucc) ∈ Vertices γ := (ha_memT j.castSucc).2
          dsimp only [f] at heq
          rw [zero_mul, add_zero] at heq
          exact hI_avoid j _ hmem (heq ▸ hV)
      · rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂pos
        · exfalso
          have hmem : a j.castSucc + t₁ * (a j.succ - a j.castSucc) ∈ I j :=
            ⟨by nlinarith, by nlinarith [ht₁.2]⟩
          have hV : γ (a j.castSucc) ∈ Vertices γ := (ha_memT j.castSucc).2
          dsimp only [f] at heq
          rw [zero_mul, add_zero] at heq
          exact hI_avoid j _ hmem (heq.symm ▸ hV)
        · have h1 : a j.castSucc + t₁ * (a j.succ - a j.castSucc) ∈ I j :=
            ⟨by nlinarith, by nlinarith [ht₁.2]⟩
          have h2 : a j.castSucc + t₂ * (a j.succ - a j.castSucc) ∈ I j :=
            ⟨by nlinarith, by nlinarith [ht₂.2]⟩
          have := hI_inj j h1 h2 heq
          nlinarith
    have hf_sub : f '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, hJ_sub_Icc j ⟨by nlinarith [ht.1, hlen], by nlinarith [ht.2, hlen]⟩, rfl⟩
    exact ⟨f '' Icc 0 1, hf_sub, homeo_Circle_of_simple_loop hf_cont hf_loop hf_inj⟩
  push Not at hloop
  -- Case B: parallel edges (two distinct arcs with the same pair of endpoints)
  by_cases hpar : ∃ j k : Fin N, e j ≠ e k ∧
      ({γ (a j.castSucc), γ (a j.succ)} : Set ℂ) = {γ (a k.castSucc), γ (a k.succ)}
  · right
    obtain ⟨j, k, hejk, hends⟩ := hpar
    have hdisj_jk : Disjoint (e j) (e k) := (he_eq_or_disj j k).resolve_left hejk
    let p₀ : ℝ → ℂ := fun t => γ (a j.castSucc + t * (a j.succ - a j.castSucc))
    let p₁ : ℝ → ℂ :=
      if γ (a k.castSucc) = γ (a j.succ) then
        fun t => γ (a k.castSucc + t * (a k.succ - a k.castSucc))
      else
        fun t => γ (a k.succ - t * (a k.succ - a k.castSucc))
    have hlenj : 0 < a j.succ - a j.castSucc := sub_pos.mpr (ha_lt j)
    have hlenk : 0 < a k.succ - a k.castSucc := sub_pos.mpr (ha_lt k)
    have hp₀_cont : ContinuousOn p₀ (Icc 0 1) :=
      (hγ.continuousOn.mono (hJ_sub_Icc j)).comp (by fun_prop) fun t ht =>
        ⟨by nlinarith [ht.1, hlenj], by nlinarith [ht.2, hlenj]⟩
    have hp₁_cont : ContinuousOn p₁ (Icc 0 1) := by
      dsimp only [p₁]
      split_ifs
      · exact (hγ.continuousOn.mono (hJ_sub_Icc k)).comp (by fun_prop) fun t ht =>
          ⟨by nlinarith [ht.1, hlenk], by nlinarith [ht.2, hlenk]⟩
      · exact (hγ.continuousOn.mono (hJ_sub_Icc k)).comp (by fun_prop) fun t ht =>
          ⟨by nlinarith [ht.2, hlenk], by nlinarith [ht.1, hlenk]⟩
    have hp₀_0 : p₀ 0 = γ (a j.castSucc) := by simp [p₀]
    have hp₀_1 : p₀ 1 = γ (a j.succ) := by simp [p₀]
    have hk_cases : (γ (a k.castSucc) = γ (a j.succ) ∧ γ (a k.succ) = γ (a j.castSucc)) ∨
        (γ (a k.castSucc) = γ (a j.castSucc) ∧ γ (a k.succ) = γ (a j.succ)) := by
      have h1 : γ (a k.castSucc) ∈ ({γ (a j.castSucc), γ (a j.succ)} : Set ℂ) := by
        rw [hends]; exact Or.inl rfl
      have h2 : γ (a k.succ) ∈ ({γ (a j.castSucc), γ (a j.succ)} : Set ℂ) := by
        rw [hends]; exact Or.inr rfl
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact False.elim (hloop k (h1.trans h2.symm))
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact False.elim (hloop k (h1.trans h2.symm))
    have hp₁_0 : p₁ 0 = γ (a j.succ) := by
      dsimp only [p₁]
      split_ifs with h
      · simpa using h
      · rcases hk_cases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (h h1)
        · simpa using h2
    have hp₁_1 : p₁ 1 = γ (a j.castSucc) := by
      dsimp only [p₁]
      split_ifs with h
      · rcases hk_cases with ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa using h2
        · exact False.elim (hloop j (h1.symm.trans h))
      · rcases hk_cases with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (h h1)
        · simpa using h1
    have hp₀_img : p₀ '' Ioo 0 1 = e j := by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1, hlenj], by nlinarith [ht.2, hlenj]⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(x - a j.castSucc) / (a j.succ - a j.castSucc),
          ⟨div_pos (sub_pos.mpr hx.1) hlenj, (div_lt_one hlenj).mpr (by linarith [hx.2])⟩, ?_⟩
        dsimp only [p₀]; rw [div_mul_cancel₀ _ hlenj.ne']; ring_nf
    have hp₁_img : p₁ '' Ioo 0 1 = e k := by
      dsimp only [p₁]
      split_ifs
      · ext z; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1, hlenk], by nlinarith [ht.2, hlenk]⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(x - a k.castSucc) / (a k.succ - a k.castSucc),
            ⟨div_pos (sub_pos.mpr hx.1) hlenk, (div_lt_one hlenk).mpr (by linarith [hx.2])⟩, ?_⟩
          dsimp only; rw [div_mul_cancel₀ _ hlenk.ne']; ring_nf
      · ext z; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.2, hlenk], by nlinarith [ht.1, hlenk]⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(a k.succ - x) / (a k.succ - a k.castSucc),
            ⟨div_pos (sub_pos.mpr hx.2) hlenk, (div_lt_one hlenk).mpr (by linarith [hx.1])⟩, ?_⟩
          dsimp only; rw [div_mul_cancel₀ _ hlenk.ne']; ring_nf
    have hp₀_inj : InjOn p₀ (Ioo 0 1) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have := hI_inj j ⟨by nlinarith [ht₁.1, hlenj], by nlinarith [ht₁.2, hlenj]⟩
        ⟨by nlinarith [ht₂.1, hlenj], by nlinarith [ht₂.2, hlenj]⟩ heq
      nlinarith
    have hp₁_inj : InjOn p₁ (Ioo 0 1) := by
      dsimp only [p₁]
      split_ifs
      · intro t₁ ht₁ t₂ ht₂ heq
        have := hI_inj k ⟨by nlinarith [ht₁.1, hlenk], by nlinarith [ht₁.2, hlenk]⟩
          ⟨by nlinarith [ht₂.1, hlenk], by nlinarith [ht₂.2, hlenk]⟩ heq
        nlinarith
      · intro t₁ ht₁ t₂ ht₂ heq
        have := hI_inj k ⟨by nlinarith [ht₁.2, hlenk], by nlinarith [ht₁.1, hlenk]⟩
          ⟨by nlinarith [ht₂.2, hlenk], by nlinarith [ht₂.1, hlenk]⟩ heq
        nlinarith
    let ps : Fin 2 → ℝ → ℂ := ![p₀, p₁]
    let vs : Fin 2 → ℂ := ![γ (a j.castSucc), γ (a j.succ)]
    have hjoin : ∀ (i : ℕ) (hi : i + 1 < 2), ps ⟨i, by omega⟩ 1 = ps ⟨i + 1, hi⟩ 0 := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hp₀_1.trans hp₁_0.symm
    let f := concatArcs (by norm_num : 0 < 2) ps
    have hf_cont : ContinuousOn f (Icc 0 1) :=
      concatArcs_continuousOn (by norm_num) ps (fun i => by fin_cases i <;> assumption) hjoin
    have hf_loop : f 0 = f 1 := by
      have h0 := concatArcs_at_grid (by norm_num : 0 < 2) ps hjoin ⟨0, by norm_num⟩
      have h1 := concatArcs_at_grid (by norm_num : 0 < 2) ps hjoin ⟨2, by norm_num⟩
      simp only [Nat.cast_zero, zero_div, show (0 : ℕ) < 2 by norm_num, ↓reduceDIte] at h0
      simp only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0),
        show ¬ (2 : ℕ) < 2 by norm_num, ↓reduceDIte] at h1
      change concatArcs _ ps 0 = concatArcs _ ps 1
      rw [h0, h1]
      exact hp₀_0.trans hp₁_1.symm
    have hf_inj : InjOn f (Ico 0 1) := by
      refine concatArcs_injOn_Ico (by norm_num) ps (Vertices γ) vs ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro a₁ a₂ ha
        fin_cases a₁ <;> fin_cases a₂
        · rfl
        · exact False.elim (hloop j ha)
        · exact False.elim (hloop j ha.symm)
        · rfl
      · intro i; fin_cases i
        · exact (ha_memT j.castSucc).2
        · exact (ha_memT j.succ).2
      · intro i; fin_cases i <;> [exact hp₀_0; exact hp₁_0]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact hp₀_1
      · intro i; fin_cases i <;> [exact hp₀_inj; exact hp₁_inj]
      · intro i; fin_cases i
        · change Disjoint (p₀ '' Ioo 0 1) (Vertices γ); rw [hp₀_img]; exact he_disjV j
        · change Disjoint (p₁ '' Ioo 0 1) (Vertices γ); rw [hp₁_img]; exact he_disjV k
      · intro i₁ i₂ hne
        fin_cases i₁ <;> fin_cases i₂
        · exact False.elim (hne rfl)
        · change Disjoint (p₀ '' Ioo 0 1) (p₁ '' Ioo 0 1); rw [hp₀_img, hp₁_img]; exact hdisj_jk
        · change Disjoint (p₁ '' Ioo 0 1) (p₀ '' Ioo 0 1); rw [hp₀_img, hp₁_img]; exact hdisj_jk.symm
        · exact False.elim (hne rfl)
    have hf_sub : f '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
      rw [concatArcs_image_Icc (by norm_num) ps hjoin]
      rintro z hz
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hz
      fin_cases i
      · exact ⟨_, hJ_sub_Icc j ⟨by nlinarith [ht.1, hlenj], by nlinarith [ht.2, hlenj]⟩, rfl⟩
      · dsimp only [ps, Matrix.cons_val_one, p₁]
        split_ifs
        · exact ⟨_, hJ_sub_Icc k ⟨by nlinarith [ht.1, hlenk], by nlinarith [ht.2, hlenk]⟩, rfl⟩
        · exact ⟨_, hJ_sub_Icc k ⟨by nlinarith [ht.2, hlenk], by nlinarith [ht.1, hlenk]⟩, rfl⟩
    exact ⟨f '' Icc 0 1, hf_sub, homeo_Circle_of_simple_loop hf_cont hf_loop hf_inj⟩
  push Not at hpar
  -- Now build the finite simple graph G on V_sub := {q // q ∈ Vertices γ}
  let V_sub := {q : ℂ // q ∈ Vertices γ}
  have : Fintype V_sub := hV_fin.fintype
  let vtx : Fin (N + 1) → V_sub := fun i => ⟨γ (a i), (ha_memT i).2⟩
  let uV : Fin N → V_sub := fun j => vtx j.castSucc
  let vV : Fin N → V_sub := fun j => vtx j.succ
  have huv_ne : ∀ j : Fin N, uV j ≠ vV j := fun j h => hloop j (congrArg Subtype.val h)
  have hvtx_surj : ∀ x : V_sub, ∃ i : Fin (N + 1), vtx i = x := by
    intro x
    obtain ⟨t, ht, hγt⟩ := vertices_subset_image γ x.2
    obtain ⟨i, rfl⟩ := (ha_range t ht).mp (hγt.symm ▸ x.2)
    exact ⟨i, Subtype.ext hγt⟩
  let G : SimpleGraph V_sub :=
    { Adj := fun x y => ∃ j : Fin N, (uV j = x ∧ vV j = y) ∨ (uV j = y ∧ vV j = x)
      symm := ⟨fun _ _ ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
      loopless := ⟨fun _ ⟨j, hj⟩ => by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact huv_ne j (h1.trans h2.symm)⟩ }
  have hG_conn : G.Connected := by
    have : Nonempty V_sub := ⟨vtx ⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hreach0 : ∀ i : Fin (N + 1), G.Reachable (vtx ⟨0, by omega⟩) (vtx i) := by
      intro ⟨n, hn⟩
      induction n with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        have hprev := ih (by omega)
        have hadj : G.Adj (vtx ⟨n, by omega⟩) (vtx ⟨n + 1, hn⟩) :=
          ⟨⟨n, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact hprev.trans hadj.reachable
    obtain ⟨ix, rfl⟩ := hvtx_surj x
    obtain ⟨iy, rfl⟩ := hvtx_surj y
    exact (hreach0 ix).symm.trans (hreach0 iy)
  have he_iff_sym2 : ∀ j k : Fin N, e j = e k ↔ s(uV j, vV j) = s(uV k, vV k) := by
    intro j k
    constructor
    · intro heq
      have hcl := congrArg (fun S => closure S ∩ Vertices γ) heq
      rw [hcl_inter_V j, hcl_inter_V k] at hcl
      have h1 : γ (a j.castSucc) ∈ ({γ (a k.castSucc), γ (a k.succ)} : Set ℂ) := by
        rw [← hcl]; exact Or.inl rfl
      have h2 : γ (a j.succ) ∈ ({γ (a k.castSucc), γ (a k.succ)} : Set ℂ) := by
        rw [← hcl]; exact Or.inr rfl
      rw [Sym2.eq_iff]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact False.elim (hloop j (h1.trans h2.symm))
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact False.elim (hloop j (h1.trans h2.symm))
    · intro hsym
      rw [Sym2.eq_iff] at hsym
      have hends : ({γ (a j.castSucc), γ (a j.succ)} : Set ℂ) = {γ (a k.castSucc), γ (a k.succ)} := by
        change ({(uV j).1, (vV j).1} : Set ℂ) = {(uV k).1, (vV k).1}
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [congrArg Subtype.val h1, congrArg Subtype.val h2]
        · rw [congrArg Subtype.val h1, congrArg Subtype.val h2, Set.pair_comm]
      by_contra hne
      exact hpar j k hne hends
  have hparam_exists : ∀ x y : V_sub, G.Adj x y →
      ∃ p : ℝ → ℂ, ContinuousOn p (Icc 0 1) ∧ InjOn p (Ioo 0 1) ∧
        p 0 = x.1 ∧ p 1 = y.1 ∧
        (∃ j : Fin N, s(uV j, vV j) = s(x, y) ∧ p '' Ioo 0 1 = e j ∧ p '' Icc 0 1 = e j ∪ {x.1, y.1}) := by
    intro x y ⟨j, hj⟩
    have hlen : 0 < a j.succ - a j.castSucc := sub_pos.mpr (ha_lt j)
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let p : ℝ → ℂ := fun t => γ (a j.castSucc + t * (a j.succ - a j.castSucc))
      have hp_img_ioo : p '' Ioo 0 1 = e j := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1, hlen], by nlinarith [ht.2, hlen]⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(w - a j.castSucc) / (a j.succ - a j.castSucc),
            ⟨div_pos (sub_pos.mpr hw.1) hlen, (div_lt_one hlen).mpr (by linarith [hw.2])⟩, ?_⟩
          dsimp only [p]; rw [div_mul_cancel₀ _ hlen.ne']; ring_nf
      have hp_img_icc : p '' Icc 0 1 = e j ∪ {(uV j).1, (vV j).1} := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inr (Or.inl (by simp [p, uV, vtx]))
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · exact Or.inr (Or.inr (by simp [p, vV, vtx]))
            · exact Or.inl (hp_img_ioo ▸ ⟨t, ⟨h1, h2⟩, rfl⟩)
        · rintro (hz | (rfl | rfl))
          · obtain ⟨t, ht, rfl⟩ := hp_img_ioo ▸ hz
            exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
          · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [p, uV, vtx]⟩
          · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [p, vV, vtx]⟩
      refine ⟨p, (hγ.continuousOn.mono (hJ_sub_Icc j)).comp (by fun_prop) fun t ht =>
          ⟨by nlinarith [ht.1, hlen], by nlinarith [ht.2, hlen]⟩,
        fun t₁ ht₁ t₂ ht₂ heq => by
          have := hI_inj j ⟨by nlinarith [ht₁.1, hlen], by nlinarith [ht₁.2, hlen]⟩
            ⟨by nlinarith [ht₂.1, hlen], by nlinarith [ht₂.2, hlen]⟩ heq
          nlinarith,
        by simp [p, uV, vtx], by simp [p, vV, vtx], j, rfl, hp_img_ioo, hp_img_icc⟩
    · let p : ℝ → ℂ := fun t => γ (a j.succ - t * (a j.succ - a j.castSucc))
      have hp_img_ioo : p '' Ioo 0 1 = e j := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.2, hlen], by nlinarith [ht.1, hlen]⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(a j.succ - w) / (a j.succ - a j.castSucc),
            ⟨div_pos (sub_pos.mpr hw.2) hlen, (div_lt_one hlen).mpr (by linarith [hw.1])⟩, ?_⟩
          dsimp only [p]; rw [div_mul_cancel₀ _ hlen.ne']; ring_nf
      have hp_img_icc : p '' Icc 0 1 = e j ∪ {(vV j).1, (uV j).1} := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inr (Or.inl (by simp [p, vV, vtx]))
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · exact Or.inr (Or.inr (by simp [p, uV, vtx]))
            · exact Or.inl (hp_img_ioo ▸ ⟨t, ⟨h1, h2⟩, rfl⟩)
        · rintro (hz | (rfl | rfl))
          · obtain ⟨t, ht, rfl⟩ := hp_img_ioo ▸ hz
            exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
          · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [p, vV, vtx]⟩
          · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [p, uV, vtx]⟩
      refine ⟨p, (hγ.continuousOn.mono (hJ_sub_Icc j)).comp (by fun_prop) fun t ht =>
          ⟨by nlinarith [ht.2, hlen], by nlinarith [ht.1, hlen]⟩,
        fun t₁ ht₁ t₂ ht₂ heq => by
          have := hI_inj j ⟨by nlinarith [ht₁.2, hlen], by nlinarith [ht₁.1, hlen]⟩
            ⟨by nlinarith [ht₂.2, hlen], by nlinarith [ht₂.1, hlen]⟩ heq
          nlinarith,
        by simp [p, vV, vtx], by simp [p, uV, vtx], j, Sym2.eq_swap, hp_img_ioo, hp_img_icc⟩
  choose param hparam_cont hparam_inj hparam_0 hparam_1 hparam_arc using hparam_exists
  -- Case C: G has a cycle
  by_cases hacyc : G.IsAcyclic
  swap
  · right
    unfold SimpleGraph.IsAcyclic at hacyc
    push Not at hacyc
    obtain ⟨w, c, hc⟩ := hacyc
    let M := c.length
    have hM_pos : 0 < M := by
      cases c with
      | nil => exact False.elim (hc.ne_nil rfl)
      | cons _ _ => simp [M]
    let ps : Fin M → ℝ → ℂ := fun i =>
      param (c.getVert i.val) (c.getVert (i.val + 1)) (c.adj_getVert_succ i.isLt)
    let vs : Fin M → ℂ := fun i => (c.getVert i.val).1
    have hjoin : ∀ (i : ℕ) (hi : i + 1 < M), ps ⟨i, by omega⟩ 1 = ps ⟨i + 1, hi⟩ 0 := by
      intro i hi
      dsimp only [ps]
      rw [hparam_1, hparam_0]
    let f := concatArcs hM_pos ps
    have hf_cont : ContinuousOn f (Icc 0 1) :=
      concatArcs_continuousOn hM_pos ps (fun i => hparam_cont _ _ _) hjoin
    have hf_loop : f 0 = f 1 := by
      have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
      have h0 := concatArcs_at_grid hM_pos ps hjoin ⟨0, by omega⟩
      have h1 := concatArcs_at_grid hM_pos ps hjoin ⟨M, by omega⟩
      simp only [Nat.cast_zero, zero_div, hM_pos, ↓reduceDIte] at h0
      simp only [div_self hM_ne, lt_irrefl, ↓reduceDIte] at h1
      change concatArcs hM_pos ps 0 = concatArcs hM_pos ps 1
      rw [h0, h1]
      dsimp only [ps]
      rw [hparam_0, hparam_1]
      have hlen_eq : M - 1 + 1 = c.length := by omega
      rw [hlen_eq, c.getVert_zero, c.getVert_length]
    have hvs_inj : Function.Injective vs := by
      intro i₁ i₂ heq
      have hveq : c.getVert i₁.val = c.getVert i₂.val := Subtype.ext heq
      have hnodup : c.support.tail.Nodup := hc.support_nodup
      have hsupp_len : c.support.length = M + 1 := c.length_support
      have htail_len : c.support.tail.length = M := by
        rw [List.length_tail, hsupp_len]; omega
      have hget_tail : ∀ k : Fin M, c.support.tail[k.val]'(by omega) = c.getVert (k.val + 1) := by
        intro k
        rw [List.getElem_tail, SimpleGraph.Walk.support_getElem_eq_getVert]
      by_cases h10 : i₁.val = 0
      · by_cases h20 : i₂.val = 0
        · exact Fin.ext (by omega)
        · exfalso
          have h2_lt : i₂.val - 1 < M := by omega
          have hM_lt : M - 1 < M := by omega
          have hidx_ne : i₂.val - 1 ≠ M - 1 := by omega
          have heq_tail : c.support.tail[i₂.val - 1]'(by omega) = c.support.tail[M - 1]'(by omega) := by
            rw [hget_tail ⟨i₂.val - 1, h2_lt⟩, hget_tail ⟨M - 1, hM_lt⟩]
            have e1 : i₂.val - 1 + 1 = i₂.val := by omega
            have e2 : M - 1 + 1 = c.length := by omega
            rw [e1, e2, c.getVert_length, ← hveq, h10, c.getVert_zero]
          exact hidx_ne ((hnodup.getElem_inj_iff (i := i₂.val - 1) (j := M - 1)).mp heq_tail)
      · by_cases h20 : i₂.val = 0
        · exfalso
          have h1_lt : i₁.val - 1 < M := by omega
          have hM_lt : M - 1 < M := by omega
          have hidx_ne : i₁.val - 1 ≠ M - 1 := by omega
          have heq_tail : c.support.tail[i₁.val - 1]'(by omega) = c.support.tail[M - 1]'(by omega) := by
            rw [hget_tail ⟨i₁.val - 1, h1_lt⟩, hget_tail ⟨M - 1, hM_lt⟩]
            have e1 : i₁.val - 1 + 1 = i₁.val := by omega
            have e2 : M - 1 + 1 = c.length := by omega
            rw [e1, e2, c.getVert_length, hveq, h20, c.getVert_zero]
          exact hidx_ne ((hnodup.getElem_inj_iff (i := i₁.val - 1) (j := M - 1)).mp heq_tail)
        · have h1_lt : i₁.val - 1 < M := by omega
          have h2_lt : i₂.val - 1 < M := by omega
          have heq_tail : c.support.tail[i₁.val - 1]'(by omega) = c.support.tail[i₂.val - 1]'(by omega) := by
            rw [hget_tail ⟨i₁.val - 1, h1_lt⟩, hget_tail ⟨i₂.val - 1, h2_lt⟩]
            have e1 : i₁.val - 1 + 1 = i₁.val := by omega
            have e2 : i₂.val - 1 + 1 = i₂.val := by omega
            rw [e1, e2, hveq]
          have hv : i₁.val - 1 = i₂.val - 1 :=
            (hnodup.getElem_inj_iff (i := i₁.val - 1) (j := i₂.val - 1)).mp heq_tail
          exact Fin.ext (by omega)
    have hf_inj : InjOn f (Ico 0 1) := by
      refine concatArcs_injOn_Ico hM_pos ps (Vertices γ) vs hvs_inj
        (fun i => (c.getVert i.val).2) (fun i => hparam_0 _ _ _)
        (fun i hi => hparam_1 _ _ _) (fun i => hparam_inj _ _ _) ?_ ?_
      · intro i
        obtain ⟨j, _, hj_ioo, _⟩ := hparam_arc (c.getVert i.val) (c.getVert (i.val + 1)) (c.adj_getVert_succ i.isLt)
        change Disjoint (param _ _ _ '' Ioo 0 1) (Vertices γ)
        rw [hj_ioo]
        exact he_disjV j
      · intro i₁ i₂ hne
        obtain ⟨j₁, hsym₁, hj₁_ioo, _⟩ :=
          hparam_arc (c.getVert i₁.val) (c.getVert (i₁.val + 1)) (c.adj_getVert_succ i₁.isLt)
        obtain ⟨j₂, hsym₂, hj₂_ioo, _⟩ :=
          hparam_arc (c.getVert i₂.val) (c.getVert (i₂.val + 1)) (c.adj_getVert_succ i₂.isLt)
        change Disjoint (param _ _ _ '' Ioo 0 1) (param _ _ _ '' Ioo 0 1)
        rw [hj₁_ioo, hj₂_ioo]
        refine (he_eq_or_disj j₁ j₂).resolve_left fun heq => hne ?_
        have hsym_eq : s(c.getVert i₁.val, c.getVert (i₁.val + 1)) =
            s(c.getVert i₂.val, c.getVert (i₂.val + 1)) := by
          rw [← hsym₁, ← hsym₂]
          exact (he_iff_sym2 j₁ j₂).mp heq
        have hedges_len : c.edges.length = M := c.length_edges
        have he1 : c.edges[i₁.val]'(by omega) = s(c.getVert i₁.val, c.getVert (i₁.val + 1)) :=
          c.getElem_edges (by omega)
        have he2 : c.edges[i₂.val]'(by omega) = s(c.getVert i₂.val, c.getVert (i₂.val + 1)) :=
          c.getElem_edges (by omega)
        have he_eq : c.edges[i₁.val]'(by omega) = c.edges[i₂.val]'(by omega) := by
          rw [he1, he2, hsym_eq]
        exact Fin.ext ((hc.edges_nodup.getElem_inj_iff (i := i₁.val) (j := i₂.val)).mp he_eq)
    have hf_sub : f '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
      rw [concatArcs_image_Icc hM_pos ps hjoin]
      rintro z hz
      obtain ⟨i, hz⟩ := mem_iUnion.mp hz
      obtain ⟨j, _, _, hj_icc⟩ :=
        hparam_arc (c.getVert i.val) (c.getVert (i.val + 1)) (c.adj_getVert_succ i.isLt)
      change z ∈ param _ _ _ '' Icc 0 1 at hz
      rw [hj_icc] at hz
      rw [himg_eq_union]
      rcases hz with hz | (rfl | rfl)
      · exact Or.inr (mem_iUnion.mpr ⟨j, hz⟩)
      · exact Or.inl (c.getVert i.val).2
      · exact Or.inl (c.getVert (i.val + 1)).2
    exact ⟨f '' Icc 0 1, hf_sub, homeo_Circle_of_simple_loop hf_cont hf_loop hf_inj⟩
  -- Case D: G is a finite connected tree!
  left
  have htree : G.IsTree := ⟨hG_conn, hacyc⟩
  -- Define firstNbr on the tree
  let firstNbr (x y : V_sub) (hy : y ≠ x) : V_sub :=
    ((htree.existsUnique_path x y).choose).snd
  have hfirstNbr_adj : ∀ x y (hy : y ≠ x), G.Adj x (firstNbr x y hy) := by
    intro x y hy
    let p := (htree.existsUnique_path x y).choose
    exact p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hy.symm)
  have hfirstNbr_of_adj : ∀ x y (hadj : G.Adj x y), firstNbr x y hadj.ne.symm = y := by
    intro x y hadj
    let p := (htree.existsUnique_path x y).choose
    let q : G.Walk x y := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [q, hadj.ne]
    have hpq : p = q := (htree.existsUnique_path x y).unique (htree.existsUnique_path x y).choose_spec.1 hq_path
    change p.snd = y
    rw [hpq]
    rfl
  have hfirstNbr_eq_of_adj : ∀ x y z (hy : y ≠ x) (hz : z ≠ x), G.Adj y z →
      firstNbr x y hy = firstNbr x z hz := by
    intro x y z hy hz hadj
    let py := (htree.existsUnique_path x y).choose
    have hpy : py.IsPath := (htree.existsUnique_path x y).choose_spec.1
    let pz := (htree.existsUnique_path x z).choose
    have hpz : pz.IsPath := (htree.existsUnique_path x z).choose_spec.1
    by_cases hzmem : z ∈ py.support
    · let q := py.takeUntil z hzmem
      have hq : q.IsPath := hpy.takeUntil hzmem
      have hpz_eq : pz = q := (htree.existsUnique_path x z).unique hpz hq
      change py.snd = pz.snd
      rw [hpz_eq]
      exact (SimpleGraph.Walk.snd_takeUntil hz py hzmem).symm
    · let q := py.concat hadj
      have hq : q.IsPath := hpy.concat hzmem hadj
      have hpz_eq : pz = q := (htree.existsUnique_path x z).unique hpz hq
      change py.snd = pz.snd
      rw [hpz_eq]
      dsimp only [q]
      cases py with
      | nil => exact False.elim (hy rfl)
      | cons hhead tail => simp [SimpleGraph.Walk.concat_cons]
  let branch (x : V_sub) (j : Fin N) : V_sub :=
    if h1 : uV j = x then vV j else firstNbr x (uV j) h1
  have hbranch_adj : ∀ x j, G.Adj x (branch x j) := by
    intro x j
    dsimp only [branch]
    split_ifs with h1
    · exact ⟨j, Or.inl ⟨h1, rfl⟩⟩
    · exact hfirstNbr_adj x (uV j) h1
  have hbranch_of_u : ∀ x j, uV j = x → branch x j = vV j := by
    intro x j h; dsimp only [branch]; rw [dif_pos h]
  have hbranch_of_v : ∀ x j, vV j = x → branch x j = uV j := by
    intro x j h
    have h1 : uV j ≠ x := fun h' => huv_ne j (h'.trans h.symm)
    dsimp only [branch]
    rw [dif_neg h1]
    exact hfirstNbr_of_adj x (uV j) ⟨j, Or.inr ⟨rfl, h⟩⟩
  have hbranch_of_u_ne : ∀ x j (hu : uV j ≠ x), branch x j = firstNbr x (uV j) hu := by
    intro x j h; dsimp only [branch]; rw [dif_neg h]
  have hbranch_of_v_ne : ∀ x j (hv : vV j ≠ x), branch x j = firstNbr x (vV j) hv := by
    intro x j hv
    by_cases hu : uV j = x
    · rw [hbranch_of_u x j hu]
      exact (hfirstNbr_of_adj x (vV j) ⟨j, Or.inl ⟨hu, rfl⟩⟩).symm
    · rw [hbranch_of_u_ne x j hu]
      exact hfirstNbr_eq_of_adj x (uV j) (vV j) hu hv ⟨j, Or.inl ⟨rfl, rfl⟩⟩
  let Paired (x y₁ y₂ : V_sub) : Prop :=
    y₁ ≠ y₂ ∧ ∃ (j : Fin N) (hj : j.val + 1 < N),
      vV j = x ∧
      ((branch x j = y₁ ∧ branch x ⟨j.val + 1, hj⟩ = y₂) ∨
       (branch x j = y₂ ∧ branch x ⟨j.val + 1, hj⟩ = y₁))
  have hpaired_symm : ∀ x y₁ y₂, Paired x y₁ y₂ → Paired x y₂ y₁ := by
    rintro x y₁ y₂ ⟨hne, j, hj, hvx, hcases⟩
    exact ⟨hne.symm, j, hj, hvx, hcases.symm⟩
  have hpaired_unique : ∀ x y y₁ y₂, Paired x y y₁ → Paired x y y₂ → y₁ = y₂ := by
    intro x y y₁ y₂ ⟨hny₁, j₁, hj₁, hvx₁, hcases₁⟩ ⟨hny₂, j₂, hj₂, hvx₂, hcases₂⟩
    have hj₁_succ : uV ⟨j₁.val + 1, hj₁⟩ = x := hvx₁
    have hj₂_succ : uV ⟨j₂.val + 1, hj₂⟩ = x := hvx₂
    have hside_info : ∀ (j : Fin N) (hj : j.val + 1 < N) (hvx : vV j = x) (ya yb : V_sub),
        ((branch x j = ya ∧ branch x ⟨j.val + 1, hj⟩ = yb) ∨
         (branch x j = yb ∧ branch x ⟨j.val + 1, hj⟩ = ya)) →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∃ j_a j_b : Fin N,
            s(uV j_a, vV j_a) = s(x, ya) ∧ s(uV j_b, vV j_b) = s(x, yb) ∧
            ((a j.succ = a j_a.castSucc ∧ σ = 1) ∨ (a j.succ = a j_a.succ ∧ σ = -1)) ∧
            ((a j.succ = a j_b.castSucc ∧ -σ = 1) ∨ (a j.succ = a j_b.succ ∧ -σ = -1)) := by
      intro j hj hvx ya yb hcases
      have hbrL : branch x j = uV j := hbranch_of_v x j hvx
      have hbrR : branch x ⟨j.val + 1, hj⟩ = vV ⟨j.val + 1, hj⟩ := hbranch_of_u x ⟨j.val + 1, hj⟩ hvx
      rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · refine ⟨-1, Or.inr rfl, j, ⟨j.val + 1, hj⟩, ?_, ?_, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, by norm_num⟩⟩
        · rw [hvx, ← hbrL, hL, Sym2.eq_swap]
        · have hu' : uV ⟨j.val + 1, hj⟩ = x := hvx
          rw [hu', ← hbrR, hR]
      · refine ⟨1, Or.inl rfl, ⟨j.val + 1, hj⟩, j, ?_, ?_, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
        · have hu' : uV ⟨j.val + 1, hj⟩ = x := hvx
          rw [hu', ← hbrR, hR]
        · rw [hvx, ← hbrL, hL, Sym2.eq_swap]
    obtain ⟨σ₁, hσ₁, ja₁, jb₁, hsym_a₁, hsym_b₁, hpos_a₁, hpos_b₁⟩ :=
      hside_info j₁ hj₁ hvx₁ y y₁ hcases₁
    obtain ⟨σ₂, hσ₂, ja₂, jb₂, hsym_a₂, hsym_b₂, hpos_a₂, hpos_b₂⟩ :=
      hside_info j₂ hj₂ hvx₂ y y₂ hcases₂
    have hea_eq : e ja₁ = e ja₂ := (he_iff_sym2 ja₁ ja₂).mpr (hsym_a₁.trans hsym_a₂.symm)
    have ht₁_eq : γ (a j₁.succ) = x.1 := congrArg Subtype.val hvx₁
    have ht₂_eq : γ (a j₂.succ) = x.1 := congrArg Subtype.val hvx₂
    have hint_same : HalfBranchIntersects γ (a j₁.succ) σ₁ (a j₂.succ) σ₂ :=
      halfBranchIntersects_of_same_arc (ha_lt ja₁) (ha_lt ja₂)
        (hγ.continuousOn.mono (hJ_sub_Icc ja₁)) (hγ.continuousOn.mono (hJ_sub_Icc ja₂))
        (hI_inj ja₂) hea_eq (hloop ja₂)
        ⟨fun hm => Set.disjoint_left.mp (he_disjV ja₂) hm (ha_memT ja₂.castSucc).2,
         fun hm => Set.disjoint_left.mp (he_disjV ja₂) hm (ha_memT ja₂.succ).2⟩
        hpos_a₁ hpos_a₂ (ht₁_eq.trans ht₂_eq.symm)
    obtain ⟨_, hpairB⟩ :=
      halfBranch_coincidence_and_pairing
        (hγ (a j₁.succ) (ha_memT j₁.succ).1) (not_eventuallyEq_const hγ hnc (ha_memT j₁.succ).1) hσ₁
        (hγ (a j₂.succ) (ha_memT j₂.succ).1) (not_eventuallyEq_const hγ hnc (ha_memT j₂.succ).1) hσ₂
        (ht₁_eq.trans ht₂_eq.symm) hint_same
    have hdisj_side : ∀ {t s₁ s₂ : ℝ} {k₁ k₂ : Fin N},
        ((t = a k₁.castSucc ∧ s₁ = 1) ∨ (t = a k₁.succ ∧ s₁ = -1)) →
        ((t = a k₂.castSucc ∧ s₂ = 1) ∨ (t = a k₂.succ ∧ s₂ = -1)) →
        Disjoint (e k₁) (e k₂) → ¬ HalfBranchIntersects γ t s₁ t s₂ := by
      intro t s₁ s₂ k₁ k₂ hp₁ hp₂ hdisj hint'
      let ε := min (a k₁.succ - a k₁.castSucc) (a k₂.succ - a k₂.castSucc)
      have hε : 0 < ε := lt_min (sub_pos.mpr (ha_lt k₁)) (sub_pos.mpr (ha_lt k₂))
      obtain ⟨u, hu, v, hv, huv⟩ := hint' ε hε
      have hu_in : t + s₁ * u ∈ I k₁ := by
        rcases hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by linarith [hu.1], by linarith [hu.2, min_le_left (a k₁.succ - a k₁.castSucc) (a k₂.succ - a k₂.castSucc)]⟩
        · exact ⟨by linarith [hu.2, min_le_left (a k₁.succ - a k₁.castSucc) (a k₂.succ - a k₂.castSucc)], by linarith [hu.1]⟩
      have hv_in : t + s₂ * v ∈ I k₂ := by
        rcases hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by linarith [hv.1], by linarith [hv.2, min_le_right (a k₁.succ - a k₁.castSucc) (a k₂.succ - a k₂.castSucc)]⟩
        · exact ⟨by linarith [hv.2, min_le_right (a k₁.succ - a k₁.castSucc) (a k₂.succ - a k₂.castSucc)], by linarith [hv.1]⟩
      exact Set.disjoint_left.mp hdisj ⟨_, hu_in, rfl⟩ ⟨_, hv_in, huv.symm⟩
    have hdisj1 : Disjoint (e jb₁) (e ja₁) := by
      refine (he_eq_or_disj jb₁ ja₁).resolve_left fun heq => hny₁ ?_
      have hsym := (he_iff_sym2 jb₁ ja₁).mp heq
      rw [hsym_b₁, hsym_a₁, Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm
      · exfalso
        have hadj : G.Adj x y := ⟨ja₁, by
          have := Sym2.eq_iff.mp hsym_a₁
          rcases this with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨h1', h2'⟩
          · exact Or.inr ⟨h1', h2'⟩⟩
        exact hadj.ne h1
    have hdisj2 : Disjoint (e jb₂) (e ja₂) := by
      refine (he_eq_or_disj jb₂ ja₂).resolve_left fun heq => hny₂ ?_
      have hsym := (he_iff_sym2 jb₂ ja₂).mp heq
      rw [hsym_b₂, hsym_a₂, Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm
      · exfalso
        have hadj : G.Adj x y := ⟨ja₂, by
          have := Sym2.eq_iff.mp hsym_a₂
          rcases this with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨h1', h2'⟩
          · exact Or.inr ⟨h1', h2'⟩⟩
        exact hadj.ne h1
    rcases hpairB with h1 | h2 | h3
    · exact False.elim (hdisj_side hpos_b₁ hpos_a₁ hdisj1 h1)
    · exact False.elim (hdisj_side hpos_b₂ hpos_a₂ hdisj2 h2)
    · let ε := min (a jb₁.succ - a jb₁.castSucc) (a jb₂.succ - a jb₂.castSucc)
      have hε : 0 < ε := lt_min (sub_pos.mpr (ha_lt jb₁)) (sub_pos.mpr (ha_lt jb₂))
      obtain ⟨u, hu, v, hv, huv⟩ := h3 ε hε
      have hu_in : a j₁.succ + -σ₁ * u ∈ I jb₁ := by
        rcases hpos_b₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨by linarith [hu.1], by linarith [hu.2, min_le_left (a jb₁.succ - a jb₁.castSucc) (a jb₂.succ - a jb₂.castSucc)]⟩
        · rw [h1, h2]; exact ⟨by linarith [hu.2, min_le_left (a jb₁.succ - a jb₁.castSucc) (a jb₂.succ - a jb₂.castSucc)], by linarith [hu.1]⟩
      have hv_in : a j₂.succ + -σ₂ * v ∈ I jb₂ := by
        rcases hpos_b₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨by linarith [hv.1], by linarith [hv.2, min_le_right (a jb₁.succ - a jb₁.castSucc) (a jb₂.succ - a jb₂.castSucc)]⟩
        · rw [h1, h2]; exact ⟨by linarith [hv.2, min_le_right (a jb₁.succ - a jb₁.castSucc) (a jb₂.succ - a jb₂.castSucc)], by linarith [hv.1]⟩
      have heq_b : e jb₁ = e jb₂ :=
        (he_eq_or_disj jb₁ jb₂).resolve_right fun hd =>
          Set.disjoint_left.mp hd ⟨_, hu_in, rfl⟩ ⟨_, hv_in, huv.symm⟩
      have hsym := (he_iff_sym2 jb₁ jb₂).mp heq_b
      rw [hsym_b₁, hsym_b₂, Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exfalso
        have hadj : G.Adj x y₁ := ⟨jb₁, by
          have := Sym2.eq_iff.mp hsym_b₁
          rcases this with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨h1', h2'⟩
          · exact Or.inr ⟨h1', h2'⟩⟩
        exact hadj.ne h2.symm
  -- Prove degree(x) ≤ 2 for every vertex x
  have hdeg_le2 : ∀ x : V_sub, G.degree x ≤ 2 := by
    intro x
    let y₀ := branch x ⟨0, hN_pos⟩
    let Sx : Finset V_sub := (G.neighborFinset x).filter fun y => y = y₀ ∨ Paired x y₀ y
    have hSx_le2 : Sx.card ≤ 2 := by
      by_cases hex : ∃ y₁ ∈ Sx, y₁ ≠ y₀
      · obtain ⟨y₁, hy₁_mem, hy₁_ne⟩ := hex
        have hy₁_pair : Paired x y₀ y₁ :=
          ((Finset.mem_filter.mp hy₁_mem).2).resolve_left hy₁_ne
        have hsub : Sx ⊆ {y₀, y₁} := by
          intro y hy
          rcases (Finset.mem_filter.mp hy).2 with rfl | hp
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hpaired_unique x y₀ y y₁ hp hy₁_pair))
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · push Not at hex
        have hsub : Sx ⊆ {y₀} := fun y hy => Finset.mem_singleton.mpr (hex y hy)
        exact le_trans (Finset.card_le_card hsub) (by simp)
    have hbranch_in : ∀ (n : ℕ) (hn : n < N), branch x ⟨n, hn⟩ ∈ Sx := by
      intro n
      induction n with
      | zero =>
        intro hn
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x _).mpr (hbranch_adj x ⟨0, hn⟩), Or.inl rfl⟩
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        let j : Fin N := ⟨n, by omega⟩
        let j' : Fin N := ⟨n + 1, hn⟩
        have hmem_nbr : branch x j' ∈ G.neighborFinset x := (G.mem_neighborFinset x _).mpr (hbranch_adj x j')
        by_cases hsame : branch x j' = branch x j
        · rwa [hsame]
        · have hvx : vV j = x := by
            by_contra hne
            have hu' : uV j' ≠ x := hne
            have h1 := hbranch_of_v_ne x j hne
            have h2 := hbranch_of_u_ne x j' hu'
            apply hsame
            rw [h1, h2]
          have hpair : Paired x (branch x j) (branch x j') :=
            ⟨Ne.symm hsame, j, hn, hvx, Or.inl ⟨rfl, rfl⟩⟩
          rcases (Finset.mem_filter.mp hprev).2 with heq0 | hpair0
          · exact Finset.mem_filter.mpr ⟨hmem_nbr, Or.inr (heq0 ▸ hpair)⟩
          · have heq' : branch x j' = y₀ :=
              hpaired_unique x (branch x j) (branch x j') y₀ hpair (hpaired_symm _ _ _ hpair0)
            exact Finset.mem_filter.mpr ⟨hmem_nbr, Or.inl heq'⟩
    have hnbr_sub : G.neighborFinset x ⊆ Sx := by
      intro y hy
      obtain ⟨j, hj⟩ := (G.mem_neighborFinset x y).mp hy
      have hby : branch x j = y := by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hbranch_of_u x j h1, h2]
        · rw [hbranch_of_v x j h2, h1]
      rw [← hby]
      exact hbranch_in j.val j.isLt
    exact le_trans (Finset.card_le_card hnbr_sub) hSx_le2
  -- Extract a maximal path in the tree G, which must be Hamiltonian!
  have : Nonempty V_sub := ⟨vtx ⟨0, by omega⟩⟩
  have : Nontrivial V_sub := ⟨⟨uV ⟨0, hN_pos⟩, vV ⟨0, hN_pos⟩, huv_ne ⟨0, hN_pos⟩⟩⟩
  obtain ⟨w_start, w_end, p, hp_path, hp_max⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hp_len_pos : 0 < p.length := by
    let q : G.Walk (uV ⟨0, hN_pos⟩) (vV ⟨0, hN_pos⟩) :=
      SimpleGraph.Walk.cons ⟨⟨0, hN_pos⟩, Or.inl ⟨rfl, rfl⟩⟩ SimpleGraph.Walk.nil
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [q, huv_ne ⟨0, hN_pos⟩]
    have hle := hp_max _ _ q hq_path
    change 1 ≤ p.length at hle
    omega
  have hp_closed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support := by
    intro x hx y hadj
    by_contra hynot
    by_cases hx_start : x = w_start
    · subst hx_start
      let p' : G.Walk y w_end := SimpleGraph.Walk.cons hadj.symm p
      have hp'_path : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj.symm p).mpr ⟨hp_path, hynot⟩
      have hle := hp_max y w_end p' hp'_path
      change p.length + 1 ≤ p.length at hle
      omega
    · by_cases hx_end : x = w_end
      · subst hx_end
        let p' : G.Walk w_start y := p.concat hadj
        have hp'_path : p'.IsPath := hp_path.concat hynot hadj
        have hle := hp_max w_start y p' hp'_path
        rw [SimpleGraph.Walk.length_concat] at hle
        omega
      · obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hx
        have hsupp_len : p.support.length = p.length + 1 := p.length_support
        have hi_le : i ≤ p.length := by omega
        have hi_gt0 : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          rw [SimpleGraph.Walk.support_getElem_eq_getVert, p.getVert_zero] at hi_eq
          exact hx_start hi_eq.symm
        have hi_ltlen : i < p.length := by
          by_contra hge
          have hilen : i = p.length := by omega
          subst hilen
          rw [SimpleGraph.Walk.support_getElem_eq_getVert, p.getVert_length] at hi_eq
          exact hx_end hi_eq.symm
        let v_prev := p.getVert (i - 1)
        let v_next := p.getVert (i + 1)
        have hx_gv : p.getVert i = x := by
          rw [← SimpleGraph.Walk.support_getElem_eq_getVert p hi_lt]
          exact hi_eq
        have hadj_prev : G.Adj x v_prev := by
          have := p.adj_getVert_succ (i := i - 1) (by omega)
          have hrew : i - 1 + 1 = i := by omega
          rw [hrew, hx_gv] at this
          exact this.symm
        have hadj_next : G.Adj x v_next := by
          have := p.adj_getVert_succ (i := i) hi_ltlen
          rwa [hx_gv] at this
        have hprev_ne_next : v_prev ≠ v_next := by
          intro h
          have h1 : p.support[i - 1]'(by omega) = p.support[i + 1]'(by omega) := by
            rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
            exact h
          have hv : i - 1 = i + 1 :=
            (hp_path.support_nodup.getElem_inj_iff (i := i - 1) (j := i + 1)).mp h1
          omega
        have hprev_ne_y : v_prev ≠ y := fun h => hynot (h ▸ p.getVert_mem_support (i - 1))
        have hnext_ne_y : v_next ≠ y := fun h => hynot (h ▸ p.getVert_mem_support (i + 1))
        have hsub3 : ({v_prev, v_next, y} : Finset V_sub) ⊆ G.neighborFinset x := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (G.mem_neighborFinset x _).mpr hadj_prev
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact (G.mem_neighborFinset x _).mpr hadj_next
            · rw [Finset.mem_singleton.mp hz]; exact (G.mem_neighborFinset x _).mpr hadj
        have hcard3 : ({v_prev, v_next, y} : Finset V_sub).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnext_ne_y]
          · simp [hprev_ne_next, hprev_ne_y]
        have hdeg3 : 3 ≤ G.degree x := hcard3 ▸ Finset.card_le_card hsub3
        linarith [hdeg_le2 x]
  have hp_all_verts : ∀ z : V_sub, z ∈ p.support := by
    have hwalk : ∀ {a b : V_sub} (w : G.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b w
      induction w with
      | nil => exact id
      | cons hadj tail ih => intro ha; exact ih (hp_closed _ ha _ hadj)
    intro z
    obtain ⟨w⟩ := hG_conn w_start z
    exact hwalk w p.start_mem_support
  have hp_len_eq_edges : p.length = G.edgeFinset.card := by
    have hsupp_fin : p.support.toFinset = Finset.univ := by
      ext z; simp [hp_all_verts z]
    have hcard_supp : p.support.length = Fintype.card V_sub := by
      rw [← List.toFinset_card_of_nodup hp_path.support_nodup, hsupp_fin, Finset.card_univ]
    have htree_card := htree.card_edgeFinset
    have hlen_supp := p.length_support
    omega
  have hp_all_edges : ∀ s ∈ G.edgeFinset, s ∈ p.edges := by
    have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
      intro s hs
      exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hs))
    have hcard_eq : p.edges.toFinset.card = G.edgeFinset.card := by
      rw [List.toFinset_card_of_nodup hp_path.edges_nodup, p.length_edges, hp_len_eq_edges]
    have heq_fin := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro s hs
    rw [← heq_fin] at hs
    exact List.mem_toFinset.mp hs
  -- Concatenate the edges of the Hamiltonian path p!
  let M := p.length
  let ps : Fin M → ℝ → ℂ := fun i =>
    param (p.getVert i.val) (p.getVert (i.val + 1)) (p.adj_getVert_succ i.isLt)
  let vs : Fin (M + 1) → ℂ := fun k => (p.getVert k.val).1
  have hjoin : ∀ (i : ℕ) (hi : i + 1 < M), ps ⟨i, by omega⟩ 1 = ps ⟨i + 1, hi⟩ 0 := by
    intro i hi
    dsimp only [ps]
    rw [hparam_1, hparam_0]
  let f := concatArcs hp_len_pos ps
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    concatArcs_continuousOn hp_len_pos ps (fun i => hparam_cont _ _ _) hjoin
  have hvs_inj : Function.Injective vs := by
    intro k₁ k₂ heq
    have hveq : p.getVert k₁.val = p.getVert k₂.val := Subtype.ext heq
    have hsupp_len : p.support.length = M + 1 := p.length_support
    have h1 : p.support[k₁.val]'(by omega) = p.support[k₂.val]'(by omega) := by
      rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
      exact hveq
    exact Fin.ext ((hp_path.support_nodup.getElem_inj_iff (i := k₁.val) (j := k₂.val)).mp h1)
  have hf_inj : InjOn f (Icc 0 1) := by
    refine concatArcs_injOn_Icc hp_len_pos ps (Vertices γ) vs hvs_inj
      (fun k => (p.getVert k.val).2) (fun i => hparam_0 _ _ _) (fun i => hparam_1 _ _ _)
      (fun i => hparam_inj _ _ _) ?_ ?_
    · intro i
      obtain ⟨j, _, hj_ioo, _⟩ :=
        hparam_arc (p.getVert i.val) (p.getVert (i.val + 1)) (p.adj_getVert_succ i.isLt)
      change Disjoint (param _ _ _ '' Ioo 0 1) (Vertices γ)
      rw [hj_ioo]
      exact he_disjV j
    · intro i₁ i₂ hne
      obtain ⟨j₁, hsym₁, hj₁_ioo, _⟩ :=
        hparam_arc (p.getVert i₁.val) (p.getVert (i₁.val + 1)) (p.adj_getVert_succ i₁.isLt)
      obtain ⟨j₂, hsym₂, hj₂_ioo, _⟩ :=
        hparam_arc (p.getVert i₂.val) (p.getVert (i₂.val + 1)) (p.adj_getVert_succ i₂.isLt)
      change Disjoint (param _ _ _ '' Ioo 0 1) (param _ _ _ '' Ioo 0 1)
      rw [hj₁_ioo, hj₂_ioo]
      refine (he_eq_or_disj j₁ j₂).resolve_left fun heq => hne ?_
      have hsym_eq : s(p.getVert i₁.val, p.getVert (i₁.val + 1)) =
          s(p.getVert i₂.val, p.getVert (i₂.val + 1)) := by
        rw [← hsym₁, ← hsym₂]
        exact (he_iff_sym2 j₁ j₂).mp heq
      have hedges_len : p.edges.length = M := p.length_edges
      have he_eq : p.edges[i₁.val]'(by omega) = p.edges[i₂.val]'(by omega) := by
        rw [p.getElem_edges (by omega), p.getElem_edges (by omega), hsym_eq]
      exact Fin.ext ((hp_path.edges_nodup.getElem_inj_iff (i := i₁.val) (j := i₂.val)).mp he_eq)
  have hf_img : f '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 := by
    rw [concatArcs_image_Icc hp_len_pos ps hjoin, himg_eq_union]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hz⟩ := mem_iUnion.mp hz
      obtain ⟨j, _, _, hj_icc⟩ :=
        hparam_arc (p.getVert i.val) (p.getVert (i.val + 1)) (p.adj_getVert_succ i.isLt)
      change z ∈ param _ _ _ '' Icc 0 1 at hz
      rw [hj_icc] at hz
      rcases hz with hz | (rfl | rfl)
      · exact Or.inr (mem_iUnion.mpr ⟨j, hz⟩)
      · exact Or.inl (p.getVert i.val).2
      · exact Or.inl (p.getVert (i.val + 1)).2
    · rintro (hzV | hze)
      · let x : V_sub := ⟨z, hzV⟩
        have hxmem : x ∈ p.support := hp_all_verts x
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hxmem
        have hsupp_len : p.support.length = M + 1 := p.length_support
        have hgv : p.getVert k = x := by
          rw [← SimpleGraph.Walk.support_getElem_eq_getVert p hk_lt]; exact hk_eq
        by_cases hkM : k < M
        · refine mem_iUnion.mpr ⟨⟨k, hkM⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          dsimp only [ps]; rw [hparam_0, hgv]
        · have hk_eqM : k = M := by omega
          refine mem_iUnion.mpr ⟨⟨M - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
          dsimp only [ps]; rw [hparam_1]
          have hrew : M - 1 + 1 = k := by omega
          rw [hrew, hgv]
      · obtain ⟨j, hzj⟩ := mem_iUnion.mp hze
        have hedge_mem : s(uV j, vV j) ∈ G.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩
        have hp_mem := hp_all_edges _ hedge_mem
        obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hp_mem
        have hedges_len : p.edges.length = M := p.length_edges
        have hsym_i : s(p.getVert i, p.getVert (i + 1)) = s(uV j, vV j) := by
          rw [← p.getElem_edges hi_lt]; exact hi_eq
        obtain ⟨j', hsym_j', _, hj'_icc⟩ :=
          hparam_arc (p.getVert i) (p.getVert (i + 1)) (p.adj_getVert_succ (by omega))
        have he_eq : e j' = e j := (he_iff_sym2 j' j).mpr (hsym_j'.trans hsym_i)
        refine mem_iUnion.mpr ⟨⟨i, by omega⟩, ?_⟩
        change z ∈ param _ _ _ '' Icc 0 1
        rw [hj'_icc, he_eq]
        exact Or.inl hzj
  rw [← hf_img]
  exact homeo_Icc_of_continuous_bij hf_cont hf_inj

end MO76563

theorem OMA.solution : type_of% @OMA.S_mo_76563.main := MO76563.main_proof
