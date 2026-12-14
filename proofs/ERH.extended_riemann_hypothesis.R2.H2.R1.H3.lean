import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1





noncomputable section

open scoped Classical
namespace SelectedPrimeLandau

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

section

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]




def q1 : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma q2 (n : ℕ) : q1 d n = legendreSym d n := by simp [q1, legendreSym]


def q3 : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel (dvd_mul_right N d) * .changeLevel (dvd_mul_left d N) ((q1 d).ringHomComp (Int.castRingHom ℂ))


def q4 : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

end Characters

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]




lemma q5 (n : ℤ) : q3 χ d n = χ n * legendreSym d n := by
  
  rw [show (legendreSym d n : ℂ) = (q1 d).ringHomComp (Int.castRingHom ℂ) n from rfl]
  by_cases h_cop : IsCoprime n (N * d : ℕ)
  · rw [q3, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (q3 χ d) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h_cop


lemma q6 (hd : d ≠ 2) (hN : N.Coprime d) : q3 χ d ≠ 1 := by
  
  
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder hN 1 a.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  have h_val : q3 χ d n = -1 := by
    simpa [hn_one, legendreSym, hn_a, ha] using q5 χ d n
  have h_sq : q3 χ d n * q3 χ d n = q3 χ d n := by
    simp [← MulChar.mul_apply, h_one]
  norm_num [h_val] at h_sq




def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re} ∧
    
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}


lemma q7 {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf


lemma q8 {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  
  
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]



lemma q9 (s : ℂ) : AnalyticAt ℂ (q4 χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [q4]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]


lemma q10 (hs : 1 ≤ s.re) : q4 χ s ≠ 0 := by
  rw [q4]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs


lemma q11 (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (q4 χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  
  
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, q4, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [if_pos rfl, if_pos rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      LFunctionTrivChar₁, Function.update_of_ne hs_ne, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]


lemma q12 {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma q13 (s : ℂ) : analyticOrderAt (q4 χ) s ≠ ⊤ := by
  
  exact fun h_top ↦ q10 χ le_rfl
    (congrFun ((analyticOrderAt_eq_top_iff_eq_zero s (q9 χ)).1 h_top) 1)

lemma q14 (s : ℂ) :
    analyticOrderNatAt (q4 χ) s = 0 ↔ q4 χ s ≠ 0 := by
  rw [← (q9 χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (q13 χ s), Nat.cast_eq_zero]


lemma q15 (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (q4 χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (q4 χ) s : ℂ)) := by
  
  set n : ℕ := analyticOrderNatAt (q4 χ) s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ q4 χ =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    (q9 χ s).analyticOrderAt_ne_top.1 (q13 χ s)
  
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (q12 h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv (q4 χ) z = (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

end
end SelectedPrimeLandau
end

noncomputable section

open scoped Classical
namespace SelectedPrimeLandau

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

variable {E : ℝ → ℝ}

lemma q16 {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {z σ : ℝ} (hz : z ∈ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (hg_eq : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ) (hσ_le : σ ≤ z)
    (hg : Summable fun k : ℕ ↦ (k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z) :
    σ ∈ integrableExpSet X μ := by
  
  let term (k : ℕ) (y : ℝ) : ℝ := ((σ - z) * X y) ^ k / k ! * (z * X y).exp
  have term_nonneg (k : ℕ) (y : ℝ) : 0 ≤ term k y := by
    positivity [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hσ_le) (hX_nonpos y)]
  have tsum_term (y : ℝ) : ∑' k : ℕ, term k y = Real.exp (σ * X y) := by
    simp [term, tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
      ← Real.exp_eq_exp_ℝ, sub_mul, Real.exp_sub]
  
  let taylor (k : ℕ) : ℝ := ((k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z).re
  have lintegral_term (k : ℕ) : ∫⁻ y : ℝ, ‖term k y‖ₑ ∂μ = ENNReal.ofReal (taylor k) := by
    have term_eq : term k =
        fun y : ℝ ↦ (k ! : ℝ)⁻¹ * ((σ - z) ^ k * (X y ^ k * Real.exp (z * X y))) :=
      funext fun y ↦ by simp [term, mul_pow, field]
    have integrable : Integrable (term k) μ := by
      simpa only [term_eq] using
        ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz k).const_mul _).const_mul _
    have taylor_eq : taylor k = ∫ y : ℝ, term k y ∂μ := by
      simp_rw [taylor, hg_eq.iteratedDeriv_eq, iteratedDeriv_complexMGF (z := z) hz, term_eq,
        integral_const_mul, smul_eq_mul, ← ofReal_natCast]
      norm_cast
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm integrable,
      Real.norm_of_nonneg (term_nonneg _ _), taylor_eq]
  change Integrable (fun y : ℝ ↦ (σ * X y).exp) μ
  refine ⟨by fun_prop, ?_⟩
  calc
    ∫⁻ y, ‖(σ * X y).exp‖ₑ ∂μ = ∫⁻ y, ‖∑' k, term k y‖ₑ ∂μ := by simp only [tsum_term]
    _ ≤ ∫⁻ y, ∑' k, ‖term k y‖ₑ ∂μ := lintegral_mono fun y ↦ enorm_tsum_le_tsum_enorm
    _ = ∑' k, .ofReal (taylor k) := by rw [lintegral_tsum (by fun_prop), tsum_congr lintegral_term]
    _ < ⊤ := (hasSum_re hg.hasSum).summable.tsum_ofReal_lt_top


lemma q17 {C β : ℝ} (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ K : ℝ, ∀ v : ℝ, 0 < v → E v * Real.exp v ≤ K * Real.exp (β * v) := by
  obtain ⟨Y, hY⟩ := hE_le.exists_forall_of_atTop
  
  refine ⟨max 1 (|C| * Y.exp ^ 2), fun v hv ↦ ?_⟩
  obtain hYv | hvY := le_total Y v
  · calc
      E v * v.exp ≤ Real.exp ((β - 1) * v) * v.exp := by grw [hY v hYv]
      _ = Real.exp (β * v) := by rw [← Real.exp_add, sub_one_mul, sub_add_cancel]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · calc
      E v * v.exp ≤ |C| * v.exp * v.exp := by
        grw [le_abs_self (E v), hE_growth v hv.le, le_abs_self C]
      _ ≤ max 1 (|C| * Y.exp ^ 2) := by grw [mul_assoc, ← sq, hvY, ← le_max_right]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))


lemma q18 {C β : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧
      complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
  
  obtain ⟨K, hK⟩ := q17 hE_growth hβ hE_le
  let density (v : ℝ) : ℝ := K * Real.exp (β * v) - E v * Real.exp v
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (density v).toNNReal
  refine ⟨μ, K, fun s hs ↦ ?_⟩
  have hsβ : (β - s).re < 0 := by grind [sub_re, ofReal_re]
  have int_exp : Integrable (fun v : ℝ ↦ K * cexp ((β - s) * v)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
  have int_E := q7 hE hE_growth (s := s) (by linarith)
  have integrand_eq :
      (fun v : ℝ ↦ K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) =ᵐ[volume.restrict (Ioi 0)]
        fun v : ℝ ↦ (density v).toNNReal • cexp (s * (-|v| : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [NNReal.smul_def, Real.coe_toNNReal (density v) (sub_nonneg.2 (hK v hv))]
    simp [density, abs_of_pos hv, sub_mul, Complex.exp_sub, Complex.exp_neg, field]
  have int_μ : Integrable (fun v : ℝ ↦ cexp (s * (-|v| : ℝ))) μ :=
    (integrable_withDensity_iff_integrable_smul (by fun_prop)).2
      ((int_exp.sub int_E).congr integrand_eq)
  refine ⟨int_μ.norm.congr (by simp [norm_exp]), ?_⟩
  calc
    complexMGF (fun v : ℝ ↦ -|v|) μ s
        = ∫ v : ℝ in Ioi 0, (density v).toNNReal • cexp (s * (-|v| : ℝ)) :=
      integral_withDensity_eq_integral_smul (by fun_prop) _
    _ = ∫ v : ℝ in Ioi 0, (K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) :=
      (integral_congr_ae integrand_eq).symm
    _ = _ := by
      rw [integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
        ← neg_sub s, neg_div_neg_eq]
      simp [div_eq_mul_inv]


lemma q19 {f g : ℂ → ℂ} {a b : ℝ} (hf : MeromorphicOn f {z : ℂ | a < z.re})
    (hg : MeromorphicOn g {z : ℂ | a < z.re}) (hfg : ∀ z : ℂ, b < z.re → f z = g z) {ρ : ℂ}
    (hρ : a < ρ.re) :
    f =ᶠ[𝓝[≠] ρ] g := by
  
  obtain ⟨s₀, has₀, hbs₀⟩ : ∃ s₀ : ℝ, a < s₀ ∧ b < s₀ := by simpa using exists_gt (max a b)
  have order_s₀ : meromorphicOrderAt (f - g) s₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <| eventually_nhdsWithin_of_eventually_nhds <|
      mem_of_superset ((isOpen_re_gt b).mem_nhds hbs₀) fun z hz ↦ sub_eq_zero.mpr (hfg z hz)
  exact eventuallyEq_iff_sub.mpr <| meromorphicOrderAt_eq_top_iff.mp <| by_contra fun hne ↦
    (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hρ has₀ hne order_s₀


lemma q20 {μ : Measure ℝ} {X : ℝ → ℝ}
    (hX : Measurable X) (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ}
    (ha : Ioi a ⊆ interior (integrableExpSet X μ)) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF X μ) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  obtain ⟨ε, hε, hg_ball⟩ := hg.exists_ball_analyticOnNhd
  
  obtain ⟨z, hgz, haz, hz⟩ :=
    (hg_eq.and (Ioo_mem_nhdsGT (by linarith : a < a + ε / 2))).exists
  refine ⟨z - ε / 2, by linarith, fun σ (hσ : z - ε / 2 < σ) ↦ ?_⟩
  obtain hσa | haσ := le_or_gt σ a
  · have hza : dist (z : ℂ) a < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    have hσz : dist (σ : ℂ) z < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    exact q16 hX hX_nonpos (ha haz) hgz (hσa.trans haz.le)
      (hasSum_taylorSeries_on_ball (hg_ball.mono (ball_half_subset _ hza)).differentiableOn
        (mem_ball.2 hσz)).summable
  · exact interior_subset (ha haσ)


lemma q21 {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ} (ha : Ioi a ⊆ interior (integrableExpSet X μ))
    {Ψ : ℂ → ℂ} (hΨ : MeromorphicAt Ψ a)
    (hΨ_eq : ∀ x : ℝ, a < x → Ψ =ᶠ[𝓝[≠] (x : ℂ)] complexMGF X μ) {c : ℂ} (hc : c.re ≤ 0)
    (hΨ_res : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] a) (𝓝 c)) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  have tendsto_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] a) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have eq_near : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ =ᶠ[𝓝 (x : ℂ)] complexMGF X μ := by
    filter_upwards [tendsto_real.eventually hΨ.eventually_analyticAt, self_mem_nhdsWithin]
      with x hΨx hx using (hΨx.frequently_eq_iff_eventually_eq (analyticAt_complexMGF (ha hx))).mp
        (hΨ_eq x hx).frequently
  
  
  have c_nonneg : 0 ≤ c := by
    refine ge_of_tendsto (hΨ_res.comp tendsto_real) ?_
    filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x)
    simp [hΨx.self_of_nhds, complexMGF_ofReal, mul_nonneg, hx.le, mgf_nonneg]
  obtain rfl : c = 0 := Complex.ext (le_antisymm hc c_nonneg.1) c_nonneg.2.symm
  
  
  let G (z : ℂ) : ℂ := (z - a) * Ψ z
  obtain ⟨p, hp⟩ : AnalyticAt ℂ G a :=
    MeromorphicAt.analyticAt (by fun_prop) (by simpa [continuousAt_iff_punctured_nhds, G])
  refine q20 hX hX_nonpos ha
    hp.has_fpower_series_dslope_fslope.analyticAt ?_
  filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x) using
    ((eqOn_dslope_sub_smul Ψ a).eventuallyEq_of_mem
      (isOpen_ne.mem_nhds (ofReal_injective.ne hx.ne'))).trans hΨx


lemma IsPolar.landau {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  
  
  
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, _, Φ_res⟩ := h
  obtain ⟨μ, K, hμ⟩ : ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧ complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) :=
    q18 hE hE_growth hβ hE_le
  
  let S : Set ℝ := integrableExpSet (fun v ↦ -|v|) μ
  let F : ℂ → ℂ := complexMGF (fun v ↦ -|v|) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, hμ s hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) : Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (q12 hK).sub (Φ_res ρ (hβ.trans hρ))
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμ x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have Ioi_subset : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have F_analytic {ρ : ℂ} (hρ : a < ρ.re) : AnalyticAt ℂ F ρ :=
    analyticAt_complexMGF (Ioi_subset hρ)
  have Ψ_eq {ρ : ℂ} (hρ : a < ρ.re) : Ψ =ᶠ[𝓝[≠] ρ] F := q19
    (fun z _ ↦ by fun_prop) (fun z hz ↦ (F_analytic hz).meromorphicAt) far_right hρ
  obtain rfl | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · 
    simpa using tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (q12 (F_analytic hρ).continuousAt)
  · have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ : ∃ b : ℝ, b < a ∧ Ioi b ⊆ S :=
      q21 (by fun_prop) (by simp) Ioi_subset (Ψ := Ψ) (by fun_prop)
        (fun x hx ↦ Ψ_eq hx) res_nonpos (Ψ_res a hβa)
    
    obtain ⟨σ, hσ, hσ_gt, -⟩ : ∃ σ ∈ insert β Sᶜ, max β b < σ ∧ σ ≤ a :=
      ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ : β < σ ∧ b < σ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')

end SelectedPrimeLandau
end

noncomputable section
open scoped Classical
namespace SelectedPrimeLandau
open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology vonMangoldt

variable (d : ℕ) [Fact d.Prime] (q : ℕ)




def q22 (n : ℕ) : ℝ := residueClass (1 : ZMod q) n * (1 - q1 d n)


def q23 (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, q22 d q n / n * n ^ r) / y ^ r


def q24 [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (q4 (q3 ψ d)) s - logDeriv (q4 ψ) s) - 1) / φ q


def q25 [NeZero q] (x : ℝ) : ℝ :=
  q23 d q 0 x - q23 d q 1 x - x.log / φ q - re (q24 d q 1)


lemma q26 (n : ℕ) : 1 - (q1 d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  obtain h_val | h_val | h_val :
      legendreSym d n = 0 ∨ legendreSym d n = 1 ∨ legendreSym d n = -1 :=
    quadraticChar_isQuadratic (ZMod d) ((n : ℤ) : ZMod d) <;>
    norm_num [q2, h_val]

lemma q27 (n : ℕ) : 0 ≤ q22 d q n :=
  mul_nonneg (residueClass_nonneg 1 n) (q26 d n).1

variable {d q} in

lemma q28 (n : ℕ) :
    q22 d q n ≤ 2 * vonMangoldt n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := q26 d n
  rw [q22, mul_comm 2]
  exact mul_le_mul (residueClass_le 1 n) h_chi_le h_chi_nonneg vonMangoldt_nonneg

lemma q29 (n : ℕ) : q22 d q n ≤ 2 * n :=
  calc
    q22 d q n ≤ 2 * vonMangoldt n := q28 n
    _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left vonMangoldt_le_log zero_le_two
    _ ≤ 2 * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) zero_le_two


lemma q30 (r : ℕ) (v : ℝ) : |q23 d q r (rexp v)| ≤ 2 * rexp v := by
  
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      |q22 d q n / n * n ^ r| ≤ 2 * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have h_div : q22 d q n / n ≤ 2 :=
      div_le_of_le_mul₀ n.cast_nonneg zero_le_two (q29 d q n)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (q27 d q n)]
    gcongr
  rw [q23, abs_div, abs_pow, Real.abs_exp, div_le_iff₀ (by positivity), mul_assoc,
    mul_left_comm]
  calc |∑ n ∈ Icc 1 ⌊rexp v⌋₊, q22 d q n / n * n ^ r|
      ≤ ∑ _n ∈ Icc 1 ⌊rexp v⌋₊, 2 * rexp v ^ r :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h_term)
    _ = ⌊rexp v⌋₊ * (2 * rexp v ^ r) := by simp
    _ ≤ rexp v * (2 * rexp v ^ r) :=
      mul_le_mul_of_nonneg_right (floor_le (exp_nonneg v)) (by positivity)

variable [NeZero q]


lemma q31 {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (q24 d q) s := by
  have hlog {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      AnalyticAt ℂ (logDeriv (q4 χ)) s :=
    (q9 χ s).deriv.div (q9 χ s) (q10 χ hs)
  unfold q24
  exact ((univ.analyticAt_fun_sum fun χ _ ↦ (hlog (q3 χ d)).sub (hlog χ)).sub
    analyticAt_const).div analyticAt_const (Nat.cast_ne_zero.mpr (NeZero.ne (φ q)))


lemma q32 {v : ℝ} (hv : 0 ≤ v) :
    |q25 d q (rexp v)| ≤ (|re (q24 d q 1)| + 5) * rexp v := by
  have h_log : |v / φ q| ≤ rexp v := by
    rw [abs_of_nonneg (by positivity)]
    linarith [div_le_self hv (mod_cast NeZero.one_le : (1 : ℝ) ≤ φ q), add_one_le_exp v]
  set c : ℝ := re (q24 d q 1) with hc
  calc
    |q25 d q (rexp v)|
        ≤ |q23 d q 0 (rexp v)| + |q23 d q 1 (rexp v)| + |v / φ q| + |c| := by
      grw [q25, Real.log_exp, ← hc, abs_sub, abs_sub, abs_sub]
    _ ≤ 2 * rexp v + 2 * rexp v + rexp v + |c| * rexp v := by
      gcongr
      exacts [q30 d q 0 v, q30 d q 1 v,
        le_mul_of_one_le_right (abs_nonneg c) (one_le_exp hv)]
    _ = (|c| + 5) * rexp v := by ring

variable {d q}



omit [NeZero q] in

lemma q33 {s : ℂ} (hs : 2 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ q22 d q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, q23 d q r (rexp v) * Complex.exp ((1 - s) * v) := by
  
  
  let f (n : ℕ) : ℂ := q22 d q n / n * n ^ r
  have h_sum : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + r : ℝ) := by
    refine .of_bound 2 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast hn
    have h_bound := q30 d q r (Real.log n)
    rw [Real.exp_log hn_pos] at h_bound
    simpa [f, abs_of_nonneg, q27, q23, hn, div_le_iff₀, abs_div,
      rpow_add, field] using h_bound
  have h_re : 1 + (r : ℝ) < (s + r - 1).re := by
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ k ∈ Icc 1 ⌊rexp v⌋₊, f k) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        q23 d q r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, q23, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ q22 d q n) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, q23 d q r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]


lemma q34 (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ q22 d q n) s =
      s / (φ q * (s - 1)) + q24 d q s := by
  
  let a (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    (fun n : ℕ ↦ ψ n * vonMangoldt n) - fun n : ℕ ↦ q3 ψ d n * vonMangoldt n
  have h_orth (n : ℕ) :
      (q22 d q n : ℂ) = ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q, a ψ) n := by
    have h_twist (ψ : DirichletCharacter ℂ q) : q3 ψ d n = ψ n * legendreSym d n :=
      mod_cast q5 ψ d n
    simp [a, q22, q2, residueClass_apply, h_twist, ← sum_mul,
      field]
  
  let D (ψ : DirichletCharacter ℂ q) : ℂ :=
    logDeriv (q4 (q3 ψ d)) s - logDeriv (q4 ψ) s
  have h_series (ψ : DirichletCharacter ℂ q) :
      LSeriesHasSum (a ψ) s ((if ψ = 1 then 1 else 0) / (s - 1) + D ψ) := by
    convert (q11 ψ hs).sub
      (q11 (q3 ψ d) hs)
    rw [if_neg (q6 ψ d hd h_cop)]
    ring
  have h_total : LSeriesHasSum (∑ ψ : DirichletCharacter ℂ q, a ψ) s (1 / (s - 1) + ∑ ψ, D ψ) := by
    simpa [sum_add_distrib, ite_div] using LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h_series ψ
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  rw [LSeries_congr (fun _ ↦ h_orth _), (h_total.smul (φ q : ℂ)⁻¹).LSeries_eq, q24]
  field


lemma q35 (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, q25 d q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (q24 d q s / s - re (q24 d q 1)) / (s - 1) := by
  
  have hs_one : 1 < s.re := by linarith
  let F (r : ℕ) (v : ℝ) : ℂ := q23 d q r (rexp v) * cexp ((1 - s) * v)
  let P (k : ℕ) (v : ℝ) : ℂ := v ^ k * cexp ((1 - s) * v)
  let c : ℂ := re (q24 d q 1)
  have hF_val (r : ℕ) :
      s / (φ q * (s - 1)) + q24 d q s = (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (q34 hd h_cop hs_one).symm.trans
      (q33 hs r)
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) := q7
    (by fun_prop [q23]) (fun v _ ↦ q30 d q r v) hs
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs_one.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (k : ℕ) : ∫ v in Set.Ioi 0, P k v = k ! / (s - 1) ^ (k + 1) := by
    simpa only [neg_sub] using q8 (s := s - 1) (by simpa using hs_one) k
  have hP_int (k : ℕ) : IntegrableOn (P k) (Set.Ioi 0) :=
    
    .of_integral_ne_zero (by simp [hP_val, k.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : q25 d q (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - (φ q : ℂ)⁻¹ * P 1 v - c * P 0 v := by
    simp [F, P, c, q25, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, q25 d q (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (φ q : ℂ)⁻¹ * (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v =
      (s / (φ q * (s - 1)) + q24 d q s) / (s - 1) := by simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v = (s / (φ q * (s - 1)) + q24 d q s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]


lemma q36 (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((q24 d q 1).re : ℂ) = q24 d q 1 := by
  
  
  let F (s : ℂ) : ℂ := q24 d q s / s - re (q24 d q 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((q31 d q (by simpa)).div analyticAt_id
      (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 2 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, q25 d q (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [q35 hd h_cop (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 3) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)




lemma q37 (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * q24 d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (q4 (q3 ψ d)) ρ -
        analyticOrderNatAt (q4 ψ) ρ : ℂ)) / φ q)) := by
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) * (logDeriv (q4 (q3 ψ d)) z - logDeriv (q4 ψ) z))
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt (q4 (q3 ψ d)) ρ -
        analyticOrderNatAt (q4 ψ) ρ)) := by
    simpa only [mul_sub] using
      (q15 (q3 ψ d) ρ).sub
        (q15 ψ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h_eq (z : ℂ) : (z - ρ) * q24 d q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (q4 (q3 ψ d)) z - logDeriv (q4 ψ) z) - (z - ρ)) / φ q := by
    simp [q24, ← mul_sum, field]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)


lemma q38 (κ : ℂ) {ρ : ℂ} (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((q24 d q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (q4 ψ) ρ - analyticOrderNatAt (q4 (q3 ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  
  let m : ℂ := (∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (q4 (q3 ψ d)) ρ -
    analyticOrderNatAt (q4 ψ) ρ : ℂ)) / φ q
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h_lim : Tendsto (fun z : ℂ ↦ ((z - ρ) * q24 d q z / z - (z - ρ) * κ) / (z - 1))
      (𝓝[≠] ρ) (𝓝 ((m / ρ - (ρ - ρ) * κ) / (ρ - 1))) :=
    (((q37 ρ).div h_id hρ₀).sub ((h_id.sub_const ρ).mul_const κ)).div
      (h_id.sub_const 1) (sub_ne_zero.2 hρ₁)
  convert h_lim using 2 with z
  · ring
  · simp only [m, sum_sub_distrib]
    field [sub_ne_zero.2 hρ₁, sub_ne_zero.2 hρ₁.symm]


lemma q39 (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ q25 d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (q4 ψ) s - analyticOrderNatAt (q4 (q3 ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  
  have hd_ne : d ≠ 2 := by lia
  let c : ℝ := re (q24 d q 1)
  let F (s : ℂ) : ℂ := q24 d q s / s - c
  have h_meas : Measurable fun v : ℝ ↦ q25 d q (rexp v) := by
    fun_prop [q25, q23]
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := by
    intro z
    have hlog {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
        MeromorphicAt (logDeriv (q4 χ)) z := (q9 χ z).meromorphicAt.logDeriv
    have hmean : MeromorphicAt (q24 d q) z := by
      unfold q24
      exact ((MeromorphicAt.fun_sum fun χ _ ↦ (hlog (q3 χ d)).sub (hlog χ)).sub
        (.const 1 z)).div (.const _ z)
    dsimp only [F]
    fun_prop
  have h_transform (s : ℂ) (hs : 2 < s.re) : F s / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, q25 d q (rexp v) * cexp ((1 - s) * v) :=
    (q35 hd_ne h_cop hs).symm
  have h_growth (v : ℝ) (hv : 0 ≤ v) : |q25 d q (rexp v)| ≤ (|c| + 5) * rexp v :=
    q32 d q hv
  have hF : AnalyticOnNhd ℂ F {z | 1 ≤ z.re} := fun z hz ↦
    ((q31 d q hz).div analyticAt_id
      (ne_zero_of_re_pos (zero_lt_one.trans_le hz))).sub analyticAt_const
  have hF_one : F 1 = 0 := by simp [F, c, q36 hd_ne h_cop]
  have hcancel : (fun z ↦ (z - 1) * (F z / (z - 1))) = F := by
    funext z
    obtain rfl | hz := eq_or_ne z 1
    · simp [hF_one]
    · exact mul_div_cancel₀ _ (sub_ne_zero.mpr hz)
  refine ⟨h_meas, |c| + 5, fun s ↦ F s / (s - 1), h_mero, h_growth, h_transform,
    hcancel.symm ▸ hF, fun ρ hρ ↦ ?_⟩
  obtain rfl | hρ₁ := eq_or_ne ρ 1
  · have h_lim : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
      simpa [hF_one] using (hF 1 (by simp)).continuousAt.continuousWithinAt.tendsto
    simp only [sub_self, mul_zero, div_zero]
    exact h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (mul_div_cancel₀ (F z) (sub_ne_zero.2 hz)).symm)
  · exact q38 c (ne_zero_of_re_pos hρ) hρ₁

end SelectedPrimeLandau
end

open Complex Filter Nat Real Set MeasureTheory Topology
open SelectedPrimeLandau

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.H3 := by
  classical
  intro M d _ _ hd_mod hd_cop
  dsimp only
  intro β ρ hβ hρ_re hρ_lt h_sum h_twistL ψ
  have hρ_ne : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_lt
  have hd_ne : d ≠ 2 := by omega
  have h_twist (χ : DirichletCharacter ℂ M) (z : ℂ)
      (hz : β ≤ z.re) (hi : |z.im| ≤ |ρ.im|) : q4 (q3 χ d) z ≠ 0 := by
    rw [q4, if_neg (q6 χ d hd_ne hd_cop)]
    exact h_twistL χ z hz hi
  have h_bound : ∀ᶠ x : ℝ in atTop, q25 d M x ≤ x ^ (β - 1) := by
    filter_upwards [h_sum] with x hx
    have e : q23 d M 0 x - q23 d M 1 x =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, q22 d M n * ((n : ℝ)⁻¹ - x⁻¹) := by
      simp only [q23, pow_zero, pow_one, mul_one, div_one, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [div_mul_cancel₀ _ hn0]
      ring
    rw [q25, e]
    simp only [q22, q2]
    exact hx
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ M, analyticOrderNatAt (q4 χ) s
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ, IsPolar (fun v : ℝ ↦ q25 d M v.exp) r ∧
      ∀ s : ℂ, β < s.re → |s.im| ≤ |ρ.im| → r s = n s / φ M / (s * (1 - s)) := by
    refine ⟨_, q39 hd_mod hd_cop, fun s h_re h_im ↦ ?_⟩
    have h_twist_order (χ : DirichletCharacter ℂ M) :
        analyticOrderNatAt (q4 (q3 χ d)) s = 0 :=
      (q14 (q3 χ d) s).2 (h_twist χ s h_re.le h_im)
    simp [n, h_twist_order]
  
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have h_real : r x = (n x / φ M / (x * (1 - x)) : ℝ) := by simpa using hr x hx (by simp)
    rw [h_real, ofReal_re]
    obtain hx_le | hx_ge : x ≤ 1 ∨ 1 ≤ x := le_total x 1
    · have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_le)
      positivity
    · have hn : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (q14 χ x).2 (q10 χ hx_ge)
      simp [hn]
  have h_exp : ∀ᶠ v : ℝ in atTop, q25 d M v.exp ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [tendsto_exp_atTop.eventually h_bound] with v hv
    rwa [mul_comm, exp_mul]
  have h_landau : r ρ = 0 := h_polar.landau (by linarith) h_nonneg h_exp hρ_re
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [hr ρ hρ_re le_rfl] at h_landau
  have h_count : n ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, NeZero.ne] using h_landau
  have h_entire : q4 ψ ρ ≠ 0 := (q14 ψ ρ).1
    (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))
  
  rw [q4] at h_entire
  split_ifs at h_entire with hψ
  · subst hψ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne] at h_entire
    exact right_ne_zero_of_mul h_entire
  · exact h_entire
