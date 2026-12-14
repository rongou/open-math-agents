import OMAStatements.S_mo_344331

open OMA.S_mo_344331

private lemma hadamard_eq_trunc (a b : ℂ) (F : Finset ℂ) (s : ℂ) :
    hadamardTrunc a b F s = truncLambda a (b + ∑ ρ ∈ F, ρ⁻¹) F s := by
  unfold hadamardTrunc truncLambda
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hexp : Complex.exp (b * s) * Complex.exp (∑ ρ ∈ F, s / ρ) =
      Complex.exp ((b + ∑ ρ ∈ F, ρ⁻¹) * s) := by
    rw [← Complex.exp_add]
    congr 1
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro ρ _
    rw [div_eq_mul_inv, mul_comm]
  calc a * Complex.exp (b * s) * ((∏ ρ ∈ F, (1 - s / ρ)) * Complex.exp (∑ ρ ∈ F, s / ρ))
      = a * (Complex.exp (b * s) * Complex.exp (∑ ρ ∈ F, s / ρ)) * ∏ ρ ∈ F, (1 - s / ρ) := by
        ring
    _ = a * Complex.exp ((b + ∑ ρ ∈ F, ρ⁻¹) * s) * ∏ ρ ∈ F, (1 - s / ρ) := by
        rw [hexp]

private lemma hasDerivAt_truncLambda (a c : ℂ) (F : Finset ℂ) (s : ℂ)
    (h0 : ∀ ρ ∈ F, ρ ≠ 0) (hs : ∀ ρ ∈ F, s ≠ ρ) :
    HasDerivAt (truncLambda a c F) (truncLambda a c F s * logDerivSum c F s) s := by
  have hexp : HasDerivAt (fun z : ℂ => a * Complex.exp (c * z))
      (a * Complex.exp (c * s) * c) s := by
    have hlin : HasDerivAt (fun z : ℂ => c * z) c s := by
      simpa using (hasDerivAt_id' s).const_mul c
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * s) * c) s :=
      (Complex.hasDerivAt_exp (c * s)).comp s hlin
    exact (h1.const_mul a).congr_deriv (by ring)
  have hprod : HasDerivAt (fun z : ℂ => ∏ ρ ∈ F, (1 - z / ρ))
      ((∏ ρ ∈ F, (1 - s / ρ)) * ∑ ρ ∈ F, (s - ρ)⁻¹) s := by
    have hfac : ∀ ρ ∈ F, HasDerivAt (fun z : ℂ => 1 - z / ρ) (-ρ⁻¹) s := by
      intro ρ _
      have hdiv : HasDerivAt (fun z : ℂ => z / ρ) (1 / ρ) s := (hasDerivAt_id' s).div_const ρ
      exact (hdiv.const_sub 1).congr_deriv (by ring)
    have hp : HasDerivAt (fun z : ℂ => ∏ ρ ∈ F, (1 - z / ρ))
        (∑ ρ ∈ F, (∏ j ∈ F.erase ρ, (1 - s / j)) • (-ρ⁻¹)) s := by
      have hp0 := HasDerivAt.finsetProd hfac
      have hfn : (∏ i ∈ F, fun z : ℂ => 1 - z / i) = fun z : ℂ => ∏ ρ ∈ F, (1 - z / ρ) := by
        funext z
        exact Finset.prod_apply z F (fun i z => 1 - z / i)
      rwa [hfn] at hp0
    refine hp.congr_deriv ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [smul_eq_mul]
    have hρ0 : ρ ≠ 0 := h0 ρ hρ
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (hs ρ hρ)
    rw [← Finset.mul_prod_erase F (fun j => 1 - s / j) hρ]
    have halg : (1 - s / ρ) * (s - ρ)⁻¹ = -ρ⁻¹ := by
      field_simp [hρ0, hsρ]
      ring
    calc (∏ x ∈ F.erase ρ, (1 - s / x)) * (-ρ⁻¹)
        = (∏ x ∈ F.erase ρ, (1 - s / x)) * ((1 - s / ρ) * (s - ρ)⁻¹) := by rw [halg]
      _ = (1 - s / ρ) * (∏ x ∈ F.erase ρ, (1 - s / x)) * (s - ρ)⁻¹ := by ring
  exact (hexp.mul hprod).congr_deriv (by unfold truncLambda logDerivSum; ring)

private lemma logDerivSum_symm (k : ℝ) (c : ℂ) (F : Finset ℂ) (s : ℂ)
    (hinv : ∀ ρ ∈ F, (k : ℂ) - starRingEnd ℂ ρ ∈ F) :
    starRingEnd ℂ (logDerivSum c F (starRingEnd ℂ s)) + logDerivSum c F ((k : ℂ) - s) =
      (2 * c.re : ℂ) := by
  unfold logDerivSum
  rw [map_add, map_sum]
  have hsum1 : ∑ ρ ∈ F, starRingEnd ℂ ((starRingEnd ℂ s - ρ)⁻¹) =
      ∑ ρ ∈ F, (s - starRingEnd ℂ ρ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro ρ _
    simp
  have hsum2 : ∑ ρ ∈ F, ((k : ℂ) - s - ρ)⁻¹ = -∑ ρ ∈ F, (s - starRingEnd ℂ ρ)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun ρ _ => (k : ℂ) - starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact hinv ρ hρ
    · intro ρ₁ _ ρ₂ _ h
      have h1 : starRingEnd ℂ ρ₁ = starRingEnd ℂ ρ₂ := by
        have := congrArg (fun z : ℂ => (k : ℂ) - z) h
        simpa using this
      exact (starRingEnd ℂ).injective h1
    · intro ρ hρ
      refine ⟨(k : ℂ) - starRingEnd ℂ ρ, hinv ρ hρ, ?_⟩
      simp [Complex.conj_ofReal]
    · intro ρ _
      simp only [map_sub, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hsub : s - ((k : ℂ) - ρ) = -((k : ℂ) - s - ρ) := by ring
      rw [hsub, inv_neg, neg_neg]
  rw [hsum1, hsum2]
  have hre : starRingEnd ℂ c + c = (2 * c.re : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  calc starRingEnd ℂ c + ∑ ρ ∈ F, (s - starRingEnd ℂ ρ)⁻¹ +
        (c + -∑ ρ ∈ F, (s - starRingEnd ℂ ρ)⁻¹)
      = starRingEnd ℂ c + c := by ring
    _ = (2 * c.re : ℂ) := hre

private lemma hasDerivAt_conj_conj {Λ : ℂ → ℂ} {L₁ s : ℂ}
    (hΛ : HasDerivAt Λ L₁ (starRingEnd ℂ s)) :
    HasDerivAt (fun z : ℂ => starRingEnd ℂ (Λ (starRingEnd ℂ z))) (starRingEnd ℂ L₁) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hΛ ⊢
  have hconj_nhds : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) {0}ᶜ)
      (nhdsWithin (0 : ℂ) {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      exact (map_ne_zero (starRingEnd ℂ)).mpr ht
  have hcomp := (Complex.continuous_conj.tendsto L₁).comp (hΛ.comp hconj_nhds)
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma c_re_eq_zero (Λ : ℂ → ℂ) (k : ℝ) (ω c s L₁ L₂ : ℂ) (F : ℕ → Finset ℂ)
    (hω : ω ≠ 0) (hΛs : Λ (starRingEnd ℂ s) ≠ 0)
    (hfe : ∀ z : ℂ, Λ ((k : ℂ) - z) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ z)))
    (hL₁ : HasDerivAt Λ L₁ (starRingEnd ℂ s))
    (hL₂ : HasDerivAt Λ L₂ ((k : ℂ) - s))
    (hinv : ∀ n ρ, ρ ∈ F n → (k : ℂ) - starRingEnd ℂ ρ ∈ F n)
    (hT₁ : Filter.Tendsto (fun n => logDerivSum c (F n) (starRingEnd ℂ s)) Filter.atTop
      (nhds (L₁ / Λ (starRingEnd ℂ s))))
    (hT₂ : Filter.Tendsto (fun n => logDerivSum c (F n) ((k : ℂ) - s)) Filter.atTop
      (nhds (L₂ / Λ ((k : ℂ) - s)))) :
    c.re = 0 := by
  have hd_lhs : HasDerivAt (fun z : ℂ => Λ ((k : ℂ) - z)) (-L₂) s := by
    have hsub : HasDerivAt (fun z : ℂ => (k : ℂ) - z) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (k : ℂ)
    exact (hL₂.comp s hsub).congr_deriv (by ring)
  have hd_rhs : HasDerivAt (fun z : ℂ => ω * starRingEnd ℂ (Λ (starRingEnd ℂ z)))
      (ω * starRingEnd ℂ L₁) s :=
    (hasDerivAt_conj_conj hL₁).const_mul ω
  have hfe_fun : (fun z : ℂ => Λ ((k : ℂ) - z)) =
      fun z : ℂ => ω * starRingEnd ℂ (Λ (starRingEnd ℂ z)) := funext hfe
  rw [hfe_fun] at hd_lhs
  have hderiv_eq : -L₂ = ω * starRingEnd ℂ L₁ := hd_lhs.unique hd_rhs
  have hlog_sum : starRingEnd ℂ (L₁ / Λ (starRingEnd ℂ s)) + L₂ / Λ ((k : ℂ) - s) = 0 := by
    rw [hfe s, map_div₀]
    have hconj_ne : starRingEnd ℂ (Λ (starRingEnd ℂ s)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hΛs
    have hL₂_eq : L₂ = -(ω * starRingEnd ℂ L₁) := by
      have := congrArg Neg.neg hderiv_eq
      simpa using this
    rw [hL₂_eq]
    field_simp [hω, hconj_ne]
    ring
  have hlim1 : Filter.Tendsto
      (fun n => starRingEnd ℂ (logDerivSum c (F n) (starRingEnd ℂ s)) +
        logDerivSum c (F n) ((k : ℂ) - s))
      Filter.atTop (nhds 0) := by
    rw [← hlog_sum]
    exact ((Complex.continuous_conj.tendsto _).comp hT₁).add hT₂
  have hconst : (fun n => starRingEnd ℂ (logDerivSum c (F n) (starRingEnd ℂ s)) +
      logDerivSum c (F n) ((k : ℂ) - s)) = fun _ => (2 * c.re : ℂ) := by
    funext n
    exact logDerivSum_symm k c (F n) s (hinv n)
  rw [hconst] at hlim1
  have hzero : (2 * c.re : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  have hre : (2 * c.re : ℝ) = 0 := by
    have := congrArg Complex.re hzero
    simpa using this
  linarith

private lemma im_inv_sub_tendsto_zero (ρ : ℂ) :
    Filter.Tendsto (fun σ : ℝ => (((σ : ℂ) - ρ)⁻¹).im) Filter.atTop (nhds 0) := by
  have hnorm : Filter.Tendsto (fun σ : ℝ => ‖(σ : ℂ) - ρ‖) Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun σ : ℝ => σ - ρ.re) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-ρ.re) Filter.tendsto_id
    refine Filter.tendsto_atTop_mono (fun σ => ?_) hlin
    have hre : ((σ : ℂ) - ρ).re = σ - ρ.re := by simp
    rw [← hre]
    exact Complex.re_le_norm ((σ : ℂ) - ρ)
  have hinv_norm : Filter.Tendsto (fun σ : ℝ => ‖((σ : ℂ) - ρ)⁻¹‖) Filter.atTop (nhds 0) := by
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp hnorm
  have h0 : Filter.Tendsto (fun σ : ℝ => ((σ : ℂ) - ρ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm
  have him := (Complex.continuous_im.tendsto (0 : ℂ)).comp h0
  rw [Complex.zero_im] at him
  exact him

private lemma im_logDerivSum_tendsto (c : ℂ) (F : Finset ℂ) :
    Filter.Tendsto (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) Filter.atTop (nhds c.im) := by
  have hfun : (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) =
      fun σ : ℝ => c.im + ∑ ρ ∈ F, (((σ : ℂ) - ρ)⁻¹).im := by
    funext σ
    simp [logDerivSum]
  rw [hfun]
  have hsum : Filter.Tendsto (fun σ : ℝ => ∑ ρ ∈ F, (((σ : ℂ) - ρ)⁻¹).im) Filter.atTop
      (nhds (∑ ρ ∈ F, (0 : ℝ))) :=
    tendsto_finsetSum F fun ρ _ => im_inv_sub_tendsto_zero ρ
  rw [Finset.sum_const_zero] at hsum
  simpa using tendsto_const_nhds.add hsum

private lemma c_eq_zero_of_im_zero (c : ℂ) (F : Finset ℂ) (hre : c.re = 0)
    (him : Filter.Tendsto (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) Filter.atTop (nhds 0)) :
    c = 0 := by
  have hcim : c.im = 0 := tendsto_nhds_unique (im_logDerivSum_tendsto c F) him
  exact Complex.ext hre hcim

private lemma twist_functional_eq (Λ : ℂ → ℂ) (k θ : ℝ) (ω : ℂ)
    (hfe : ∀ z : ℂ, Λ ((k : ℂ) - z) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ z))) :
    let Λ₁ : ℂ → ℂ := fun z => Complex.exp (Complex.I * (θ : ℂ) * z) * Λ z
    let ω₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * ω
    (∀ z : ℂ, Λ₁ ((k : ℂ) - z) = ω₁ * starRingEnd ℂ (Λ₁ (starRingEnd ℂ z))) ∧
    ‖ω₁‖ = ‖ω‖ := by
  dsimp only
  constructor
  · intro z
    rw [hfe z, map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I * (θ : ℂ) * starRingEnd ℂ z) =
        -(Complex.I * (θ : ℂ) * z) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    have hexp : Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - z)) =
        Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) *
          Complex.exp (-(Complex.I * (θ : ℂ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · rw [norm_mul]
    have h1 : ‖Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))‖ = 1 := by
      have harg : Complex.I * (θ : ℂ) * (k : ℂ) = ((θ * k : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]

private lemma nonzero_imag_witness (k θ : ℝ) (hθ : θ ≠ 0) :
    let c : ℂ := Complex.I * (θ : ℂ)
    c.re = 0 ∧ c ≠ 0 ∧
    ∀ z : ℂ, truncLambda 1 c ∅ ((k : ℂ) - z) =
      Complex.exp (c * (k : ℂ)) * starRingEnd ℂ (truncLambda 1 c ∅ (starRingEnd ℂ z)) := by
  dsimp only
  refine ⟨by simp, mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ), ?_⟩
  intro z
  simp only [truncLambda, Finset.prod_empty, one_mul, mul_one]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_344331.main :=
  ⟨⟨hadamard_eq_trunc, hasDerivAt_truncLambda⟩,
   ⟨logDerivSum_symm, c_re_eq_zero⟩,
   ⟨im_logDerivSum_tendsto, c_eq_zero_of_im_zero⟩,
   ⟨twist_functional_eq, nonzero_imag_witness⟩⟩
