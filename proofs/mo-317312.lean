import OMAStatements.S_mo_317312

open OMA.S_mo_317312 Filter Set
open scoped Topology

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev approach {n : ℕ} (C : Set (Space n)) (x d : Space n) :=
  (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) ⊓ 𝓟 {p : ℝ × Space n | x + p.1 • p.2 ∈ C}

private lemma feas {n : ℕ} (C : Set (Space n)) (x d : Space n) :
    ∀ᶠ p in approach C x d, x + p.1 • p.2 ∈ C :=
  (eventually_mem_principal _).filter_mono inf_le_right

theorem OMA.solution : type_of% @OMA.S_mo_317312.main := by
  intro n C f x hx hf
  have hmin : IsLocalMinOn f C x ↔ (0 : Space n) ∈ constrainedSubdiff f C x := by
    rw [show (0 : Space n) ∈ constrainedSubdiff f C x ↔ IsMinOn f C x by
      simp [constrainedSubdiff, IsMinOn, IsMinFilter, eventually_principal]]
    exact ⟨fun hm => IsMinOn.of_isLocalMinOn_of_convexOn hx hm hf, IsMinOn.localize⟩
  refine ⟨hmin, ?_, ?_⟩
  · intro g hg d
    rw [secondSubderiv, liminf_eq]
    apply le_sSup
    filter_upwards [feas C x d] with p hp
    have h := hg _ hp
    rw [add_sub_cancel_left, inner_smul_right] at h
    exact EReal.coe_nonneg.mpr (div_nonneg (by linarith) (by positivity))
  constructor
  · rintro ⟨α, hα, δ, hδ, hq⟩
    refine ⟨hmin.mp ?_, ?_⟩
    · change ∀ᶠ y in 𝓝[C] x, f x ≤ f y
      filter_upwards [inter_mem_nhdsWithin C (Metric.ball_mem_nhds x hδ)] with y h
      exact (le_add_of_nonneg_right (by positivity)).trans (hq y h.1 (mem_ball_iff_norm.1 h.2))
    · intro d hd
      let F := approach C x d
      have ht : Tendsto Prod.fst F (𝓝[>] (0 : ℝ)) := tendsto_fst.mono_left inf_le_left
      have hv : Tendsto Prod.snd F (𝓝 d) := tendsto_snd.mono_left inf_le_left
      have hsmall : ∀ᶠ p in F, ‖p.1 • p.2‖ < δ := by
        have h := (ht.mono_right nhdsWithin_le_nhds).smul hv |>.norm
        simp only [zero_smul, norm_zero] at h
        exact h.eventually (Iio_mem_nhds hδ)
      have h0 : 0 < α * ‖d‖ ^ 2 := by
        have := norm_pos_iff.mpr hd
        positivity
      have hlower : ∀ᶠ p in F, α * ‖d‖ ^ 2 / 2 < α * ‖p.2‖ ^ 2 :=
        (tendsto_const_nhds.mul (hv.norm.pow 2)).eventually (Ioi_mem_nhds (half_lt_self h0))
      refine lt_of_lt_of_le (EReal.coe_pos.mpr (half_pos h0)) ?_
      rw [secondSubderiv, liminf_eq]
      apply le_sSup
      filter_upwards [ht.eventually self_mem_nhdsWithin, hsmall, hlower, feas C x d]
        with p hp hs hl hC
      have hp0 : 0 < p.1 := hp
      have hg := hq _ hC (by simpa only [add_sub_cancel_left] using hs)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp0.le] at hg
      rw [inner_zero_left, mul_zero, sub_zero, EReal.coe_le_coe_iff,
        le_div_iff₀ (show 0 < p.1 ^ 2 / 2 by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ p.1 ^ 2 / 2 by positivity)
      linear_combination hg + hmul
  · rintro ⟨_, hpos⟩
    by_contra hnot
    unfold HasQuadraticGrowthOn at hnot
    push Not at hnot
    let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hε k : 0 < ε k := Nat.one_div_pos_of_nat
    have hex k := hnot (ε k) (hε k) (ε k) (hε k)
    choose y hyC hyclose hybad using hex
    let t (k : ℕ) := ‖y k - x‖
    have ht k : 0 < t k := norm_pos_iff.2 fun he => by
      have h := hybad k
      simp [sub_eq_zero.1 he] at h
    let u (k : ℕ) := (t k)⁻¹ • (y k - x)
    have hu k : u k ∈ Metric.sphere (0 : Space n) 1 := by
      rw [mem_sphere_zero_iff_norm, show u k = (t k)⁻¹ • (y k - x) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (ht k).le)]
      exact inv_mul_cancel₀ (ht k).ne'
    obtain ⟨d, hd, φ, hφ, hφu⟩ := (isCompact_sphere (0 : Space n) 1).tendsto_subseq hu
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    let p (j : ℕ) := (t (φ j), u (φ j))
    have he : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have htp : Tendsto (t ∘ φ) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨squeeze_zero (fun j => (ht (φ j)).le) (fun j => (hyclose (φ j)).le) he,
          Eventually.of_forall fun j => ht (φ j)⟩
    have hpoint j : x + (p j).1 • (p j).2 = y (φ j) := by
      simp [p, u, smul_smul, (ht (φ j)).ne']
    have hp : Tendsto p atTop (approach C x d) :=
      tendsto_inf.mpr ⟨htp.prodMk hφu,
        tendsto_principal.mpr (Eventually.of_forall fun j => by
          change x + (p j).1 • (p j).2 ∈ C
          rw [hpoint]
          exact hyC (φ j))⟩
    obtain ⟨b, hb, hdlim⟩ := EReal.exists_between_coe_real (hpos d hd0)
    unfold secondSubderiv at hdlim
    have hbig := hp.eventually (eventually_lt_of_lt_liminf hdlim)
    obtain ⟨j, hj, heps⟩ := (hbig.and (he.eventually (Iio_mem_nhds (EReal.coe_pos.mp hb)))).exists
    have htj : 0 < (p j).1 := ht (φ j)
    have hden : 0 < (p j).1 ^ 2 / 2 := by positivity
    rw [hpoint, inner_zero_left, mul_zero, sub_zero, EReal.coe_lt_coe_iff, lt_div_iff₀ hden] at hj
    have hmul := mul_lt_mul_of_pos_right heps hden
    have hbad := hybad (φ j)
    change f (y (φ j)) < f x + ε (φ j) / 2 * (p j).1 ^ 2 at hbad
    dsimp only [Function.comp_apply] at hmul
    linarith
