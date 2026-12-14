import OMAStatements.S_mo_361304

open OMA.S_mo_361304 MeasureTheory

lemma mo361304_smooth {f : ℝ × ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) (v : ℝ × ℝ) (k : ℕ) :
    ContDiff ℝ k (fun q => fderiv ℝ f q v) :=
  (((hf (k + 1)).fderiv_right (m := k) (by exact_mod_cast le_refl _))).clm_apply contDiff_const

lemma mo361304_hasDerivAt_x {g : ℝ × ℝ → ℂ} (hg : Differentiable ℝ g) (x y : ℝ) :
    HasDerivAt (fun t => g (t, y)) (fderiv ℝ g (x, y) (1, 0)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hg (x, y)).hasFDerivAt.comp_hasDerivAt x h1

lemma mo361304_hasDerivAt_y {g : ℝ × ℝ → ℂ} (hg : Differentiable ℝ g) (x y : ℝ) :
    HasDerivAt (fun t => g (x, t)) (fderiv ℝ g (x, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hg (x, y)).hasFDerivAt.comp_hasDerivAt y h1

lemma mo361304_cs_x {g : ℝ × ℝ → ℂ} (hc : HasCompactSupport g) (y : ℝ) :
    HasCompactSupport (fun t => g (t, y)) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) (fun t ht => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact ht ⟨_, h, rfl⟩

lemma mo361304_cs_y {g : ℝ × ℝ → ℂ} (hc : HasCompactSupport g) (x : ℝ) :
    HasCompactSupport (fun t => g (x, t)) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) (fun t ht => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact ht ⟨_, h, rfl⟩

lemma mo361304_ibp_x {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    {y : ℝ} (hy : y ≠ 0) :
    ∫ t, (Real.log (t ^ 2 + y ^ 2) : ℂ) * fderiv ℝ g (t, y) (1, 0) =
      - ∫ t, ((2 * t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * g (t, y) := by
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + y ^ 2 := fun t => by positivity
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hu : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.log (t ^ 2 + y ^ 2) : ℂ))
      ((2 * t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const (y ^ 2))
    have h2 := h1.log (hpos t).ne'
    have h3 := h2.ofReal_comp
    simpa using h3
  have hcont1 : Continuous (fun t : ℝ => (Real.log (t ^ 2 + y ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Continuous.log (by fun_prop) (fun t => (hpos t).ne'))
  have hcont2 : Continuous (fun t : ℝ => ((2 * t / (t ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Continuous.div (by fun_prop) (by fun_prop) (fun t => (hpos t).ne'))
  have hgc : Continuous g := hg.continuous
  have hv'c : Continuous (fun q : ℝ × ℝ => fderiv ℝ g q (1, 0)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvc : Continuous (fun t : ℝ => g (t, y)) := hgc.comp (by fun_prop)
  have hv'c' : Continuous (fun t : ℝ => fderiv ℝ g (t, y) (1, 0)) := hv'c.comp (by fun_prop)
  have hcs : HasCompactSupport (fun t : ℝ => g (t, y)) := mo361304_cs_x hc y
  have hcs' : HasCompactSupport (fun t : ℝ => fderiv ℝ g (t, y) (1, 0)) :=
    mo361304_cs_x (g := fun q => fderiv ℝ g q (1, 0)) (hc.fderiv_apply ℝ (1, 0)) y
  have := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => (Real.log (t ^ 2 + y ^ 2) : ℂ)) (v := fun t : ℝ => g (t, y))
    (u' := fun t : ℝ => ((2 * t / (t ^ 2 + y ^ 2) : ℝ) : ℂ))
    (v' := fun t : ℝ => fderiv ℝ g (t, y) (1, 0))
    (fun t _ => hu t) (fun t _ => mo361304_hasDerivAt_x hdiff t y)
    ((hcont1.mul hv'c').integrable_of_hasCompactSupport hcs'.mul_left)
    ((hcont2.mul hvc).integrable_of_hasCompactSupport hcs.mul_left)
    ((hcont1.mul hvc).integrable_of_hasCompactSupport hcs.mul_left)
  exact this

lemma mo361304_ibp_y {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    {x : ℝ} (hx : x ≠ 0) :
    ∫ t, (Real.log (x ^ 2 + t ^ 2) : ℂ) * fderiv ℝ g (x, t) (0, 1) =
      - ∫ t, ((2 * t / (x ^ 2 + t ^ 2) : ℝ) : ℂ) * g (x, t) := by
  have hpos : ∀ t : ℝ, 0 < x ^ 2 + t ^ 2 := fun t => by positivity
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hu : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.log (x ^ 2 + t ^ 2) : ℂ))
      ((2 * t / (x ^ 2 + t ^ 2) : ℝ) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add (x ^ 2))
    have h2 := h1.log (hpos t).ne'
    have h3 := h2.ofReal_comp
    simpa using h3
  have hcont1 : Continuous (fun t : ℝ => (Real.log (x ^ 2 + t ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Continuous.log (by fun_prop) (fun t => (hpos t).ne'))
  have hcont2 : Continuous (fun t : ℝ => ((2 * t / (x ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Continuous.div (by fun_prop) (by fun_prop) (fun t => (hpos t).ne'))
  have hgc : Continuous g := hg.continuous
  have hv'c : Continuous (fun q : ℝ × ℝ => fderiv ℝ g q (0, 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvc : Continuous (fun t : ℝ => g (x, t)) := hgc.comp (by fun_prop)
  have hv'c' : Continuous (fun t : ℝ => fderiv ℝ g (x, t) (0, 1)) := hv'c.comp (by fun_prop)
  have hcs : HasCompactSupport (fun t : ℝ => g (x, t)) := mo361304_cs_y hc x
  have hcs' : HasCompactSupport (fun t : ℝ => fderiv ℝ g (x, t) (0, 1)) :=
    mo361304_cs_y (g := fun q => fderiv ℝ g q (0, 1)) (hc.fderiv_apply ℝ (0, 1)) x
  have := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => (Real.log (x ^ 2 + t ^ 2) : ℂ)) (v := fun t : ℝ => g (x, t))
    (u' := fun t : ℝ => ((2 * t / (x ^ 2 + t ^ 2) : ℝ) : ℂ))
    (v' := fun t : ℝ => fderiv ℝ g (x, t) (0, 1))
    (fun t _ => hu t) (fun t _ => mo361304_hasDerivAt_y hdiff x t)
    ((hcont1.mul hv'c').integrable_of_hasCompactSupport hcs'.mul_left)
    ((hcont2.mul hvc).integrable_of_hasCompactSupport hcs.mul_left)
    ((hcont1.mul hvc).integrable_of_hasCompactSupport hcs.mul_left)
  exact this

lemma mo361304_sq_bounds (p : ℝ × ℝ) :
    ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
  have h2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
  have e1 : p.1 ^ 2 = |p.1| ^ 2 := (sq_abs _).symm
  have e2 : p.2 ^ 2 = |p.2| ^ 2 := (sq_abs _).symm
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |p.1| |p.2| with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    · rw [max_eq_left h]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · have h1' : |p.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2' : |p.2| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith

lemma mo361304_log_bound (R : ℝ) (hR : 1 ≤ R) (p : ℝ × ℝ) (hp : 0 < ‖p‖) (hpR : ‖p‖ ≤ R) :
    |Real.log (p.1 ^ 2 + p.2 ^ 2)| ≤ (2 * R ^ 2 + R + 2) * ‖p‖ ^ (-1 : ℝ) := by
  obtain ⟨hl, hu⟩ := mo361304_sq_bounds p
  set m := ‖p‖ with hm
  set s := p.1 ^ 2 + p.2 ^ 2 with hs
  have hm2 : 0 < m ^ 2 := by positivity
  have hlog1 : 2 * Real.log m ≤ Real.log s := by
    have := Real.log_le_log hm2 hl
    rwa [Real.log_pow] at this
  have hlog2 : Real.log s ≤ 1 + 2 * Real.log m := by
    have := Real.log_le_log (by linarith) hu
    rw [Real.log_mul (by norm_num) hm2.ne', Real.log_pow] at this
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast at this
    linarith
  have hlm : |Real.log m| * m ≤ 1 + R ^ 2 := by
    rcases le_total m 1 with h | h
    · have : -Real.log m ≤ m⁻¹ := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
        rw [Real.log_inv] at this
        linarith [inv_pos.2 hp]
      have hneg : Real.log m ≤ 0 := Real.log_nonpos hp.le h
      rw [abs_of_nonpos hneg]
      calc -Real.log m * m ≤ m⁻¹ * m := by gcongr
        _ = 1 := inv_mul_cancel₀ hp.ne'
        _ ≤ 1 + R ^ 2 := by nlinarith
    · have hpos : 0 ≤ Real.log m := Real.log_nonneg h
      rw [abs_of_nonneg hpos]
      have : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hp
      nlinarith
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hp]
  have habs : |Real.log s| ≤ 2 * |Real.log m| + 1 := by
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log m); linarith [abs_nonneg (Real.log m)]
    · have := le_abs_self (Real.log m); linarith
  calc |Real.log s| * m ≤ (2 * |Real.log m| + 1) * m := by gcongr
    _ = 2 * (|Real.log m| * m) + m := by ring
    _ ≤ 2 * (1 + R ^ 2) + R := by linarith
    _ ≤ _ := by linarith

lemma mo361304_integrable_of_bound {F : ℝ × ℝ → ℂ} (hF : AEStronglyMeasurable F volume)
    (hc : HasCompactSupport F) (C : ℝ)
    (h : ∀ p : ℝ × ℝ, p ≠ 0 → ‖F p‖ ≤ C * ‖p‖ ^ (-1 : ℝ)) : Integrable F := by
  suffices hloc : LocallyIntegrable F volume from
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport F)).1
      (hloc.integrableOn_isCompact hc.isCompact)
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := C) (by rw [hfr]; norm_num)
    (by rw [hfr]; norm_num) ?_ hF
  have hne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with p hp
  simpa using h p hp

lemma mo361304_integrable_weight {w : ℝ × ℝ → ℝ} (hw : Measurable w)
    (hb : ∀ R : ℝ, 1 ≤ R → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ p : ℝ × ℝ, 0 < ‖p‖ → ‖p‖ ≤ R →
      |w p| ≤ C₁ * ‖p‖ ^ (-1 : ℝ))
    {g : ℝ × ℝ → ℂ} (hgc : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun p => (w p : ℂ) * g p) := by
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hc
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨C₁, hC₁, hb'⟩ := hb (max R0 1) (le_max_right _ _)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  refine mo361304_integrable_of_bound
    ((Complex.measurable_ofReal.comp hw).aestronglyMeasurable.mul hgc.aestronglyMeasurable)
    hc.mul_left (C₁ * max B 0) (fun p hp => ?_)
  by_cases hgp : g p = 0
  · simp only [hgp, mul_zero, norm_zero]
    positivity
  · have hpt : p ∈ tsupport g := subset_tsupport _ hgp
    have hpR : ‖p‖ ≤ max R0 1 := (hR0 p hpt).trans (le_max_left _ _)
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have h1 := hb' p hpos hpR
    have h2 : ‖g p‖ ≤ max B 0 := (hB p).trans (le_max_left _ _)
    have h3 : 0 ≤ ‖p‖ ^ (-1 : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |w p| * ‖g p‖ ≤ (C₁ * ‖p‖ ^ (-1 : ℝ)) * max B 0 := by gcongr
      _ = _ := by ring

lemma mo361304_int_log {g : ℝ × ℝ → ℂ} (hgc : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun p : ℝ × ℝ => (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) * g p) := by
  refine mo361304_integrable_weight (w := fun p : ℝ × ℝ => Real.log (p.1 ^ 2 + p.2 ^ 2))
    (Real.measurable_log.comp (by fun_prop)) ?_ hgc hc
  intro R hR
  exact ⟨2 * R ^ 2 + R + 2, by positivity, fun p hp hpR => mo361304_log_bound R hR p hp hpR⟩

lemma mo361304_grad_bound (p : ℝ × ℝ) (hp : 0 < ‖p‖) (x : ℝ) (hx : |x| ≤ ‖p‖) :
    |2 * x / (p.1 ^ 2 + p.2 ^ 2)| ≤ 2 * ‖p‖ ^ (-1 : ℝ) := by
  obtain ⟨hl, _⟩ := mo361304_sq_bounds p
  have hs : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (by positivity) hl
  rw [Real.rpow_neg_one, abs_div, abs_of_pos hs, abs_mul, abs_two, div_le_iff₀ hs]
  have : 2 * |x| ≤ 2 * ‖p‖ := by linarith
  calc 2 * |x| ≤ 2 * ‖p‖ := this
    _ = 2 * ‖p‖⁻¹ * ‖p‖ ^ 2 := by field_simp
    _ ≤ 2 * ‖p‖⁻¹ * (p.1 ^ 2 + p.2 ^ 2) := by gcongr

lemma mo361304_int_gx {g : ℝ × ℝ → ℂ} (hgc : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun p : ℝ × ℝ => ((2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * g p) := by
  refine mo361304_integrable_weight (w := fun p : ℝ × ℝ => 2 * p.1 / (p.1 ^ 2 + p.2 ^ 2))
    (by fun_prop) ?_ hgc hc
  intro R _
  refine ⟨2, by norm_num, fun p hp _ => ?_⟩
  exact mo361304_grad_bound p hp p.1
    (by simpa [Real.norm_eq_abs] using norm_fst_le p)

lemma mo361304_int_gy {g : ℝ × ℝ → ℂ} (hgc : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun p : ℝ × ℝ => ((2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * g p) := by
  refine mo361304_integrable_weight (w := fun p : ℝ × ℝ => 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2))
    (by fun_prop) ?_ hgc hc
  intro R _
  refine ⟨2, by norm_num, fun p hp _ => ?_⟩
  exact mo361304_grad_bound p hp p.2
    (by simpa [Real.norm_eq_abs] using norm_snd_le p)

lemma mo361304_stepA_x {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ p : ℝ × ℝ, (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) * fderiv ℝ g p (1, 0) =
      - ∫ p : ℝ × ℝ, ((2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * g p := by
  have hv'c : Continuous (fun q : ℝ × ℝ => fderiv ℝ g q (1, 0)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI1 := mo361304_int_log hv'c (hc.fderiv_apply ℝ (1, 0))
  have hI2 := mo361304_int_gx hg.continuous hc
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]), ← integral_neg]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with y hy
  exact mo361304_ibp_x hg hc hy

lemma mo361304_stepA_y {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ p : ℝ × ℝ, (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) * fderiv ℝ g p (0, 1) =
      - ∫ p : ℝ × ℝ, ((2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * g p := by
  have hv'c : Continuous (fun q : ℝ × ℝ => fderiv ℝ g q (0, 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI1 := mo361304_int_log hv'c (hc.fderiv_apply ℝ (0, 1))
  have hI2 := mo361304_int_gy hg.continuous hc
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod _ (by rwa [← Measure.volume_eq_prod]), ← integral_neg]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  exact mo361304_ibp_y hg hc hx

lemma mo361304_ftc {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (θ : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)
      = - f (0, 0) := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hpath : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ))
      (Real.cos θ, Real.sin θ) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r * Real.cos θ) (1 * Real.cos θ) r :=
      (hasDerivAt_id r).mul_const _
    have h2 : HasDerivAt (fun r : ℝ => r * Real.sin θ) (1 * Real.sin θ) r :=
      (hasDerivAt_id r).mul_const _
    simpa using h1.prodMk h2
  have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ))
      (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) r :=
    fun r => (hdiff _).hasFDerivAt.comp_hasDerivAt r (hpath r)
  have hcont : Continuous (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ)) :=
    hf.continuous.comp (by fun_prop)
  have hder_cont : Continuous (fun r : ℝ =>
      fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (by fun_prop)
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.exists_norm_le
  have hzero : ∀ r : ℝ, 2 * |R0| + 1 < |r| → f (r * Real.cos θ, r * Real.sin θ) = 0 := by
    intro r hr
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR0 _ hmem
    have h2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      calc _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = r ^ 2 := by rw [this, mul_one]
    have hb := (mo361304_sq_bounds (r * Real.cos θ, r * Real.sin θ)).2
    simp only at hb
    rw [h2] at hb
    have hn : ‖(r * Real.cos θ, r * Real.sin θ)‖ ^ 2 ≤ R0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    have h4 : R0 ^ 2 = |R0| ^ 2 := (sq_abs R0).symm
    nlinarith [abs_nonneg r, abs_nonneg R0]
  have hder0 : ∀ r : ℝ, 2 * |R0| + 1 < |r| →
      fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ) = 0 := by
    intro r hr
    have hev : (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ)) =ᶠ[nhds r] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with t ht
      exact hzero t ht
    exact (hder r).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hev)
  have hcs : HasCompactSupport (fun r : ℝ =>
      fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * |R0| + 1)) (b := 2 * |R0| + 1))
      (fun r hr => hder0 r ?_)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl h)
  have htend : Filter.Tendsto (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (2 * |R0| + 1)] with r hr
    exact (hzero r (by rwa [abs_of_pos (lt_of_le_of_lt (by positivity) hr)])).symm
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (f := fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ))
    (f' := fun r : ℝ => fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ))
    hcont.continuousWithinAt (fun r _ => hder r)
    (hder_cont.integrable_of_hasCompactSupport hcs).integrableOn htend
  simpa using this

lemma mo361304_pointwise (r θ : ℝ) (hr : 0 < r) (A B : ℂ) :
    r • (((2 * (r * Real.cos θ) / ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) : ℝ) : ℂ) * A +
      ((2 * (r * Real.sin θ) / ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) : ℝ) : ℂ) * B) =
    2 * ((Real.cos θ : ℂ) * A + (Real.sin θ : ℂ) * B) := by
  have h2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    calc _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [this, mul_one]
  rw [h2, Complex.real_smul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp

lemma mo361304_lin (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ) (θ : ℝ) :
    fderiv ℝ f q (Real.cos θ, Real.sin θ) =
      (Real.cos θ : ℂ) * fderiv ℝ f q (1, 0) + (Real.sin θ : ℂ) * fderiv ℝ f q (0, 1) := by
  have : ((Real.cos θ, Real.sin θ) : ℝ × ℝ) = Real.cos θ • ((1 : ℝ), (0 : ℝ)) +
      Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

lemma mo361304_phi_zero {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ T : ℝ, ∀ r θ : ℝ, T < |r| →
      fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ) = 0 := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨2 * |R0| + 1, fun r θ hr => ?_⟩
  have hpath : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ))
      (Real.cos θ, Real.sin θ) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r * Real.cos θ) (1 * Real.cos θ) r :=
      (hasDerivAt_id r).mul_const _
    have h2 : HasDerivAt (fun r : ℝ => r * Real.sin θ) (1 * Real.sin θ) r :=
      (hasDerivAt_id r).mul_const _
    simpa using h1.prodMk h2
  have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ))
      (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) r :=
    fun r => (hdiff _).hasFDerivAt.comp_hasDerivAt r (hpath r)
  have hzero : ∀ r : ℝ, 2 * |R0| + 1 < |r| → f (r * Real.cos θ, r * Real.sin θ) = 0 := by
    intro r hr
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR0 _ hmem
    have h2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      calc _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = r ^ 2 := by rw [this, mul_one]
    have hb := (mo361304_sq_bounds (r * Real.cos θ, r * Real.sin θ)).2
    simp only at hb
    rw [h2] at hb
    have hn : ‖(r * Real.cos θ, r * Real.sin θ)‖ ^ 2 ≤ R0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    have h4 : R0 ^ 2 = |R0| ^ 2 := (sq_abs R0).symm
    nlinarith [abs_nonneg r, abs_nonneg R0]
  have hev : (fun r : ℝ => f (r * Real.cos θ, r * Real.sin θ)) =ᶠ[nhds r] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with t ht
    exact hzero t ht
  exact (hder r).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hev)

lemma mo361304_stepB {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ p : ℝ × ℝ, (((2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * fderiv ℝ f p (1, 0) +
      ((2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * fderiv ℝ f p (0, 1)) =
      -(4 * Real.pi : ℂ) * f (0, 0) := by
  obtain ⟨T, hT⟩ := mo361304_phi_zero hf hc
  have hΦc : Continuous (fun z : ℝ × ℝ =>
      fderiv ℝ f (z.1 * Real.cos z.2, z.1 * Real.sin z.2) (Real.cos z.2, Real.sin z.2)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)
  rw [← integral_comp_polarCoord_symm]
  have hcongr : ∫ p in polarCoord.target, p.1 • (((2 * (polarCoord.symm p).1 /
      ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) : ℝ) : ℂ) *
        fderiv ℝ f (polarCoord.symm p) (1, 0) +
      ((2 * (polarCoord.symm p).2 / ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) : ℝ)
        : ℂ) * fderiv ℝ f (polarCoord.symm p) (0, 1)) =
      ∫ p in polarCoord.target, (2 : ℂ) *
        fderiv ℝ f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) (Real.cos p.2, Real.sin p.2) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet (fun p hp => ?_)
    have hp1 : 0 < p.1 := by rw [polarCoord_target] at hp; exact hp.1
    simp only [polarCoord_symm_apply]
    rw [mo361304_pointwise p.1 p.2 hp1, mo361304_lin]
  rw [hcongr, polarCoord_target]
  have hint : IntegrableOn (fun z : ℝ × ℝ => (2 : ℂ) *
      fderiv ℝ f (z.1 * Real.cos z.2, z.1 * Real.sin z.2) (Real.cos z.2, Real.sin z.2))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hK : IntegrableOn (fun z : ℝ × ℝ => (2 : ℂ) *
        fderiv ℝ f (z.1 * Real.cos z.2, z.1 * Real.sin z.2) (Real.cos z.2, Real.sin z.2))
        (Set.Icc (-|T|) |T| ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
      (continuous_const.mul hΦc).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    refine hK.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
    have hr0 : 0 < r := hr
    have hn' : ¬ (r ∈ Set.Icc (-|T|) |T|) := fun h => hn ⟨h, Set.Ioo_subset_Icc_self hθ⟩
    have hlt : |T| < r := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn'
      rcases hn' with h | h
      · linarith [abs_nonneg T]
      · exact h
    have := hT r θ (lt_of_le_of_lt (le_abs_self T) (by rwa [abs_of_pos hr0]))
    simp [this]
  have hint' : Integrable (fun z : ℝ × ℝ => (2 : ℂ) *
      fderiv ℝ f (z.1 * Real.cos z.2, z.1 * Real.sin z.2) (Real.cos z.2, Real.sin z.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint']
  have hinner : ∀ θ : ℝ, ∫ r in Set.Ioi (0 : ℝ), (2 : ℂ) *
      fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ) = -(2 * f (0, 0)) := by
    intro θ
    rw [integral_const_mul, mo361304_ftc hf hc θ]
    ring
  simp_rw [hinner]
  rw [setIntegral_const]
  simp only [Measure.real, Real.volume_Ioo, smul_neg]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  rw [Complex.real_smul]
  push_cast
  ring

lemma mo361304_main (f : ℝ × ℝ → ℂ) (hf : ∀ k : ℕ, ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ∫ p : ℝ × ℝ, (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
      ((1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1))) = (Real.pi : ℂ) * f (0, 0) := by
  have hA : ContDiff ℝ 1 (fun q => fderiv ℝ f q (1, 0)) := by
    simpa using mo361304_smooth hf (1, 0) 1
  have hB : ContDiff ℝ 1 (fun q => fderiv ℝ f q (0, 1)) := by
    simpa using mo361304_smooth hf (0, 1) 1
  have hAc : HasCompactSupport (fun q => fderiv ℝ f q (1, 0)) := hc.fderiv_apply ℝ (1, 0)
  have hBc : HasCompactSupport (fun q => fderiv ℝ f q (0, 1)) := hc.fderiv_apply ℝ (0, 1)
  have hf1 : ContDiff ℝ 1 f := by simpa using hf 1
  have hA' : Continuous (fun p : ℝ × ℝ =>
      fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0)) :=
    (hA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hB' : Continuous (fun p : ℝ × ℝ =>
      fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1)) :=
    (hB.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 := mo361304_int_log hA' (hAc.fderiv_apply ℝ (1, 0))
  have i2 := mo361304_int_log hB' (hBc.fderiv_apply ℝ (0, 1))
  have i3 := mo361304_int_gx hA.continuous hAc
  have i4 := mo361304_int_gy hB.continuous hBc
  have e1 : ∀ p : ℝ × ℝ, (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
      ((1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1))) =
      (1 / 4 : ℂ) * ((Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
        fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1)) := fun p => by ring
  simp_rw [e1]
  rw [integral_const_mul, integral_add i1 i2, mo361304_stepA_x hA hAc, mo361304_stepA_y hB hBc,
    ← neg_add, ← integral_add i3 i4, mo361304_stepB hf1 hc]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_361304.main := by
  intro f hf hc
  exact mo361304_main f hf hc
