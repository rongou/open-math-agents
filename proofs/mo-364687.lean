import OMAStatements.S_mo_364687

/-
Crux: recovery of the mixed output norm by finite simple tests.

For every type Y with a measurable space structure, every measure ν on Y
with SigmaFinite ν, every q, s : ℝ≥0∞ with 1 ≤ q and 1 ≤ s, every
N : ℕ, every f : ℕ → Y → ℂ such that each f j is measurable and
f j = 0 for all j ≥ N, and every C : ℝ≥0∞, suppose that for every
g : ℕ → Y → ℂ with IsFiniteSimpleSeq ν g and
mixedNorm ν (conjExp q) (conjExp s) g ≤ 1, one has

  (∫⁻ y, ∑' j : ℕ, ‖f j y‖ₑ * ‖g j y‖ₑ ∂ν) ≤ C.

Then mixedNorm ν q s f ≤ C. Here conjExp t denotes
(ENNReal.ofReal (1 - t.toReal⁻¹))⁻¹.
-/

open MeasureTheory Set Filter OMA.S_mo_364687
open scoped ENNReal NNReal BigOperators Topology
open Complex.HadamardThreeLines

noncomputable section

private theorem interp_ne_zero {a b c : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : IsInterpExp θ a b c) : c ≠ 0 := by
  intro hc
  have hi : a⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr ha
  have hj : b⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hb
  have hle : ENNReal.ofReal (1 - θ) * a⁻¹ + ENNReal.ofReal θ * b⁻¹ ≤ 1 := by
    calc
      _ ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 :=
        add_le_add (mul_le_mul_right hi _) (mul_le_mul_right hj _)
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hθ₀]
        simp
  rw [IsInterpExp, hc, ENNReal.inv_zero] at h
  exact (not_le_of_gt ENNReal.one_lt_top) (h.trans_le hle)

private theorem recip_interp {a b c : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsInterpExp θ a b c) :
    c.toReal⁻¹ = (1 - θ) * a.toReal⁻¹ + θ * b.toReal⁻¹ := by
  unfold IsInterpExp at h
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simpa using ha))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simpa using hb))] at hh
  simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal, hθ₀,
    sub_nonneg.mpr hθ₁] using hh

private theorem ell_as_lp (s : ℝ≥0∞) (hs : s ≠ 0) (v : ℕ → ℂ) :
    ellNorm s v = eLpNorm v s Measure.count := by
  by_cases ht : s = ⊤
  · subst s
    rw [ellNorm, if_pos rfl, eLpNorm_exponent_top, eLpNormEssSup]
    apply le_antisymm
    · refine iSup_le fun j => ?_
      by_contra! hj
      have h := ae_le_essSup (μ := (Measure.count : Measure ℕ))
        (f := fun j => ‖v j‖ₑ)
      have he : ∀ᵐ k ∂(Measure.count : Measure ℕ), k ≠ j :=
        h.mono fun k hk hkj => hj.not_ge (hkj ▸ hk)
      rw [ae_iff] at he
      simpa using he
    · exact essSup_le_of_ae_le _ (Eventually.of_forall fun j => le_iSup (fun j => ‖v j‖ₑ) j)
  · rw [ellNorm, if_neg ht, eLpNorm_eq_lintegral_rpow_enorm_toReal hs ht, lintegral_count]

private theorem mixed_as_lp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p r : ℝ≥0∞) (hp : p ≠ 0) (hr : r ≠ 0) (f : ℕ → X → ℂ) :
    mixedNorm μ p r f =
      eLpNorm (fun x => eLpNorm (fun j => f j x) r Measure.count) p μ := by
  by_cases ht : p = ⊤
  · subst p
    simp only [mixedNorm, if_true, eLpNorm_exponent_top, eLpNormEssSup, enorm_eq_self,
      ell_as_lp r hr]
  · simp only [mixedNorm, if_neg ht, eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht,
      enorm_eq_self, ell_as_lp r hr]

private theorem eLp_mono_raw {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) {f g : X → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_enorm_ae (h.mono fun _ hx => (by simpa only [enorm_eq_self] using hx))

private theorem ell_measurable {X : Type*} [MeasurableSpace X]
    (s : ℝ≥0∞) {f : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => ellNorm s (fun j => f j x)) := by
  unfold ellNorm
  split
  · exact Measurable.iSup fun j => (hf j).enorm
  · exact ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.tsum fun j => ENNReal.continuous_rpow_const.measurable.comp (hf j).enorm)

private theorem mixed_mono {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0) {f g : ℕ → X → ℂ}
    (h : ∀ᵐ x ∂μ, ∀ j, ‖f j x‖ₑ ≤ ‖g j x‖ₑ) :
    mixedNorm μ p r f ≤ mixedNorm μ p r g := by
  simp only [mixed_as_lp μ p r hp hr]
  exact eLp_mono_raw μ p (h.mono fun x hx => eLpNorm_mono_enorm hx)

private theorem mixed_coord {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0) (f : ℕ → X → ℂ) (j : ℕ) :
    eLpNorm (f j) p μ ≤ mixedNorm μ p r f := by
  rw [mixed_as_lp μ p r hp hr]
  apply eLpNorm_mono_enorm
  intro x
  simp only [enorm_eq_self, ← ell_as_lp r hr]
  by_cases ht : r = ⊤
  · simpa [ellNorm, ht] using le_iSup (fun k => ‖f k x‖ₑ) j
  · rw [ellNorm, if_neg ht]
    have hpos : 0 < r.toReal := ENNReal.toReal_pos hr ht
    have hpow : (‖f j x‖ₑ ^ r.toReal) ^ (1 / r.toReal) = ‖f j x‖ₑ := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one]
    rw [← hpow]
    exact ENNReal.rpow_le_rpow (ENNReal.le_tsum j) (by positivity)

private theorem mixed_add_norm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {f g : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) :
    mixedNorm μ p r (f + g) ≤ mixedNorm μ p r f + mixedNorm μ p r g := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  simp only [mixed_as_lp μ p r hp0 hr0]
  have h1 : AEStronglyMeasurable (fun x => eLpNorm (fun j => f j x) r Measure.count) μ := by
    simpa only [← ell_as_lp r hr0] using (ell_measurable r hf).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun x => eLpNorm (fun j => g j x) r Measure.count) μ := by
    simpa only [← ell_as_lp r hr0] using (ell_measurable r hg).aestronglyMeasurable
  refine (eLp_mono_raw μ p (Eventually.of_forall (fun x => ?_))).trans (eLpNorm_add_le h1 h2 hp)
  exact eLpNorm_add_le (measurable_of_countable (fun j : ℕ => f j x)).aestronglyMeasurable
    (measurable_of_countable (fun j : ℕ => g j x)).aestronglyMeasurable hr

private theorem normingSeminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Seminorm ℂ E) (v : E) :
    ∃ g : E →ₗ[ℂ] ℂ, ‖g v‖ = P v ∧ ∀ x, ‖g x‖ ≤ P x := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simp, fun x => by simp [apply_nonneg]⟩
  let S : Submodule ℂ E := Submodule.span ℂ {v}
  obtain ⟨L, -, hL⟩ := exists_dual_vector'' ℂ v
  let g : Module.Dual ℂ S := (↑(P v / ‖v‖) : ℂ) • (L.toLinearMap.comp S.subtype)
  have norm_g (x : S) : ‖g x‖ = P (x : E) := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
    change a • v = (x : E) at ha
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hP : 0 ≤ P v := apply_nonneg _ _
    change ‖(↑(P v / ‖v‖) : ℂ) * L (x : E)‖ = P (x : E)
    rw [← ha, map_smul, smul_eq_mul, hL, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hP (norm_nonneg _)),
      abs_of_nonneg (norm_nonneg _), map_smul_eq_mul]
    field_simp <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v),
      mul_comm, mul_left_comm, mul_assoc]
  obtain ⟨G, hG, hdom⟩ := Module.Dual.exists_extension_of_le_seminorm S g
    (fun x => (norm_g x).le)
  let w : S := ⟨v, Submodule.mem_span_singleton_self v⟩
  exact ⟨G, by change ‖G (w : E)‖ = P (w : E); rw [hG, norm_g], hdom⟩

private theorem seminormThreeLines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (P : Seminorm ℂ E) (F : ℂ → E) (hF : Differentiable ℂ F)
    (B : ℝ) (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ B)
    {θ a₀ a₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (h₀ : ∀ z : ℂ, z.re = 0 → P (F z) ≤ a₀)
    (h₁ : ∀ z : ℂ, z.re = 1 → P (F z) ≤ a₁) :
    P (F θ) ≤ a₀ ^ (1 - θ) * a₁ ^ θ := by
  obtain ⟨g, heq, hg⟩ := normingSeminorm P (F θ)
  let G : E →L[ℂ] ℂ := g.toContinuousLinearMap
  let f : ℂ → ℂ := fun z => G (F z)
  have hdom (z : ℂ) : ‖f z‖ ≤ P (F z) := hg _
  have hbdd : BddAbove (norm ∘ f '' verticalClosedStrip 0 1) := by
    refine ⟨‖G‖ * B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (G.le_opNorm (F z)).trans (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _))
  have hf : Differentiable ℂ f := G.differentiable.comp hF
  have hz : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
    simpa [verticalClosedStrip] using And.intro hθ₀.le hθ₁.le
  have hh := norm_le_interpStrip_of_mem_verticalClosedStrip₀₁ f hz hf.diffContOnCl hbdd
  have hx₀ : sSupNormIm f 0 ≤ a₀ := by
    apply csSup_le
    · exact ⟨‖f 0‖, by exact ⟨0, by simp, rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hdom z).trans (h₀ z hz)
  have hx₁ : sSupNormIm f 1 ≤ a₁ := by
    apply csSup_le
    · exact ⟨‖f 1‖, by exact ⟨1, by simp, rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hdom z).trans (h₁ z hz)
  change ‖f (θ : ℂ)‖ = P (F θ) at heq
  rw [← heq]
  refine hh.trans ?_
  by_cases hzero : sSupNormIm f 0 = 0 ∨ sSupNormIm f 1 = 0
  · rw [interpStrip_eq_of_zero f _ hzero, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg ha₀ _) (Real.rpow_nonneg ha₁ _)
  · push_neg at hzero
    have hp₀ : 0 < sSupNormIm f 0 :=
      lt_of_le_of_ne (sSupNormIm_nonneg f 0) hzero.1.symm
    have hp₁ : 0 < sSupNormIm f 1 :=
      lt_of_le_of_ne (sSupNormIm_nonneg f 1) hzero.2.symm
    rw [interpStrip_eq_of_pos f _ hp₀ hp₁, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hp₀, Complex.norm_cpow_eq_rpow_re_of_pos hp₁]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    exact mul_le_mul (Real.rpow_le_rpow hp₀.le hx₀ (by linarith))
      (Real.rpow_le_rpow hp₁.le hx₁ hθ₀.le) (by positivity) (by positivity)

private def tilt (p t : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 1 else p.toReal * t.toReal⁻¹

private def powerOnSupport (a : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  if a = 0 then 0 else a ^ t

private theorem unitPower {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {a : X → ℝ≥0∞} {p t : ℝ≥0∞} (hp : p ≠ 0) (ht : t ≠ 0)
    (htop : p = ⊤ → t = ⊤) (h : eLpNorm a p μ ≤ 1) :
    eLpNorm (fun x => powerOnSupport (a x) (tilt p t)) t μ ≤ 1 := by
  by_cases hptop : p = ⊤
  · obtain rfl := hptop
    obtain rfl := htop rfl
    have he : (fun x => powerOnSupport (a x) (tilt ⊤ ⊤)) = a := by
      funext x
      by_cases hx : a x = 0 <;> simp [tilt, powerOnSupport, hx]
    rwa [he]
  by_cases httop : t = ⊤
  · subst t
    rw [eLpNorm_exponent_top, eLpNormEssSup]
    exact essSup_le_of_ae_le 1 (Eventually.of_forall fun x => by
      simp only [enorm_eq_self, powerOnSupport, tilt, if_neg hptop, ENNReal.toReal_top,
        inv_zero, mul_zero, ENNReal.rpow_zero]
      split <;> simp_all)
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp hptop
  have htR : 0 < t.toReal := ENNReal.toReal_pos ht httop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop] at h
  have ha : (∫⁻ x, a x ^ p.toReal ∂μ) ≤ 1 := by
    have hpow := ENNReal.rpow_le_rpow h hpR.le
    simp only [enorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hpR.ne',
      ENNReal.rpow_one, ENNReal.one_rpow] at hpow
    exact hpow
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal ht httop]
  have hint : (∫⁻ x, ‖powerOnSupport (a x) (tilt p t)‖ₑ ^ t.toReal ∂μ) =
      ∫⁻ x, a x ^ p.toReal ∂μ := by
    congr 1
    funext x
    simp only [enorm_eq_self, powerOnSupport, tilt, if_neg hptop]
    split_ifs with hx
    · simp [hx, ENNReal.zero_rpow_of_pos hpR, ENNReal.zero_rpow_of_pos htR]
    · rw [← ENNReal.rpow_mul, mul_assoc, inv_mul_cancel₀ htR.ne', mul_one]
  rw [hint, ← ENNReal.one_rpow (1 / t.toReal)]
  exact ENNReal.rpow_le_rpow ha (by positivity)

private theorem interp_top_endpoint {a b c : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (h : IsInterpExp θ a b c) (hc : c = ⊤) :
    a = ⊤ ∧ b = ⊤ := by
  have h₀ : ENNReal.ofReal (1 - θ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have h₁ : ENNReal.ofReal θ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hθ₀)
  rw [IsInterpExp, hc, ENNReal.inv_top, eq_comm, add_eq_zero] at h
  exact ⟨ENNReal.inv_eq_zero.mp ((mul_eq_zero.mp h.1).resolve_left h₀),
    ENNReal.inv_eq_zero.mp ((mul_eq_zero.mp h.2).resolve_left h₁)⟩

private def stripPower (a : ℝ) (d₀ d₁ : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ ((1 - z) * (d₀ : ℂ) + z * (d₁ : ℂ))

private theorem stripPower_diff (a : ℝ) (d₀ d₁ : ℝ) :
    Differentiable ℂ (stripPower a d₀ d₁) := by
  change Differentiable ℂ (fun z => if a = 0 then (0 : ℂ) else
    (a : ℂ) ^ ((1 - z) * (d₀ : ℂ) + z * (d₁ : ℂ)))
  by_cases h : a = 0
  · simp only [if_pos h]
    exact differentiable_const 0
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast h
    simp only [if_neg h]
    simp_rw [Complex.cpow_def_of_ne_zero ha']
    fun_prop

private theorem stripPower_norm (a : ℝ) (ha : 0 ≤ a) (d₀ d₁ : ℝ) (z : ℂ) :
    ‖stripPower a d₀ d₁ z‖ =
      if a = 0 then 0 else a ^ ((1 - z.re) * d₀ + z.re * d₁) := by
  unfold stripPower
  split_ifs with h
  · simp
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne ha (Ne.symm h))]
    congr 1
    simp [Complex.mul_re, Complex.sub_re]

private theorem stripPower_center (a : ℝ) {θ d₀ d₁ : ℝ}
    (h : (1 - θ) * d₀ + θ * d₁ = 1) :
    stripPower a d₀ d₁ θ = a := by
  unfold stripPower
  split_ifs with ha0
  · simp [ha0]
  · have hcast : (1 - (θ : ℂ)) * (d₀ : ℂ) + (θ : ℂ) * (d₁ : ℂ) = 1 := by
      exact_mod_cast h
    rw [hcast, Complex.cpow_one]

private theorem eLp_real_of_finite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) (a : X → ℝ≥0∞) (ha : ∀ x, a x ≠ ⊤) :
    eLpNorm (fun x => (a x).toReal) p μ = eLpNorm a p μ := by
  apply eLpNorm_congr_enorm_ae
  exact Eventually.of_forall fun x => by
    rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ha x)]

private theorem lpMulFinite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p c : ℝ≥0∞) (hc : c ≠ ⊤) (a : X → ℝ≥0∞) (ha : ∀ x, a x ≠ ⊤) :
    eLpNorm (fun x => c * a x) p μ = c * eLpNorm a p μ := by
  rw [← eLp_real_of_finite μ p _ (fun x => ENNReal.mul_ne_top hc (ha x)),
    ← eLp_real_of_finite μ p a ha]
  simp only [ENNReal.toReal_mul]
  change eLpNorm (c.toReal • fun x => (a x).toReal) p μ = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc]

private theorem normalizeLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) (a : X → ℝ≥0∞) (ha : ∀ x, a x ≠ ⊤)
    (hle : eLpNorm a p μ ≤ b) (hzero : b = 0 → ∀ x, a x = 0) :
    eLpNorm (fun x => a x / b) p μ ≤ 1 := by
  by_cases hb0 : b = 0
  · simp [hzero hb0, ENNReal.div_eq_inv_mul, eLpNorm_zero]
  · simp only [ENNReal.div_eq_inv_mul]
    rw [lpMulFinite μ p _ (by simpa using hb0) a ha]
    calc
      _ ≤ b⁻¹ * b := by gcongr
      _ = 1 := by rw [mul_comm, ENNReal.mul_inv_cancel hb0 hb]

private theorem tilt_center {a b c : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : IsInterpExp θ a b c) : (1 - θ) * tilt c a + θ * tilt c b = 1 := by
  by_cases ht : c = ⊤
  · simp [tilt, ht]
  · have hcR : c.toReal ≠ 0 := (ENNReal.toReal_pos hc ht).ne'
    simp only [tilt, if_neg ht]
    calc
      _ = c.toReal * ((1 - θ) * a.toReal⁻¹ + θ * b.toReal⁻¹) := by ring
      _ = 1 := by rw [← recip_interp hθ₀ hθ₁ ha hb h, mul_inv_cancel₀ hcR]

private theorem powerOnSupport_finite {a : ℝ≥0∞} (ha : a ≠ ⊤) (d : ℝ) :
    powerOnSupport a d ≠ ⊤ := by
  by_cases hz : a = 0
  · simp [powerOnSupport, hz]
  · simp [powerOnSupport, hz, ENNReal.rpow_eq_top_iff, ha]

private theorem enorm_stripPower {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (d₀ d₁ : ℝ) (z : ℂ) (t : ℝ) (ht₀ : 0 ≤ t) (ht : (1 - z.re) * d₀ + z.re * d₁ = t) :
    ‖stripPower a.toReal d₀ d₁ z‖ₑ = powerOnSupport a t := by
  rw [← ofReal_norm, stripPower_norm _ ENNReal.toReal_nonneg, ht]
  by_cases hz : a = 0
  · simp [hz, powerOnSupport]
  · have hr : a.toReal ≠ 0 := (ENNReal.toReal_pos hz ha).ne'
    simp only [if_neg hr, powerOnSupport, if_neg hz]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht₀, ENNReal.ofReal_toReal ha]

private theorem ell_ge_coord (r : ℝ≥0∞) (hr : r ≠ 0) (v : ℕ → ℂ) (j : ℕ) :
    ‖v j‖ₑ ≤ ellNorm r v := by
  by_cases htop : r = ⊤
  · simpa [ellNorm, htop] using le_iSup (fun k => ‖v k‖ₑ) j
  · rw [ellNorm, if_neg htop]
    have hp : 0 < r.toReal := ENNReal.toReal_pos hr htop
    calc
      ‖v j‖ₑ = (‖v j‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.le_tsum j) (by positivity)

private theorem ell_finite (r : ℝ≥0∞) (hr : r ≠ 0) (v : ℕ → ℂ)
    {N : ℕ} (hN : ∀ j, N ≤ j → v j = 0) : ellNorm r v ≠ ⊤ := by
  by_cases htop : r = ⊤
  · rw [ellNorm, if_pos htop]
    let C := ∑ j ∈ Finset.range N, ‖v j‖ₑ
    have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr (by simp)
    have hb : (⨆ j, ‖v j‖ₑ) ≤ C := iSup_le fun j => by
      by_cases hj : j < N
      · exact Finset.single_le_sum (f := fun k => ‖v k‖ₑ) (fun _ _ => by positivity) (by simpa)
      · simp [hN j (Nat.le_of_not_gt hj), C]
    exact ne_of_lt (hb.trans_lt hC.lt_top)
  · rw [ellNorm, if_neg htop]
    have hpos : 0 < r.toReal := ENNReal.toReal_pos hr htop
    rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by
      simp [hN j (by simpa using hj), ENNReal.zero_rpow_of_pos hpos])]
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact ENNReal.sum_ne_top.mpr fun j hj =>
      ENNReal.rpow_ne_top_of_nonneg hpos.le (by simp)

private def seqStrip {X : Type*} [MeasurableSpace X]
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) (f : ℕ → X → ℂ)
    (z : ℂ) (j : ℕ) (x : X) : ℂ :=
  let L := ellNorm r (fun k => f k x)
  (f j x / (‖f j x‖ : ℂ)) *
    stripPower (‖f j x‖ₑ / L).toReal (tilt r r₀) (tilt r r₁) z *
    stripPower (L / ENNReal.ofReal B).toReal (tilt p p₀) (tilt p p₁) z

private theorem seqStrip_center {X : Type*} [MeasurableSpace X]
    {θ B : ℝ} (hB : 0 < B) {p₀ p₁ p r₀ r₁ r : ℝ≥0∞}
    (hp : (1 - θ) * tilt p p₀ + θ * tilt p p₁ = 1)
    (hr : (1 - θ) * tilt r r₀ + θ * tilt r r₁ = 1) (hr0 : r ≠ 0)
    (f : ℕ → X → ℂ) (N : ℕ) (hN : ∀ j, N ≤ j → f j = 0) (j : ℕ) (x : X) :
    seqStrip p₀ p₁ p r₀ r₁ r B f θ j x = f j x / (B : ℂ) := by
  unfold seqStrip
  dsimp only
  rw [stripPower_center _ hr, stripPower_center _ hp]
  by_cases hzero : f j x = 0
  · simp [hzero]
  have hn : ‖f j x‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
  have hL : ellNorm r (fun k => f k x) ≠ ⊤ :=
    ell_finite r hr0 _ (fun k hk => congrFun (hN k hk) x)
  have hL0 : ellNorm r (fun k => f k x) ≠ 0 :=
    ne_of_gt ((enorm_pos.mpr hzero).trans_le (ell_ge_coord r hr0 _ j))
  have hLt : (ellNorm r (fun k => f k x)).toReal ≠ 0 := (ENNReal.toReal_pos hL0 hL).ne'
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal hB.le, toReal_enorm, Complex.ofReal_div]
  have hnC : (‖f j x‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have hLtC : ((ellNorm r (fun k => f k x)).toReal : ℂ) ≠ 0 := by exact_mod_cast hLt
  have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp

private theorem seqStrip_diff {X : Type*} [MeasurableSpace X]
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) (f : ℕ → X → ℂ) (j : ℕ) (x : X) :
    Differentiable ℂ (fun z => seqStrip p₀ p₁ p r₀ r₁ r B f z j x) := by
  unfold seqStrip
  dsimp only
  exact ((differentiable_const _).mul (stripPower_diff _ _ _)).mul (stripPower_diff _ _ _)

private theorem tilt_nonneg (p t : ℝ≥0∞) : 0 ≤ tilt p t := by
  unfold tilt
  split <;> positivity

private theorem phase_enorm_le_one (v : ℂ) : ‖v / (‖v‖ : ℂ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
  by_cases h : ‖v‖ = 0
  · simp [h]
  · simp [div_self h]

private theorem seqStrip_boundary {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : ℝ} (hB : 0 < B) {p₀ p₁ p r₀ r₁ r t u : ℝ≥0∞}
    (hp0 : p ≠ 0) (hr0 : r ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (htop : p = ⊤ → t = ⊤) (hutop : r = ⊤ → u = ⊤)
    (f : ℕ → X → ℂ) (N : ℕ) (hN : ∀ j, N ≤ j → f j = 0)
    (hf : mixedNorm μ p r f ≤ ENNReal.ofReal B) (z : ℂ)
    (ht : (1 - z.re) * tilt p p₀ + z.re * tilt p p₁ = tilt p t)
    (hu : (1 - z.re) * tilt r r₀ + z.re * tilt r r₁ = tilt r u) :
    mixedNorm μ t u (seqStrip p₀ p₁ p r₀ r₁ r B f z) ≤ 1 := by
  let L (x : X) := ellNorm r (fun j => f j x)
  have hL (x : X) : L x ≠ ⊤ :=
    ell_finite r hr0 _ (fun j hj => congrFun (hN j hj) x)
  have hzero (x : X) (hx : L x = 0) (j : ℕ) : ‖f j x‖ₑ = 0 :=
    le_antisymm ((ell_ge_coord r hr0 _ j).trans hx.le) (by positivity)
  have hdiv (x : X) (j : ℕ) : ‖f j x‖ₑ / L x ≠ ⊤ := by
    by_cases hx : L x = 0
    · simp [hzero x hx j, hx, ENNReal.div_eq_inv_mul]
    · rw [ENNReal.div_eq_inv_mul]
      exact ENNReal.mul_ne_top (by simpa using hx) (by simp)
  have hBo : ENNReal.ofReal B ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hB)
  have hdivB (x : X) : L x / ENNReal.ofReal B ≠ ⊤ := by
    rw [ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_ne_top (by simpa using hBo) (hL x)
  have houter : eLpNorm (fun x => L x / ENNReal.ofReal B) p μ ≤ 1 := by
    apply normalizeLp μ p ENNReal.ofReal_ne_top L hL
    · simpa only [mixed_as_lp μ p r hp0 hr0, L, ell_as_lp r hr0] using hf
    · exact fun h => (hBo h).elim
  have hinner (x : X) : eLpNorm (fun j => ‖f j x‖ₑ / L x) r Measure.count ≤ 1 := by
    apply normalizeLp Measure.count r (hL x) (fun j => ‖f j x‖ₑ) (fun j => by simp)
    · have he : eLpNorm (fun j : ℕ => ‖f j x‖ₑ) r Measure.count =
          eLpNorm (fun j => f j x) r Measure.count :=
        eLpNorm_congr_enorm_ae (Eventually.of_forall fun j => enorm_eq_self _)
      rw [he, ← ell_as_lp r hr0]
    · exact hzero x
  let U (x : X) := powerOnSupport (L x / ENNReal.ofReal B) (tilt p t)
  let V (x : X) (j : ℕ) := powerOnSupport (‖f j x‖ₑ / L x) (tilt r u)
  have hU (x : X) : U x ≠ ⊤ := powerOnSupport_finite (hdivB x) _
  rw [mixed_as_lp μ t u ht0 hu0]
  refine (eLp_mono_raw μ t (g := U) (Eventually.of_forall fun x => ?_)).trans
    (unitPower μ hp0 ht0 htop houter)
  refine (eLpNorm_mono_enorm (g := fun j => U x * V x j) (fun j => ?_)).trans ?_
  · simp only [seqStrip, enorm_mul, enorm_eq_self]
    rw [enorm_stripPower (hdiv x j) _ _ z _ (tilt_nonneg r u) hu,
      enorm_stripPower (hdivB x) _ _ z _ (tilt_nonneg p t) ht]
    calc
      ‖f j x / (‖f j x‖ : ℂ)‖ₑ * V x j * U x ≤ 1 * V x j * U x := by
        gcongr
        exact phase_enorm_le_one _
      _ = _ := by rw [one_mul, mul_comm]
  · rw [lpMulFinite Measure.count u _ (hU x) _ (fun j => powerOnSupport_finite (hdiv x j) _)]
    calc
      _ ≤ U x * 1 := by
        gcongr
        exact unitPower Measure.count hr0 hu0 hutop (hinner x)
      _ = _ := mul_one _

private def jointValue {X : Type*} (f : ℕ → X → ℂ) (N : ℕ) (x : X) :
    Fin N → ℂ := fun j => f j x

private theorem jointValue_finite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℂ} (hf : IsFiniteSimpleSeq μ f) (N : ℕ) :
    (range (jointValue f N)).Finite := by
  let V (j : Fin N) := range (f j)
  letI (j : Fin N) : Finite (V j) := (hf.2 j).2.1.to_subtype
  let c (x : X) (j : Fin N) : V j := ⟨f j x, ⟨x, rfl⟩⟩
  let d (v : ∀ j, V j) (j : Fin N) : ℂ := v j
  refine (Set.finite_range d).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨c x, rfl⟩

private theorem jointValue_fiber_meas {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) (N : ℕ) (v : Fin N → ℂ) :
    MeasurableSet {x | jointValue f N x = v} := by
  have he : {x | jointValue f N x = v} = ⋂ j : Fin N, (f j) ⁻¹' {v j} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  rw [he]
  exact MeasurableSet.iInter fun j => (hf j) (measurableSet_singleton _)

private theorem seqStrip_zero {X : Type*} [MeasurableSpace X] (p₀ p₁ p r₀ r₁ r : ℝ≥0∞)
    (B : ℝ) (f : ℕ → X → ℂ) (z : ℂ) (j : ℕ) (x : X) (h : f j x = 0) :
    seqStrip p₀ p₁ p r₀ r₁ r B f z j x = 0 := by
  simp [seqStrip, h]

private theorem seqStrip_joint {X : Type*} [MeasurableSpace X]
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) (f : ℕ → X → ℂ) (z : ℂ) (j N : ℕ)
    (hN : ∀ k, N ≤ k → f k = 0) {x y : X}
    (hxy : jointValue f N x = jointValue f N y) :
    seqStrip p₀ p₁ p r₀ r₁ r B f z j x = seqStrip p₀ p₁ p r₀ r₁ r B f z j y := by
  have h : (fun k => f k x) = fun k => f k y := by
    funext k
    by_cases hk : k < N
    · exact congrFun hxy ⟨k, hk⟩
    · simp [hN k (Nat.le_of_not_gt hk)]
  have hj := congrFun h j
  unfold seqStrip
  rw [hj, h]

private theorem seqStrip_simple {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) {f : ℕ → X → ℂ}
    (hf : IsFiniteSimpleSeq μ f) (z : ℂ) :
    IsFiniteSimpleSeq μ (seqStrip p₀ p₁ p r₀ r₁ r B f z) := by
  classical
  obtain ⟨N, hN⟩ := hf.1
  let F := seqStrip p₀ p₁ p r₀ r₁ r B f z
  have hs (j : ℕ) : Function.support (F j) ⊆ Function.support (f j) :=
    fun x hx hzero => hx (seqStrip_zero _ _ _ _ _ _ _ _ _ _ _ hzero)
  refine ⟨⟨N, fun j hj => funext fun x => seqStrip_zero _ _ _ _ _ _ _ _ _ _ _
    (congrFun (hN j hj) x)⟩, ?_⟩
  intro j
  let V := range (jointValue f N)
  letI : Finite V := (jointValue_finite hf N).to_subtype
  let repr (v : V) := Classical.choose v.property
  have hrepr (v : V) : jointValue f N (repr v) = v := Classical.choose_spec v.property
  let c (x : X) : V := ⟨jointValue f N x, ⟨x, rfl⟩⟩
  let G (v : V) := F j (repr v)
  have hFG (x : X) : F j x = G (c x) :=
    seqStrip_joint _ _ _ _ _ _ _ _ _ _ _ hN (hrepr (c x)).symm
  refine ⟨?_, ?_, (measure_mono (hs j)).trans_lt (hf.2 j).2.2⟩
  · change Measurable (F j)
    rw [show F j = G ∘ c from funext hFG]
    letI : MeasurableSpace V := ⊤
    haveI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
    refine (measurable_of_countable G).comp ?_
    intro S hS
    have hpre : c ⁻¹' S = ⋃ v : S, {x | jointValue f N x = (v.val : Fin N → ℂ)} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨⟨c x, hx⟩, rfl⟩
      · intro hx
        obtain ⟨v, hv⟩ := mem_iUnion.mp hx
        have he : c x = v.val := Subtype.ext hv
        simpa [he] using v.property
    rw [hpre]
    exact MeasurableSet.iUnion fun v => jointValue_fiber_meas (fun j => (hf.2 j).1) N v.val
  · change (range (F j)).Finite
    refine (Set.finite_range G).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨c x, (hFG x).symm⟩

private theorem seqStrip_bound {X : Type*} [MeasurableSpace X]
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) (f : ℕ → X → ℂ) (j : ℕ) (x : X) :
    BddAbove (norm ∘ (fun z => seqStrip p₀ p₁ p r₀ r₁ r B f z j x) '' verticalClosedStrip 0 1) := by
  let F (z : ℂ) := seqStrip p₀ p₁ p r₀ r₁ r B f z j x
  have hF : Continuous F := (seqStrip_diff _ _ _ _ _ _ _ _ _ _).continuous
  have hcomp : Continuous (fun t : ℝ => ‖F (t : ℂ)‖) := (hF.comp Complex.continuous_ofReal).norm
  have hb := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).image hcomp).bddAbove
  apply hb.mono
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z.re, hz, ?_⟩
  simp only [Function.comp_apply, F, seqStrip, norm_mul, stripPower_norm _ ENNReal.toReal_nonneg,
    Complex.ofReal_re]

private theorem mixedStripFactorization {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {θ B : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hB : 0 < B)
    {p₀ p₁ p r₀ r₁ r : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    (hp : IsInterpExp θ p₀ p₁ p) (hr : IsInterpExp θ r₀ r₁ r)
    (f : ℕ → X → ℂ) (hf : IsFiniteSimpleSeq μ f)
    (hfn : mixedNorm μ p r f ≤ ENNReal.ofReal B)
    (N : ℕ) (hN : ∀ j, N ≤ j → f j = 0) :
    let F := seqStrip p₀ p₁ p r₀ r₁ r B f;
      (∀ j x, F θ j x = f j x / (B : ℂ)) ∧
      (∀ z, IsFiniteSimpleSeq μ (F z)) ∧
      (∀ j x, Differentiable ℂ (fun z => F z j x)) ∧
      (∀ j x, BddAbove (norm ∘ (fun z => F z j x) '' verticalClosedStrip 0 1)) ∧
      (∀ z j x y, jointValue f N x = jointValue f N y → F z j x = F z j y) ∧
      (∀ z j x, f j x = 0 → F z j x = 0) ∧
      (∀ z : ℂ, z.re = 0 → mixedNorm μ p₀ r₀ (F z) ≤ 1) ∧
      (∀ z : ℂ, z.re = 1 → mixedNorm μ p₁ r₁ (F z) ≤ 1) := by
  have hp₀' : p₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₀)
  have hp₁' : p₁ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₁)
  have hr₀' : r₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr₀)
  have hr₁' : r₁ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr₁)
  have hp' := interp_ne_zero hθ₀.le hθ₁.le hp₀ hp₁ hp
  have hr' := interp_ne_zero hθ₀.le hθ₁.le hr₀ hr₁ hr
  refine ⟨?_, seqStrip_simple _ _ _ _ _ _ _ hf,
    seqStrip_diff _ _ _ _ _ _ _ _, seqStrip_bound _ _ _ _ _ _ _ _, ?_,
    seqStrip_zero _ _ _ _ _ _ _ _, ?_, ?_⟩
  · exact seqStrip_center hB (tilt_center hθ₀.le hθ₁.le hp₀' hp₁' hp' hp)
      (tilt_center hθ₀.le hθ₁.le hr₀' hr₁' hr' hr) hr' f N hN
  · intro z j x y hxy
    exact seqStrip_joint _ _ _ _ _ _ _ _ _ _ _ hN hxy
  · intro z hz
    exact seqStrip_boundary μ hB hp' hr' hp₀' hr₀'
      (fun h => (interp_top_endpoint hθ₀ hθ₁ hp h).1)
      (fun h => (interp_top_endpoint hθ₀ hθ₁ hr h).1) f N hN hfn z (by simp [hz]) (by simp [hz])
  · intro z hz
    exact seqStrip_boundary μ hB hp' hr' hp₁' hr₁'
      (fun h => (interp_top_endpoint hθ₀ hθ₁ hp h).2)
      (fun h => (interp_top_endpoint hθ₀ hθ₁ hr h).2) f N hN hfn z (by simp [hz]) (by simp [hz])

private theorem interp_ge_one {a b c : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : IsInterpExp θ a b c) : 1 ≤ c := by
  have hi : a⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr ha
  have hj : b⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hb
  have hle : c⁻¹ ≤ 1 := by
    rw [h]
    calc
      _ ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 :=
        add_le_add (mul_le_mul_right hi _) (mul_le_mul_right hj _)
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hθ₀]
        simp
  simpa using ENNReal.inv_le_inv.mp (show c⁻¹ ≤ (1 : ℝ≥0∞)⁻¹ by simpa using hle)

private def conjExp (p : ℝ≥0∞) : ℝ≥0∞ := (ENNReal.ofReal (1 - p.toReal⁻¹))⁻¹

private theorem recipReal_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : p.toReal⁻¹ ≤ 1 := by
  have h : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  rw [← ENNReal.toReal_inv]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

private theorem conjExp_holder {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p.HolderTriple (conjExp p) 1 := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpt : p⁻¹ ≠ ⊤ := by simpa using hp0
  rw [ENNReal.holderTriple_iff, conjExp, inv_inv, inv_one,
    ← ENNReal.ofReal_toReal hpt, ENNReal.toReal_inv,
    ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (recipReal_le_one hp))]
  simp

private theorem conjExp_ge_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    1 ≤ conjExp p := by
  unfold conjExp
  apply ENNReal.inv_le_inv.mp
  rw [inv_inv, inv_one]
  simpa using (ENNReal.ofReal_le_ofReal (show 1 - p.toReal⁻¹ ≤ 1 from sub_le_self _ (by positivity)))

private theorem conjExp_interp {a b c : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : IsInterpExp θ a b c) : IsInterpExp θ (conjExp a) (conjExp b) (conjExp c) := by
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha)
  have hb0 : b ≠ 0 := ne_of_gt (zero_lt_one.trans_le hb)
  have h₀ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have h₁ : 0 ≤ (1 - θ) * (1 - a.toReal⁻¹) := mul_nonneg h₀ (sub_nonneg.mpr (recipReal_le_one ha))
  have h₂ : 0 ≤ θ * (1 - b.toReal⁻¹) := mul_nonneg hθ₀ (sub_nonneg.mpr (recipReal_le_one hb))
  unfold IsInterpExp conjExp
  simp only [inv_inv, ← ENNReal.ofReal_mul h₀, ← ENNReal.ofReal_mul hθ₀, ← ENNReal.ofReal_add h₁ h₂]
  congr 1
  rw [recip_interp hθ₀ hθ₁ ha0 hb0 h]
  ring

private theorem rawHolder {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (h : p.HolderTriple q 1)
    (a b : X → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ x, a x ≠ ⊤) (hb' : ∀ x, b x ≠ ⊤) :
    (∫⁻ x, a x * b x ∂μ) ≤ eLpNorm a p μ * eLpNorm b q μ := by
  letI := h
  have hnorm := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
    (μ := μ) (p := p) (q := q) (r := 1)
    (ENNReal.measurable_toReal.comp ha).aestronglyMeasurable
    (ENNReal.measurable_toReal.comp hb).aestronglyMeasurable
    (fun x y : ℝ => x * y) (1 : ℝ≥0) (Eventually.of_forall fun x => by simp)
  simp only [Function.comp_def] at hnorm
  rw [eLp_real_of_finite μ p a ha', eLp_real_of_finite μ q b hb', ENNReal.coe_one, one_mul] at hnorm
  have he : (fun x => (a x).toReal * (b x).toReal) = fun x => (a x * b x).toReal := by
    funext x
    exact ENNReal.toReal_mul.symm
  rw [he, eLp_real_of_finite μ 1 _ (fun x => ENNReal.mul_ne_top (ha' x) (hb' x)),
    eLpNorm_one_eq_lintegral_enorm] at hnorm
  simpa only [enorm_eq_self] using hnorm

private theorem mixedHolder {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (f g : ℕ → X → ℂ)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    {N M : ℕ} (hN : ∀ j, N ≤ j → f j = 0) (hM : ∀ j, M ≤ j → g j = 0) :
    (∫⁻ x, ∑' j : ℕ, ‖f j x‖ₑ * ‖g j x‖ₑ ∂μ) ≤
      mixedNorm μ p r f * mixedNorm μ (conjExp p) (conjExp r) g := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  have hpc0 : conjExp p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (conjExp_ge_one hp))
  have hrc0 : conjExp r ≠ 0 := ne_of_gt (zero_lt_one.trans_le (conjExp_ge_one hr))
  let a (x : X) := ellNorm r (fun j => f j x)
  let b (x : X) := ellNorm (conjExp r) (fun j => g j x)
  have hab (x : X) : (∑' j : ℕ, ‖f j x‖ₑ * ‖g j x‖ₑ) ≤ a x * b x := by
    have h := rawHolder (Measure.count : Measure ℕ) (conjExp_holder hr)
      (fun j => ‖f j x‖ₑ) (fun j => ‖g j x‖ₑ) (measurable_of_countable _)
      (measurable_of_countable _) (fun j => by simp) (fun j => by simp)
    rw [lintegral_count] at h
    have hf' : eLpNorm (fun j => ‖f j x‖ₑ) r Measure.count = a x :=
      (eLpNorm_congr_enorm_ae (Eventually.of_forall fun j => enorm_eq_self _)).trans (ell_as_lp _ hr0 _).symm
    have hg' : eLpNorm (fun j => ‖g j x‖ₑ) (conjExp r) Measure.count = b x :=
      (eLpNorm_congr_enorm_ae (Eventually.of_forall fun j => enorm_eq_self _)).trans (ell_as_lp _ hrc0 _).symm
    rwa [hf', hg'] at h
  refine (lintegral_mono hab).trans ?_
  have h := rawHolder μ (conjExp_holder hp) a b (ell_measurable _ hf) (ell_measurable _ hg)
    (fun x => ell_finite _ hr0 _ (fun j hj => congrFun (hN j hj) x))
    (fun x => ell_finite _ hrc0 _ (fun j hj => congrFun (hM j hj) x))
  rw [mixed_as_lp μ p r hp0 hr0, mixed_as_lp μ _ _ hpc0 hrc0]
  simpa only [a, b, ell_as_lp r hr0, ell_as_lp (conjExp r) hrc0] using h

private theorem map_enorm_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : (X → ℂ) → (Y → ℂ)} (hM : IsSublinear M)
    (c : ℂ) (f : X → ℂ) (y : Y) :
    ‖M (c • f) y‖ₑ = ‖c‖ₑ * ‖M f y‖ₑ := by
  change ‖M (fun x => c * f x) y‖ₑ = _
  rw [← ofReal_norm, hM.2.1 c f y, ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm, ofReal_norm]

private theorem map_enorm_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : (X → ℂ) → (Y → ℂ)} (hM : IsSublinear M) (y : Y) : ‖M 0 y‖ₑ = 0 := by
  simpa using map_enorm_smul hM 0 0 y

private theorem map_enorm_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : (X → ℂ) → (Y → ℂ)} (hM : IsSublinear M) (f g : X → ℂ) (y : Y) :
    ‖M (f + g) y‖ₑ ≤ ‖M f y‖ₑ + ‖M g y‖ₑ := by
  simpa only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm] using
    ENNReal.ofReal_le_ofReal (hM.1 f g y)

private def integratedSeminorm {X Y I E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [AddCommGroup E] [Module ℂ E]
    (ν : Measure Y) (M : (X → ℂ) → (Y → ℂ)) (hM : IsSublinear M)
    (U : I → E →ₗ[ℂ] (X → ℂ)) (D : I → Set Y)
    (hU : ∀ i v, Measurable (U i v))
    (hfin : ∀ i v, (∫⁻ y in D i, ‖M (U i v) y‖ₑ ∂ν) ≠ ⊤) :
    Seminorm ℂ (I → E) where
  toFun v := ∑ i, (∫⁻ y in D i, ‖M (U i (v i)) y‖ₑ ∂ν).toReal
  map_zero' := by
    simp only [Pi.zero_apply, map_zero, map_enorm_zero hM, lintegral_zero,
      ENNReal.toReal_zero, Finset.sum_const_zero]
  add_le' v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Pi.add_apply, map_add]
    have hh : (∫⁻ y in D i, ‖M (U i (v i) + U i (w i)) y‖ₑ ∂ν) ≤
        (∫⁻ y in D i, ‖M (U i (v i)) y‖ₑ ∂ν) + (∫⁻ y in D i, ‖M (U i (w i)) y‖ₑ ∂ν) := by
      refine (lintegral_mono (map_enorm_add hM _ _)).trans_eq ?_
      exact lintegral_add_left ((hM.2.2 _ (hU i (v i))).enorm) _
    have htop := ENNReal.add_ne_top.mpr ⟨hfin i (v i), hfin i (w i)⟩
    rw [← ENNReal.toReal_add (hfin i (v i)) (hfin i (w i))]
    exact ENNReal.toReal_mono htop hh
  neg' v := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Pi.neg_apply, map_neg]
    have h (y : Y) : ‖M (-U i (v i)) y‖ₑ = ‖M (U i (v i)) y‖ₑ := by
      simpa using map_enorm_smul hM (-1) (U i (v i)) y
    simp only [h]
  smul' c v := by
    simp only [Pi.smul_apply, map_smul, map_enorm_smul hM c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.toReal_mul, toReal_enorm]

private theorem integratedSeminorm_prod {X Y I E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [AddCommGroup E] [Module ℂ E]
    (ν : Measure Y) (M : (X → ℂ) → (Y → ℂ)) (hM : IsSublinear M)
    (U : I → E →ₗ[ℂ] (X → ℂ)) (D : I → Set Y)
    (hU : ∀ i v, Measurable (U i v))
    (hfin : ∀ i v, (∫⁻ y in D i, ‖M (U i v) y‖ₑ ∂ν) ≠ ⊤)
    (a : I → E) (b : I → ℂ) :
    ENNReal.ofReal (integratedSeminorm ν M hM U D hU hfin (fun i => b i • a i)) =
      ∑ i, ‖b i‖ₑ * ∫⁻ y in D i, ‖M (U i (a i)) y‖ₑ ∂ν := by
  change ENNReal.ofReal (∑ i, (∫⁻ y in D i, ‖M (U i (b i • a i)) y‖ₑ ∂ν).toReal) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ENNReal.ofReal_toReal (hfin i (b i • a i)), map_smul]
  simp only [map_enorm_smul hM]
  exact lintegral_const_mul' _ _ (by simp)

private theorem integratedThreeLines {X Y I E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ν : Measure Y) (M : (X → ℂ) → (Y → ℂ)) (hM : IsSublinear M)
    (U : I → E →ₗ[ℂ] (X → ℂ)) (D : I → Set Y)
    (hU : ∀ i v, Measurable (U i v))
    (hfin : ∀ i v, (∫⁻ y in D i, ‖M (U i v) y‖ₑ ∂ν) ≠ ⊤)
    (a : ℂ → I → E) (b : ℂ → I → ℂ)
    (hF : Differentiable ℂ (fun z i => b z i • a z i))
    (B : ℝ) (hB : ∀ z ∈ verticalClosedStrip 0 1, ‖fun i => b z i • a z i‖ ≤ B)
    {θ A₀ A₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (h₀ : ∀ z : ℂ, z.re = 0 →
      (∑ i, ‖b z i‖ₑ * ∫⁻ y in D i, ‖M (U i (a z i)) y‖ₑ ∂ν) ≤ ENNReal.ofReal A₀)
    (h₁ : ∀ z : ℂ, z.re = 1 →
      (∑ i, ‖b z i‖ₑ * ∫⁻ y in D i, ‖M (U i (a z i)) y‖ₑ ∂ν) ≤ ENNReal.ofReal A₁) :
    (∑ i, ‖b θ i‖ₑ * ∫⁻ y in D i, ‖M (U i (a θ i)) y‖ₑ ∂ν) ≤
      ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) := by
  let P := integratedSeminorm ν M hM U D hU hfin
  let F (z : ℂ) (i : I) := b z i • a z i
  have he (z : ℂ) : ENNReal.ofReal (P (F z)) =
      ∑ i, ‖b z i‖ₑ * ∫⁻ y in D i, ‖M (U i (a z i)) y‖ₑ ∂ν :=
    integratedSeminorm_prod ν M hM U D hU hfin (a z) (b z)
  have hh (A : ℝ) (hA : 0 ≤ A) (z : ℂ) (h : ENNReal.ofReal (P (F z)) ≤ ENNReal.ofReal A) :
      P (F z) ≤ A := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal (apply_nonneg P _), ENNReal.toReal_ofReal hA] using ht
  rw [← he]
  apply ENNReal.ofReal_le_ofReal
  exact seminormThreeLines P F hF B hB hθ₀ hθ₁ hA₀ hA₁
    (fun z hz => hh A₀ hA₀ z ((he z).trans_le (h₀ z hz)))
    (fun z hz => hh A₁ hA₁ z ((he z).trans_le (h₁ z hz)))

private theorem pow_iSup_nat (g : ℕ → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b) :
    (⨆ n, g n) ^ b = ⨆ n, (g n) ^ b := by
  rcases hb.eq_or_lt with h | h
  · simp [← h]
  apply Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ b) (g := g)
  · exact ENNReal.continuous_rpow_const.continuousAt
  · exact fun _ _ h => ENNReal.rpow_le_rpow h hb
  all_goals first
    | exact OrderTop.bddAbove (Set.range g)
    | exact OrderTop.bddAbove (Set.range fun n => (g n) ^ b)
    | exact Set.range_nonempty g
    | exact Set.range_nonempty (fun n => (g n) ^ b)
    | exact ENNReal.zero_rpow_of_pos h
    | assumption

private theorem rawLp_iSup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} (hp : p ≠ 0) (a : ℕ → X → ℝ≥0∞)
    (hm : ∀ n, Measurable (a n)) (ha : Monotone a) :
    eLpNorm (fun x => ⨆ n, a n x) p μ = ⨆ n, eLpNorm (a n) p μ := by
  by_cases htop : p = ⊤
  · subst p
    simp only [eLpNorm_exponent_top, eLpNormEssSup, enorm_eq_self]
    apply le_antisymm
    · have h n : ∀ᵐ x ∂μ, a n x ≤ ⨆ k, essSup (a k) μ :=
        (ae_le_essSup (f := a n)).mono fun x hx => hx.trans (le_iSup (fun k => essSup (a k) μ) n)
      exact essSup_le_of_ae_le _ ((ae_all_iff.2 h).mono fun x hx => iSup_le hx)
    · exact iSup_le fun n => essSup_mono_ae (Eventually.of_forall fun x => le_iSup (fun k => a k x) n)
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp htop, enorm_eq_self]
    rw [← pow_iSup_nat _ (by positivity)]
    congr 1
    have hpow (x : X) : (⨆ n, a n x) ^ p.toReal = ⨆ n, a n x ^ p.toReal :=
      pow_iSup_nat _ ENNReal.toReal_nonneg
    simp_rw [hpow]
    exact lintegral_iSup (fun n => ENNReal.continuous_rpow_const.measurable.comp (hm n))
      (fun m n h x => ENNReal.rpow_le_rpow (ha h x) ENNReal.toReal_nonneg)

private def rawMixed {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p r : ℝ≥0∞) (a : ℕ → X → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun x => eLpNorm (fun j => a j x) r Measure.count) p μ

private theorem rawMixed_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0) (f : ℕ → X → ℂ) :
    rawMixed μ p r (fun j x => ‖f j x‖ₑ) = mixedNorm μ p r f := by
  rw [mixed_as_lp μ p r hp hr]
  unfold rawMixed
  rfl

private theorem rawMixed_mono {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p r : ℝ≥0∞) {a b : ℕ → X → ℝ≥0∞} (h : ∀ᵐ x ∂μ, ∀ j, a j x ≤ b j x) :
    rawMixed μ p r a ≤ rawMixed μ p r b :=
  eLp_mono_raw μ p (h.mono fun x hx => eLp_mono_raw Measure.count r (Eventually.of_forall hx))

private theorem rawEll_measurable {X : Type*} [MeasurableSpace X] (r : ℝ≥0∞)
    (hr : r ≠ 0) (a : ℕ → X → ℝ≥0∞) (h : ∀ j, Measurable (a j)) :
    Measurable (fun x => eLpNorm (fun j => a j x) r Measure.count) := by
  by_cases htop : r = ⊤
  · subst r
    have he (f : ℕ → ℝ≥0∞) : essSup f Measure.count = ⨆ j, f j := by
      apply le_antisymm
      · exact essSup_le_of_ae_le _ (Eventually.of_forall fun j => le_iSup f j)
      · refine iSup_le fun j => ?_
        by_contra! hj
        have ha := ae_le_essSup (μ := (Measure.count : Measure ℕ)) (f := f)
        have he : ∀ᵐ k ∂(Measure.count : Measure ℕ), k ≠ j :=
          ha.mono fun k hk hkj => hj.not_ge (hkj ▸ hk)
        rw [ae_iff] at he
        simpa using he
    simp only [eLpNorm_exponent_top, eLpNormEssSup, enorm_eq_self, he]
    exact Measurable.iSup h
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hr htop, enorm_eq_self, lintegral_count]
    exact ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.tsum fun j => ENNReal.continuous_rpow_const.measurable.comp (h j))

private theorem rawMixed_iSup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0)
    (a : ℕ → ℕ → X → ℝ≥0∞) (hm : ∀ n j, Measurable (a n j)) (ha : Monotone a) :
    rawMixed μ p r (fun j x => ⨆ n, a n j x) = ⨆ n, rawMixed μ p r (a n) := by
  unfold rawMixed
  have h (x : X) := rawLp_iSup Measure.count hr (fun n j : ℕ => a n j x)
    (fun n => measurable_of_countable _) (fun m n h j => ha h j x)
  simp_rw [h]
  exact rawLp_iSup μ hp _ (fun n => rawEll_measurable r hr _ (hm n))
    (fun m n h x => eLp_mono_raw Measure.count r (Eventually.of_forall fun j => ha h j x))

private theorem rawMixed_fatou {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0)
    (a : ℕ → ℕ → X → ℝ≥0∞) (b : ℕ → X → ℝ≥0∞) (C : ℝ≥0∞)
    (ha : ∀ n j, Measurable (a n j))
    (hb : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => a n j x) atTop (𝓝 (b j x)))
    (hC : ∀ n, rawMixed μ p r (a n) ≤ C) : rawMixed μ p r b ≤ C := by
  let w (n j : ℕ) (x : X) := ⨅ k : ℕ, if n ≤ k then a k j x else ⊤
  have hwm : ∀ n j, Measurable (w n j) := fun n j =>
    Measurable.iInf fun k => by
      by_cases hk : n ≤ k
      · simpa [w, hk] using ha k j
      · simpa only [if_neg hk] using (measurable_const (a := (⊤ : ℝ≥0∞)) :
          Measurable (fun _ : X => (⊤ : ℝ≥0∞)))
  have hw : Monotone w := by
    intro m n h j x
    refine le_iInf fun k => ?_
    by_cases hk : n ≤ k
    · simpa [hk, h.trans hk] using (iInf_le (fun k : ℕ => if m ≤ k then a k j x else ⊤) k)
    · simp [hk]
  have hbelow : ∀ᵐ x ∂μ, ∀ j, b j x ≤ ⨆ n, w n j x := hb.mono fun x hx j => by
    refine le_of_forall_lt fun d hd => ?_
    obtain ⟨e, hde, heb⟩ := exists_between hd
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_order.1 (hx j)).1 e heb)
    have hh : e ≤ w n j x := by
      dsimp [w]
      refine le_iInf fun k => ?_
      by_cases hk : n ≤ k
      · simpa [hk] using (hn k hk).le
      · simp [hk]
    exact hde.trans_le (hh.trans (le_iSup (fun n => w n j x) n))
  refine (rawMixed_mono μ p r hbelow).trans ?_
  rw [rawMixed_iSup μ hp hr w hwm hw]
  refine iSup_le fun n => (rawMixed_mono μ p r ?_).trans (hC n)
  exact Eventually.of_forall fun x j => by
    simpa using (iInf_le (fun k : ℕ => if n ≤ k then a k j x else ⊤) n)

private def cutSeq {X : Type*} (N : ℕ) (f : ℕ → X → ℂ) (j : ℕ) : X → ℂ :=
  if j < N then f j else 0

private theorem mixed_cut_sup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0) (f : ℕ → X → ℂ)
    (hf : ∀ j, Measurable (f j)) :
    mixedNorm μ p r f = ⨆ N, mixedNorm μ p r (cutSeq N f) := by
  simp_rw [← rawMixed_eq μ hp hr]
  let a (N j : ℕ) (x : X) := ‖cutSeq N f j x‖ₑ
  have ha : ∀ N j, Measurable (a N j) := by
    intro N j
    by_cases h : j < N
    · simpa [a, cutSeq, h] using (hf j).enorm
    · simp [a, cutSeq, h]
  have ham : Monotone a := by
    intro m n h j x
    by_cases hj : j < m
    · simp [a, cutSeq, hj, hj.trans_le h]
    · simp [a, cutSeq, hj]
  have hsup (j : ℕ) (x : X) : (⨆ n, a n j x) = ‖f j x‖ₑ := by
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · by_cases hn : j < n <;> simp [a, cutSeq, hn]
    · exact le_iSup_of_le (j + 1) (by simp [a, cutSeq])
  have h := rawMixed_iSup μ hp hr a ha ham
  simp_rw [hsup] at h
  exact h

private theorem scalarSimpleApprox {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (h₀ : p₀ ≠ ⊤) (h₁ : p₁ ≠ ⊤) {f : X → ℂ} (hf : Measurable f)
    (hf₀ : MemLp f p₀ μ) (hf₁ : MemLp f p₁ μ) :
    ∃ g : ℕ → SimpleFunc X ℂ,
      (∀ n, μ (Function.support (g n : X → ℂ)) < ⊤) ∧
      Tendsto (fun n => eLpNorm ((g n : X → ℂ) - f) p₀ μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((g n : X → ℂ) - f) p₁ μ) atTop (𝓝 0) := by
  let g := SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp)
  have hmem (p : ℝ≥0∞) (h : MemLp f p μ) (n : ℕ) : MemLp (g n : X → ℂ) p μ :=
    SimpleFunc.memLp_approxOn_range hf h n
  have hlim (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hm : MemLp f p μ) :
      Tendsto (fun n => eLpNorm ((g n : X → ℂ) - f) p μ) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => (hmem p hm n).toLp (g n : X → ℂ)) atTop (𝓝 (hm.toLp f)) :=
      SimpleFunc.tendsto_approxOn_range_Lp hp hf hm
    have ht := tendsto_iff_edist_tendsto_0.mp hh
    simpa only [Lp.edist_toLp_toLp] using ht
  refine ⟨g, fun n => (g n).measure_support_lt_top_of_memLp (hmem p₀ hf₀ n)
    (ne_of_gt (zero_lt_one.trans_le hp₀)) h₀, ?_, ?_⟩
  · letI : Fact (1 ≤ p₀) := ⟨hp₀⟩
    exact hlim p₀ h₀ hf₀
  · letI : Fact (1 ≤ p₁) := ⟨hp₁⟩
    exact hlim p₁ h₁ hf₁

private theorem map_norm_sub_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : (X → ℂ) → (Y → ℂ)} (hM : IsSublinear M) (f g : X → ℂ) (y : Y) :
    |‖M f y‖ - ‖M g y‖| ≤ ‖M (f - g) y‖ := by
  have hf := hM.1 (f - g) g y
  have hg := hM.1 (g - f) f y
  rw [sub_add_cancel] at hf hg
  have hneg : ‖M (g - f) y‖ = ‖M (f - g) y‖ := by
    rw [← neg_sub, ← neg_one_smul ℂ (f - g)]
    have he := map_enorm_smul hM (-1) (f - g) y
    simpa [← toReal_enorm] using congrArg ENNReal.toReal he
  rw [hneg] at hg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def oneCoord {X : Type*} (j : ℕ) (f : X → ℂ) (k : ℕ) : X → ℂ :=
  if k = j then f else 0

private theorem mixed_oneCoord {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0) (j : ℕ) (f : X → ℂ) :
    mixedNorm μ p r (oneCoord j f) = eLpNorm f p μ := by
  rw [mixed_as_lp μ p r hp hr]
  apply eLpNorm_congr_enorm_ae
  exact Eventually.of_forall fun x => by
    simp only [enorm_eq_self, ← ell_as_lp r hr]
    by_cases htop : r = ⊤
    · rw [ellNorm, if_pos htop]
      refine le_antisymm (iSup_le fun k => ?_) ?_
      · by_cases hk : k = j <;> simp [oneCoord, hk]
      · simpa [oneCoord] using le_iSup (fun k => ‖oneCoord j f k x‖ₑ) j
    · have hrp : 0 < r.toReal := ENNReal.toReal_pos hr htop
      rw [ellNorm, if_neg htop, tsum_eq_sum (s := {j}) (fun k hk => by
        simp_all [oneCoord, ENNReal.zero_rpow_of_pos hrp])]
      simp only [Finset.sum_singleton, oneCoord, if_true]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hrp.ne', ENNReal.rpow_one]

private theorem mixed_finite_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (f : ℕ → X → ℂ)
    (hf : ∀ j, Measurable (f j)) (N : ℕ) (hN : ∀ j, N ≤ j → f j = 0) :
    mixedNorm μ p r f ≤ ∑ j ∈ Finset.range N, eLpNorm (f j) p μ := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  have hmeas (j k : ℕ) : Measurable (oneCoord j (f j) k) := by
    by_cases h : k = j
    · simpa [oneCoord, h] using hf j
    · rw [oneCoord, if_neg h]
      exact measurable_const
  have hsum (S : Finset ℕ) : mixedNorm μ p r (∑ j ∈ S, oneCoord j (f j)) ≤
      ∑ j ∈ S, eLpNorm (f j) p μ := by
    induction S using Finset.induction_on with
    | empty => simp [mixed_as_lp μ p r hp0 hr0, eLpNorm_zero, eLpNorm_zero']
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine (mixed_add_norm μ hp hr (hmeas j) (fun k => ?_)).trans ?_
      · simp only [Finset.sum_apply]
        convert Finset.measurable_sum S (fun i _ => hmeas i k) using 1
        ext x
        simp only [Finset.sum_apply]
      · rw [mixed_oneCoord μ hp0 hr0]
        exact add_le_add_right ih _
  have he : (∑ j ∈ Finset.range N, oneCoord j (f j)) = f := by
    funext k
    simp only [Finset.sum_apply, oneCoord, Finset.sum_ite_eq', Finset.mem_range]
    by_cases h : k < N
    · simp [h]
    · simp [h, hN k (Nat.le_of_not_gt h)]
  calc
    mixedNorm μ p r f = mixedNorm μ p r (∑ j ∈ Finset.range N, oneCoord j (f j)) :=
      congrArg (mixedNorm μ p r) he.symm
    _ ≤ _ := hsum _

private def jointIndex {X : Type*} (f : ℕ → X → ℂ) (N : ℕ) (x : X) :
    range (jointValue f N) := ⟨jointValue f N x, ⟨x, rfl⟩⟩

private theorem jointIndex_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℂ} (hf : IsFiniteSimpleSeq μ f) (N : ℕ) :
    @Measurable X (range (jointValue f N)) _ ⊤ (jointIndex f N) := by
  intro S hS
  letI : Finite (range (jointValue f N)) := (jointValue_finite hf N).to_subtype
  have he : jointIndex f N ⁻¹' S = ⋃ v : S, {x | jointValue f N x = (v.val : Fin N → ℂ)} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨jointIndex f N x, hx⟩, rfl⟩
    · intro hx
      obtain ⟨v, hv⟩ := mem_iUnion.mp hx
      have h : jointIndex f N x = v.val := Subtype.ext hv
      simpa only [mem_preimage, h] using v.property
  rw [he]
  exact MeasurableSet.iUnion fun v => jointValue_fiber_meas (fun j => (hf.2 j).1) N v.val

private def decodeJoint {X : Type*} (f : ℕ → X → ℂ) (N j : ℕ) :
    (range (jointValue f N) → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun a x := if f j x = 0 then 0 else a (jointIndex f N x)
  map_add' a b := by
    funext x
    by_cases h : f j x = 0 <;> simp [h]
  map_smul' c a := by
    funext x
    by_cases h : f j x = 0 <;> simp [h]

private theorem decodeJoint_simple {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℂ} (hf : IsFiniteSimpleSeq μ f) (N j : ℕ)
    (a : range (jointValue f N) → ℂ) :
    Measurable (decodeJoint f N j a) ∧ (range (decodeJoint f N j a)).Finite ∧
      μ (Function.support (decodeJoint f N j a)) < ⊤ := by
  let V := range (jointValue f N)
  letI : Finite V := (jointValue_finite hf N).to_subtype
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  change Measurable (fun x => if f j x = 0 then 0 else a (jointIndex f N x)) ∧ _ ∧ _
  refine ⟨Measurable.ite ((hf.2 j).1 (measurableSet_singleton 0)) measurable_const
    ((measurable_of_countable a).comp (jointIndex_measurable hf N)), ?_, ?_⟩
  · refine ((Set.finite_range a).insert 0).subset ?_
    rintro y ⟨x, rfl⟩
    change (if f j x = 0 then 0 else a (jointIndex f N x)) ∈ insert 0 (range a)
    split
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨jointIndex f N x, rfl⟩
  · refine (measure_mono ?_).trans_lt (hf.2 j).2.2
    intro x hx
    intro hzero
    exact hx (by simp [decodeJoint, hzero])

private theorem decodeJoint_strip {X : Type*} [MeasurableSpace X]
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) (f : ℕ → X → ℂ) (N j : ℕ)
    (hN : ∀ k, N ≤ k → f k = 0) (z : ℂ) :
    decodeJoint f N j (fun v => seqStrip p₀ p₁ p r₀ r₁ r B f z j
      (Classical.choose v.property)) = seqStrip p₀ p₁ p r₀ r₁ r B f z j := by
  funext x
  change (if f j x = 0 then 0 else _) = _
  split_ifs with hx
  · exact (seqStrip_zero _ _ _ _ _ _ _ _ _ _ _ hx).symm
  · exact seqStrip_joint _ _ _ _ _ _ _ _ _ _ _ hN (Classical.choose_spec (jointIndex f N x).property)

private theorem rawSimpleLp_finite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} (hp : p ≠ 0) (a : X → ℝ≥0∞) (ha : Measurable a)
    (haf : (range a).Finite) (hat : ∀ x, a x ≠ ⊤)
    (has : μ (Function.support a) < ⊤) : eLpNorm a p μ ≠ ⊤ := by
  classical
  let C : ℝ≥0∞ := ∑ v ∈ haf.toFinset, v
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun v hv => by
    obtain ⟨x, rfl⟩ := haf.mem_toFinset.mp hv
    exact hat x
  have hab (x : X) : a x ≤ C :=
    Finset.single_le_sum (f := id) (fun _ _ => bot_le) (haf.mem_toFinset.mpr ⟨x, rfl⟩)
  by_cases htop : p = ⊤
  · rw [htop, eLpNorm_exponent_top, eLpNormEssSup]
    exact ne_of_lt ((essSup_le_of_ae_le C
      (Eventually.of_forall fun x => by simpa only [enorm_eq_self] using hab x)).trans_lt hC.lt_top)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp htop
    have hs : MeasurableSet (Function.support a) := ha (measurableSet_singleton 0).compl
    have hi : (∫⁻ x, a x ^ p.toReal ∂μ) ≤ C ^ p.toReal * μ (Function.support a) := by
      calc
        _ ≤ ∫⁻ x, (Function.support a).indicator (fun _ => C ^ p.toReal) x ∂μ := by
          apply lintegral_mono
          intro x
          by_cases hx : a x = 0
          · simp [hx, ENNReal.zero_rpow_of_pos hpr]
          · simpa [Set.indicator_of_mem (show x ∈ Function.support a from hx)] using
              ENNReal.rpow_le_rpow (hab x) hpr.le
        _ = _ := by rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp htop]
    simp only [enorm_eq_self]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ne_of_lt (hi.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_ne_top_of_nonneg hpr.le hC).lt_top has)))

private theorem rawSimpleNormer {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (a : X → ℝ≥0∞) (ha : Measurable a)
    (haf : (range a).Finite) (hat : ∀ x, a x ≠ ⊤)
    (has : μ (Function.support a) < ⊤) :
    ∃ b : X → ℝ≥0∞, Measurable b ∧ (range b).Finite ∧ (∀ x, b x ≠ ⊤) ∧
      (∀ x, a x = 0 → b x = 0) ∧ eLpNorm b (conjExp p) μ ≤ 1 ∧
      (∫⁻ x, a x * b x ∂μ) = eLpNorm a p μ := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpc0 : conjExp p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (conjExp_ge_one hp))
  let n := eLpNorm a p μ
  have hnt : n ≠ ⊤ := rawSimpleLp_finite μ hp0 a ha haf hat has
  by_cases hn0 : n = 0
  · refine ⟨0, measurable_const, (finite_singleton 0).subset ?_, by simp, by simp, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      simp
    · simp [eLpNorm_zero]
    · simpa using hn0.symm
  by_cases hpt : p = ⊤
  · subst p
    have hconj : conjExp ⊤ = 1 := by simp [conjExp]
    have hess : n = essSup a μ := by simp [n, eLpNorm_exponent_top, eLpNormEssSup]
    let V := {v ∈ range a | μ (a ⁻¹' {v}) ≠ 0}
    have hV : V.Finite := haf.subset fun _ hv => hv.1
    have hmem : ∀ᵐ x ∂μ, a x ∈ V := by
      letI : Finite (range a) := haf.to_subtype
      have h (v : range a) : ∀ᵐ x ∂μ, a x = v.val → μ (a ⁻¹' {v.val}) ≠ 0 := by
        by_cases hv : μ (a ⁻¹' {v.val}) = 0
        · rw [ae_iff]
          simp only [hv, ne_eq, not_true_eq_false, imp_false, not_not]
          exact hv
        · exact Eventually.of_forall fun _ _ => hv
      filter_upwards [ae_all_iff.2 h] with x hx
      exact ⟨⟨x, rfl⟩, hx ⟨a x, x, rfl⟩ rfl⟩
    have hle : n ≤ sSup V := by
      rw [hess]
      exact essSup_le_of_ae_le _ (hmem.mono fun x hx => le_sSup hx)
    have hVne : V.Nonempty := by
      by_contra h
      have hempty : V = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      exact hn0 (le_antisymm (by simpa [hempty] using hle) bot_le)
    have hmax : sSup V ∈ V := hVne.csSup_mem hV
    have hn : n = sSup V := by
      refine le_antisymm hle ?_
      by_contra! h
      have he := ae_le_essSup (μ := μ) (f := a)
      rw [← hess] at he
      have hnull : ∀ᵐ x ∂μ, a x ≠ sSup V := he.mono fun x hx heq => h.not_ge (heq ▸ hx)
      rw [ae_iff] at hnull
      apply hmax.2
      have heq : a ⁻¹' {sSup V} = {x | a x = sSup V} := by ext x; simp
      rw [heq]
      simpa only [not_not] using hnull
    let D := a ⁻¹' {n}
    have hD : MeasurableSet D := ha (measurableSet_singleton n)
    have hD0 : μ D ≠ 0 := by rw [show μ D = μ (a ⁻¹' {sSup V}) by simp [D, hn]]; exact hmax.2
    have hDt : μ D ≠ ⊤ := ne_of_lt ((measure_mono fun x hx => by
      have he : a x = n := hx
      show a x ≠ 0
      rw [he]
      exact hn0).trans_lt has)
    let b : X → ℝ≥0∞ := D.indicator fun _ => (μ D)⁻¹
    refine ⟨b, measurable_const.indicator hD, (finite_singleton ((μ D)⁻¹)).insert 0 |>.subset ?_,
      fun x => ?_, fun x hx => ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ D <;> simp [b, hx]
    · by_cases hx : x ∈ D <;> simp [b, hx, hD0]
    · have h : x ∉ D := fun he => hn0 (he.symm.trans hx)
      simp [b, h]
    · rw [hconj, eLpNorm_one_eq_lintegral_enorm]
      simp only [enorm_eq_self, b]
      rw [lintegral_indicator hD, lintegral_const, Measure.restrict_apply_univ,
        mul_comm, ENNReal.mul_inv_cancel hD0 hDt]
    · have he : (fun x => a x * b x) = D.indicator (fun _ => n * (μ D)⁻¹) := by
        funext x
        by_cases hx : x ∈ D
        · have h : a x = n := hx
          simp [b, hx, h]
        · simp [b, hx]
      rw [he, lintegral_indicator hD, lintegral_const, Measure.restrict_apply_univ,
        mul_assoc, mul_comm (μ D)⁻¹, ENNReal.mul_inv_cancel hD0 hDt, mul_one]
  · have hpr := ENNReal.toReal_pos hp0 hpt
    let u (x : X) := n⁻¹ * a x
    have hu : Measurable u := measurable_const.mul ha
    have hut (x : X) : u x ≠ ⊤ := ENNReal.mul_ne_top (by simpa using hn0) (hat x)
    have hnu : eLpNorm u p μ = 1 := by
      rw [show eLpNorm u p μ = n⁻¹ * n from lpMulFinite μ p _ (by simpa using hn0) a hat,
        mul_comm, ENNReal.mul_inv_cancel hn0 hnt]
    have htilt : tilt p (conjExp p) = p.toReal - 1 := by
      rw [tilt, if_neg hpt, conjExp, ENNReal.toReal_inv, inv_inv, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (recipReal_le_one hp)), mul_sub, mul_one, mul_inv_cancel₀ hpr.ne']
    let b (x : X) := powerOnSupport (u x) (tilt p (conjExp p))
    have hB (x : X) : b x ≠ ⊤ := powerOnSupport_finite (hut x) _
    have hRecover (x : X) : a x = n * u x := by
      change a x = n * (n⁻¹ * a x)
      rw [← mul_assoc, ENNReal.mul_inv_cancel hn0 hnt, one_mul]
    refine ⟨b, ?_, ?_, hB, fun x hx => by simp [b, u, hx, powerOnSupport],
      unitPower μ hp0 hpc0 (fun h => (hpt h).elim) hnu.le, ?_⟩
    · exact Measurable.ite (hu (measurableSet_singleton 0)) measurable_const
        (ENNReal.continuous_rpow_const.measurable.comp hu)
    · exact (haf.image (fun v => powerOnSupport (n⁻¹ * v) (tilt p (conjExp p)))).subset
        (by rintro _ ⟨x, rfl⟩; exact ⟨a x, ⟨x, rfl⟩, rfl⟩)
    · have hI : (∫⁻ x, u x ^ p.toReal ∂μ) = 1 := by
        have hc := congrArg (fun v : ℝ≥0∞ => v ^ p.toReal) hnu
        simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, enorm_eq_self,
          ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
          ENNReal.one_rpow] using hc
      have he (x : X) : a x * b x = n * u x ^ p.toReal := by
        rw [hRecover x, mul_assoc]
        by_cases hx : u x = 0
        · simp [hx, b, powerOnSupport, ENNReal.zero_rpow_of_pos hpr]
        · have ht : (1 : ℝ) + tilt p (conjExp p) = p.toReal := by rw [htilt]; ring
          simp only [b, powerOnSupport, if_neg hx]
          congr 1
          calc
            _ = (u x) ^ (1 : ℝ) * (u x) ^ tilt p (conjExp p) := by rw [ENNReal.rpow_one]
            _ = _ := by rw [← ENNReal.rpow_add _ _ hx (hut x), ht]
      simp_rw [he]
      rw [lintegral_const_mul' _ _ hnt,
        hI, mul_one]

private theorem measurable_joint {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} {f : ℕ → X → ℂ} (hf : IsFiniteSimpleSeq μ f) (N : ℕ)
    (b : range (jointValue f N) → E) : Measurable (fun x => b (jointIndex f N x)) := by
  let V := range (jointValue f N)
  letI : Finite V := (jointValue_finite hf N).to_subtype
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  exact (measurable_of_countable b).comp (jointIndex_measurable hf N)

private theorem rawEll_support {X : Type*} (f : ℕ → X → ℂ) {N : ℕ}
    (hN : ∀ j, N ≤ j → f j = 0) (r : ℝ≥0∞) :
    Function.support (fun x => eLpNorm (fun j => ‖f j x‖ₑ) r Measure.count) ⊆
      ⋃ j : Fin N, Function.support (f j) := by
  intro x hx
  contrapose! hx
  have he (j : ℕ) : f j x = 0 := by
    by_cases hj : j < N
    · by_contra h
      exact hx (mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩)
    · rw [hN j (Nat.le_of_not_gt hj)]
      rfl
  simp [Function.support, he, eLpNorm_zero']

private def ampComplex (a : ℝ≥0∞) : ℂ := (a.toReal : ℂ)

private theorem enorm_ampComplex {a : ℝ≥0∞} (ha : a ≠ ⊤) : ‖ampComplex a‖ₑ = a := by
  rw [← ofReal_norm]
  simp [ampComplex, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

private theorem mixedSimpleNormer {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (f : ℕ → X → ℂ)
    (hf : IsFiniteSimpleSeq μ f) :
    ∃ g : ℕ → X → ℂ, IsFiniteSimpleSeq μ g ∧
      mixedNorm μ (conjExp p) (conjExp r) g ≤ 1 ∧
      (∫⁻ x, ∑' j, ‖f j x‖ₑ * ‖g j x‖ₑ ∂μ) = mixedNorm μ p r f := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  have hp' : conjExp p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (conjExp_ge_one hp))
  have hr' : conjExp r ≠ 0 := ne_of_gt (zero_lt_one.trans_le (conjExp_ge_one hr))
  obtain ⟨N, hN⟩ := hf.1
  let V := range (jointValue f N)
  letI : Finite V := (jointValue_finite hf N).to_subtype
  let rep (v : V) := Classical.choose v.property
  let F (v : V) (j : ℕ) := ‖f j (rep v)‖ₑ
  have hF (x : X) (j : ℕ) : F (jointIndex f N x) j = ‖f j x‖ₑ := by
    by_cases hj : j < N
    · exact congrArg (fun v : Fin N → ℂ => ‖v ⟨j, hj⟩‖ₑ)
        (Classical.choose_spec (jointIndex f N x).property)
    · simp [F, hN j (Nat.le_of_not_gt hj)]
  have hrow (v : V) := rawSimpleNormer (Measure.count : Measure ℕ) hr (F v)
    (measurable_of_countable _) (by
      refine ((Finset.range N).finite_toSet.image (F v) |>.insert 0).subset ?_
      rintro _ ⟨j, rfl⟩
      by_cases hj : j < N
      · exact mem_insert_of_mem _ ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · simp [F, hN j (Nat.le_of_not_gt hj)])
    (fun j => by simp [F]) (by
      have hs : Function.support (F v) ⊆ ↑(Finset.range N) := by
        intro j hj
        have hh : j < N := by
          by_contra! h
          exact hj (by simp [F, hN j h])
        exact Finset.mem_range.mpr hh
      refine (measure_mono hs).trans_lt ?_
      simp)
  choose d hd using hrow
  let A (x : X) := eLpNorm (fun j => ‖f j x‖ₑ) r Measure.count
  have hA : Measurable A := rawEll_measurable r hr0 _ (fun j => (hf.2 j).1.enorm)
  have hAf : (range A).Finite := by
    refine (finite_range (fun v : V => eLpNorm (F v) r Measure.count)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨jointIndex f N x, congrArg (fun a : ℕ → ℝ≥0∞ => eLpNorm a r Measure.count)
      (funext (hF x))⟩
  have hAt (x : X) : A x ≠ ⊤ := by
    have he : A x = ellNorm r (fun j => f j x) := by
      rw [ell_as_lp r hr0]
      exact eLpNorm_congr_enorm_ae (Eventually.of_forall fun j => enorm_eq_self _)
    rw [he]
    exact ell_finite r hr0 _ (fun j hj => congrFun (hN j hj) x)
  have hAs : μ (Function.support A) < ⊤ := by
    refine (measure_mono (rawEll_support f hN r)).trans_lt ?_
    refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    exact ((ENNReal.sum_ne_top (s := Finset.univ) (f := fun j : Fin N => μ (Function.support (f j)))).mpr
      (fun j _ => (hf.2 j).2.2.ne)).lt_top
  obtain ⟨b, hb, hbf, hbt, _, hbn, hpair⟩ := rawSimpleNormer μ hp A hA hAf hAt hAs
  let B (j : ℕ) (x : X) := b x * d (jointIndex f N x) j
  let g (j : ℕ) (x : X) := ampComplex (B j x)
  have hBt (j : ℕ) (x : X) : B j x ≠ ⊤ :=
    ENNReal.mul_ne_top (hbt x) ((hd (jointIndex f N x)).2.2.1 j)
  have hg (j : ℕ) (x : X) : ‖g j x‖ₑ = B j x := enorm_ampComplex (hBt j x)
  have hzero (j : ℕ) (x : X) (hx : f j x = 0) : g j x = 0 := by
    have hz := (hd (jointIndex f N x)).2.2.2.1 j (by rw [hF, hx]; simp)
    simp [g, B, hz, ampComplex]
  refine ⟨g, ⟨⟨N, fun j hj => funext fun x => hzero j x (congrFun (hN j hj) x)⟩,
    fun j => ⟨?_, ?_, (measure_mono (s := Function.support (g j)) (fun x hx h => hx (hzero j x h))).trans_lt (hf.2 j).2.2⟩⟩,
    ?_, ?_⟩
  · exact (Complex.continuous_ofReal.measurable.comp ENNReal.measurable_toReal).comp
      (hb.mul (measurable_joint hf N (fun v => d v j)))
  · refine ((hbf.prod (finite_range (fun v : V => d v j))).image
      (fun v : ℝ≥0∞ × ℝ≥0∞ => ampComplex (v.1 * v.2))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨b x, d (jointIndex f N x) j⟩, ⟨⟨x, rfl⟩, ⟨jointIndex f N x, rfl⟩⟩, rfl⟩
  · rw [← rawMixed_eq μ hp' hr']
    simp only [hg, rawMixed]
    refine (eLp_mono_raw μ _ (Eventually.of_forall fun x => ?_)).trans hbn
    rw [show (fun j => B j x) = fun j => b x * d (jointIndex f N x) j by rfl,
      lpMulFinite Measure.count _ _ (hbt x) _ (hd (jointIndex f N x)).2.2.1]
    exact mul_le_of_le_one_right' (hd (jointIndex f N x)).2.2.2.2.1
  · rw [← rawMixed_eq μ hp0 hr0]
    change _ = eLpNorm A p μ
    rw [← hpair]
    apply lintegral_congr
    intro x
    simp only [hg, B]
    have h (j : ℕ) : ‖f j x‖ₑ * (b x * d (jointIndex f N x) j) =
        b x * (F (jointIndex f N x) j * d (jointIndex f N x) j) := by rw [hF]; ac_rfl
    simp_rw [h, ENNReal.tsum_mul_left]
    have he := (hd (jointIndex f N x)).2.2.2.2.2
    rw [lintegral_count] at he
    rw [he, show F (jointIndex f N x) = fun j => ‖f j x‖ₑ from funext (hF x), mul_comm]

private theorem mixedDualBound {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (f : ℕ → X → ℂ)
    (hf : ∀ j, Measurable (f j)) {N : ℕ} (hN : ∀ j, N ≤ j → f j = 0) (C : ℝ≥0∞)
    (h : ∀ g, IsFiniteSimpleSeq μ g → mixedNorm μ (conjExp p) (conjExp r) g ≤ 1 →
      (∫⁻ x, ∑' j, ‖f j x‖ₑ * ‖g j x‖ₑ ∂μ) ≤ C) :
    mixedNorm μ p r f ≤ C := by
  classical
  let a (j : ℕ) (x : X) := ‖f j x‖ₑ
  let A (n j : ℕ) (x : X) :=
    (spanningSets μ n).indicator (SimpleFunc.eapprox (a j) n) x
  have ha (j : ℕ) : Measurable (a j) := (hf j).enorm
  have hA (n j : ℕ) : Measurable (A n j) :=
    (SimpleFunc.eapprox (a j) n).measurable.indicator (measurableSet_spanningSets μ n)
  have hle (n j : ℕ) (x : X) : A n j x ≤ a j x := by
    by_cases hx : x ∈ spanningSets μ n
    · simpa only [A, indicator_of_mem hx, SimpleFunc.iSup_eapprox_apply (ha j)] using
        le_iSup (fun n => SimpleFunc.eapprox (a j) n x) n
    · simp [A, hx]
  have hAt (n j : ℕ) (x : X) : A n j x ≠ ⊤ := ne_of_lt ((hle n j x).trans_lt (by simp [a]))
  have hm : Monotone A := by
    intro m n hmn j x
    by_cases hx : x ∈ spanningSets μ m
    · simp only [A, indicator_of_mem hx, indicator_of_mem (monotone_spanningSets μ hmn hx)]
      exact SimpleFunc.monotone_eapprox (a j) hmn x
    · simp [A, hx]
  have hsup (j : ℕ) (x : X) : (⨆ n, A n j x) = a j x := by
    refine le_antisymm (iSup_le fun n => hle n j x) ?_
    have hh : x ∈ ⋃ m, spanningSets μ m := by rw [iUnion_spanningSets]; trivial
    obtain ⟨m, hm'⟩ := mem_iUnion.mp hh
    rw [← SimpleFunc.iSup_eapprox_apply (ha j) x]
    refine iSup_le fun n => le_iSup_of_le (max m n) ?_
    simp only [A, indicator_of_mem (monotone_spanningSets μ (le_max_left _ _) hm')]
    exact SimpleFunc.monotone_eapprox (a j) (le_max_right _ _) x
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  rw [← rawMixed_eq μ hp0 hr0]
  change rawMixed μ p r a ≤ C
  rw [show a = fun j x => ⨆ n, A n j x from
    funext fun j => funext fun x => (hsup j x).symm, rawMixed_iSup μ hp0 hr0 A hA hm]
  refine iSup_le fun n => ?_
  let F (j : ℕ) (x : X) := ampComplex (A n j x)
  have hF (j : ℕ) (x : X) : ‖F j x‖ₑ = A n j x := enorm_ampComplex (hAt n j x)
  have hf' : IsFiniteSimpleSeq μ F := by
    refine ⟨⟨N, fun j hj => funext fun x => ?_⟩, fun j => ⟨?_, ?_, ?_⟩⟩
    · have hz : A n j x = 0 := le_antisymm ((hle n j x).trans (by simp [a, hN j hj])) bot_le
      simp [F, hz, ampComplex]
    · exact (Complex.continuous_ofReal.measurable.comp ENNReal.measurable_toReal).comp (hA n j)
    · have he : F j = ⇑(((SimpleFunc.eapprox (a j) n).map ampComplex).restrict (spanningSets μ n)) := by
        rw [SimpleFunc.coe_restrict _ (measurableSet_spanningSets μ n), SimpleFunc.coe_map]
        funext x
        by_cases hx : x ∈ spanningSets μ n <;> simp [F, A, hx, ampComplex]
      rw [he]
      exact SimpleFunc.finite_range _
    · refine (measure_mono ?_).trans_lt (measure_spanningSets_lt_top μ n)
      intro x hx
      by_contra hx'
      exact hx (by simp [F, A, hx', ampComplex])
  obtain ⟨g, hg, hgn, he⟩ := mixedSimpleNormer μ hp hr F hf'
  rw [show A n = fun j x => ‖F j x‖ₑ from funext fun j => funext fun x => (hF j x).symm,
    rawMixed_eq μ hp0 hr0, ← he]
  exact (lintegral_mono fun x => ENNReal.tsum_le_tsum fun j =>
    mul_le_mul' (by rw [hF]; exact hle n j x) le_rfl).trans (h g hg hgn)

private theorem simpleScalarLp_finite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} (hp : p ≠ 0) {f : X → ℂ} (hm : Measurable f)
    (hf : (range f).Finite) (hs : μ (Function.support f) < ⊤) : eLpNorm f p μ ≠ ⊤ := by
  have he : eLpNorm (fun x => ‖f x‖ₑ) p μ = eLpNorm f p μ :=
    eLpNorm_congr_enorm_ae (Eventually.of_forall fun x => enorm_eq_self _)
  rw [← he]
  refine rawSimpleLp_finite μ hp _ hm.enorm ?_ (fun x => by simp) ?_
  · exact (hf.image (fun c => ‖c‖ₑ)).subset (by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, rfl⟩)
  · exact (measure_mono (μ := μ) (s := Function.support (fun x => ‖f x‖ₑ))
      (t := Function.support f) (fun x hx he => hx (by simp [he]))).trans_lt hs

private theorem simpleMixed_finite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) {f : ℕ → X → ℂ}
    (hf : IsFiniteSimpleSeq μ f) : mixedNorm μ p r f ≠ ⊤ := by
  obtain ⟨N, hN⟩ := hf.1
  refine ne_of_lt ((mixed_finite_sum_le μ hp hr f (fun j => (hf.2 j).1) N hN).trans_lt ?_)
  exact (ENNReal.sum_ne_top.mpr fun j _ =>
    simpleScalarLp_finite μ (ne_of_gt (zero_lt_one.trans_le hp)) (hf.2 j).1 (hf.2 j).2.1
      (hf.2 j).2.2).lt_top

private theorem oneCoord_simple {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (j : ℕ) {f : X → ℂ} (hm : Measurable f) (hf : (range f).Finite)
    (hs : μ (Function.support f) < ⊤) : IsFiniteSimpleSeq μ (oneCoord j f) := by
  refine ⟨⟨j + 1, fun k hk => if_neg (by omega)⟩, fun k => ?_⟩
  by_cases h : k = j
  · simpa [oneCoord, h] using And.intro hm (And.intro hf hs)
  · rw [oneCoord, if_neg h]
    exact ⟨measurable_const, (finite_singleton 0).subset (by rintro _ ⟨x, rfl⟩; simp),
      by simp⟩

private def testFiber {Y : Type*} (g : ℕ → Y → ℂ) (K j : ℕ)
    (v : range (jointValue g K)) : Set Y :=
  {y | jointIndex g K y = v} ∩ Function.support (g j)

private theorem testFiber_meas {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g : ℕ → Y → ℂ} (hg : IsFiniteSimpleSeq ν g) (K j : ℕ)
    (v : range (jointValue g K)) : MeasurableSet (testFiber g K j v) := by
  apply MeasurableSet.inter
  · change MeasurableSet (jointIndex g K ⁻¹' {v})
    exact jointIndex_measurable hg K (by trivial)
  · exact (hg.2 j).1 (measurableSet_singleton 0).compl

private theorem fiberPair {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {g : ℕ → Y → ℂ} (hg : IsFiniteSimpleSeq ν g) (K N : ℕ)
    [Fintype (range (jointValue g K))]
    (H G : ℕ → Y → ℂ) (hH : ∀ j, Measurable (H j)) (hN : ∀ j, N ≤ j → H j = 0)
    (hG : ∀ j x y, jointValue g K x = jointValue g K y → G j x = G j y)
    (hG0 : ∀ j y, g j y = 0 → G j y = 0)
    (b : Fin N × range (jointValue g K) → ℂ)
    (hb : ∀ i, b i = G i.1 (Classical.choose i.2.property)) :
    (∑ i, ‖b i‖ₑ * ∫⁻ y in testFiber g K i.1 i.2, ‖H i.1 y‖ₑ ∂ν) =
      ∫⁻ y, ∑' j, ‖H j y‖ₑ * ‖G j y‖ₑ ∂ν := by
  classical
  let D (i : Fin N × range (jointValue g K)) := testFiber g K i.1 i.2
  let w (i : Fin N × range (jointValue g K)) (y : Y) :=
    (D i).indicator (fun y => ‖b i‖ₑ * ‖H i.1 y‖ₑ) y
  have hw i : Measurable (w i) :=
    (measurable_const.mul (hH i.1).enorm).indicator (testFiber_meas hg K i.1 i.2)
  have he i : (∫⁻ y, w i y ∂ν) = ‖b i‖ₑ * ∫⁻ y in D i, ‖H i.1 y‖ₑ ∂ν := by
    rw [show w i = (D i).indicator (fun y => ‖b i‖ₑ * ‖H i.1 y‖ₑ) from rfl,
      lintegral_indicator (testFiber_meas hg K i.1 i.2), lintegral_const_mul' _ _ (by simp)]
  change (∑ i, ‖b i‖ₑ * ∫⁻ y in D i, ‖H i.1 y‖ₑ ∂ν) = _
  rw [show (∑ i, ‖b i‖ₑ * ∫⁻ y in D i, ‖H i.1 y‖ₑ ∂ν) = ∑ i, ∫⁻ y, w i y ∂ν from
    Finset.sum_congr rfl (fun i _ => (he i).symm)]
  rw [← lintegral_finset_sum _ (fun i _ => hw i)]
  apply lintegral_congr
  intro y
  rw [Fintype.sum_prod_type, tsum_eq_sum (s := Finset.range N) (fun j hj => by
    rw [hN j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))]
    simp), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (jointIndex g K y)]
  · have hval : b (j, jointIndex g K y) = G j y :=
      (hb _).trans (hG j _ _ (Classical.choose_spec (jointIndex g K y).property))
    by_cases h : g j y = 0
    · simp [w, D, testFiber, Function.support, h, hG0 j y h]
    · simp [w, D, testFiber, Function.support, h, hval, mul_comm]
  · intro v _ hv
    have h : y ∉ D (j, v) := fun hy => hv hy.1.symm
    simp [w, h]
  · simp

private theorem seqStrip_norm_re {X : Type*} [MeasurableSpace X]
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) (B : ℝ) (f : ℕ → X → ℂ)
    (z : ℂ) (j : ℕ) (x : X) :
    ‖seqStrip p₀ p₁ p r₀ r₁ r B f z j x‖ =
      ‖seqStrip p₀ p₁ p r₀ r₁ r B f (z.re : ℂ) j x‖ := by
  simp only [seqStrip, norm_mul, stripPower_norm _ ENNReal.toReal_nonneg, Complex.ofReal_re]

private theorem piNorm_eq {I E : Type*} [Fintype I] [SeminormedAddCommGroup E]
    (a b : I → E) (h : ∀ i, ‖a i‖ = ‖b i‖) : ‖a‖ = ‖b‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  exact congrArg (fun t : I → ℝ≥0 => ((Finset.univ.sup t : ℝ≥0) : ℝ))
    (funext fun i => Subtype.ext (h i))

private theorem finiteSimpleInterp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    {p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞}
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hp : IsInterpExp θ p₀ p₁ p) (hq : IsInterpExp θ q₀ q₁ q)
    (hr : IsInterpExp θ r₀ r₁ r) (hs : IsInterpExp θ s₀ s₁ s)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    {M : (X → ℂ) → (Y → ℂ)} (hM : IsSublinear M)
    (H₀ : ∀ f, IsFiniteSimpleSeq μ f →
      mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤ ENNReal.ofReal A₀ * mixedNorm μ p₀ r₀ f)
    (H₁ : ∀ f, IsFiniteSimpleSeq μ f →
      mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤ ENNReal.ofReal A₁ * mixedNorm μ p₁ r₁ f)
    (f : ℕ → X → ℂ) (hf : IsFiniteSimpleSeq μ f) :
    mixedNorm ν q s (fun j => M (f j)) ≤
      ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * mixedNorm μ p r f := by
  classical
  obtain ⟨N, hN⟩ := hf.1
  have hp' := interp_ge_one hθ₀.le hθ₁.le hp₀ hp₁ hp
  have hq' := interp_ge_one hθ₀.le hθ₁.le hq₀ hq₁ hq
  have hr' := interp_ge_one hθ₀.le hθ₁.le hr₀ hr₁ hr
  have hs' := interp_ge_one hθ₀.le hθ₁.le hs₀ hs₁ hs
  have hp00 : p₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₀)
  have hq00 : q₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq₀)
  have hr00 : r₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr₀)
  have hs00 : s₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hs₀)
  let V := range (jointValue f N)
  letI : Fintype V := (jointValue_finite hf N).fintype
  let C := ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ)
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn : mixedNorm μ p r f ≠ ⊤ := simpleMixed_finite μ hp' hr' hf
  apply mixedDualBound ν hq' hs' _ (fun j => hM.2.2 _ (hf.2 j).1)
    (N := N) (fun j hj => by rw [hN j hj]; funext y; exact enorm_eq_zero.mp (map_enorm_zero hM y))
  intro g hg hgn
  obtain ⟨K, hK⟩ := hg.1
  let W := range (jointValue g K)
  letI : Fintype W := (jointValue_finite hg K).fintype
  let I := Fin N × W
  let D (i : I) := testFiber g K i.1 i.2
  let U (i : I) := decodeJoint f N i.1
  have hU (i : I) (v : V → ℂ) := decodeJoint_simple hf N i.1 v
  have hfin (i : I) (v : V → ℂ) :
      (∫⁻ y in D i, ‖M (U i v) y‖ₑ ∂ν) ≠ ⊤ := by
    have ht := H₀ (oneCoord i.1 (U i v)) (oneCoord_simple _ (hU i v).1
      (hU i v).2.1 (hU i v).2.2)
    have hb := (mixed_coord ν hq00 hs00 (fun j => M (oneCoord i.1 (U i v) j)) i.1).trans ht
    rw [mixed_oneCoord μ hp00 hr00] at hb
    have ht₀ : eLpNorm (M (U i v)) q₀ ν ≠ ⊤ := by
      refine ne_of_lt ((show eLpNorm (M (U i v)) q₀ ν ≤ _ by simpa [oneCoord] using hb).trans_lt ?_)
      exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
        (simpleScalarLp_finite μ hp00 (hU i v).1 (hU i v).2.1 (hU i v).2.2).lt_top
    let d : Y → ℝ≥0∞ := (D i).indicator (fun _ => 1)
    have hD := testFiber_meas hg K i.1 i.2
    have hm : Measurable d := measurable_const.indicator hD
    have hdt : ∀ y, d y ≠ ⊤ := fun y => by by_cases hy : y ∈ D i <;> simp [d, hy]
    have hdf : eLpNorm d (conjExp q₀) ν ≠ ⊤ := by
      apply rawSimpleLp_finite ν (ne_of_gt (zero_lt_one.trans_le (conjExp_ge_one hq₀))) d hm
      · refine ((finite_singleton 1).insert 0).subset ?_
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ D i <;> simp [d, hy]
      · exact hdt
      · refine (measure_mono (s := Function.support d) ?_).trans_lt (hg.2 i.1).2.2
        intro y hy
        by_contra hz
        exact hy (by simp [d, show y ∉ D i from fun h => hz h.2])
    have hh := rawHolder ν (conjExp_holder hq₀) (fun y => ‖M (U i v) y‖ₑ) d
      (hM.2.2 _ (hU i v).1).enorm hm (fun _ => by simp) hdt
    have he : (fun y => ‖M (U i v) y‖ₑ * d y) =
        (D i).indicator (fun y => ‖M (U i v) y‖ₑ) := by
      funext y
      by_cases hy : y ∈ D i <;> simp [d, hy]
    rw [he, lintegral_indicator hD] at hh
    have he' : eLpNorm (fun y => ‖M (U i v) y‖ₑ) q₀ ν =
        eLpNorm (M (U i v)) q₀ ν :=
      eLpNorm_congr_enorm_ae (Eventually.of_forall fun y => enorm_eq_self _)
    rw [he'] at hh
    exact ne_of_lt (hh.trans_lt (ENNReal.mul_lt_top ht₀.lt_top hdf.lt_top))
  have hB (B : ℝ) (hB₀ : 0 < B) (hBf : mixedNorm μ p r f ≤ ENNReal.ofReal B) :
      (∫⁻ y, ∑' j, ‖M (f j) y‖ₑ * ‖g j y‖ₑ ∂ν) ≤ C * ENNReal.ofReal B := by
    let F := seqStrip p₀ p₁ p r₀ r₁ r B f
    let G := seqStrip (conjExp q₀) (conjExp q₁) (conjExp q)
      (conjExp s₀) (conjExp s₁) (conjExp s) 1 g
    obtain ⟨hFc, hFs, hFd, _, _, _, hF₀, hF₁⟩ :=
      mixedStripFactorization μ hθ₀ hθ₁ hB₀ hp₀ hp₁ hr₀ hr₁ hp hr f hf hBf N hN
    obtain ⟨hGc, hGs, hGd, _, hGj, hGz, hG₀, hG₁⟩ :=
      mixedStripFactorization ν hθ₀ hθ₁ zero_lt_one (conjExp_ge_one hq₀) (conjExp_ge_one hq₁)
        (conjExp_ge_one hs₀) (conjExp_ge_one hs₁) (conjExp_interp hθ₀.le hθ₁.le hq₀ hq₁ hq)
        (conjExp_interp hθ₀.le hθ₁.le hs₀ hs₁ hs) g hg (by simpa using hgn) K hK
    let a (z : ℂ) (i : I) (v : V) := F z i.1 (Classical.choose v.property)
    let b (z : ℂ) (i : I) := G z i.1 (Classical.choose i.2.property)
    have hdiff : Differentiable ℂ (fun z i => b z i • a z i) := by
      apply differentiable_pi.mpr
      intro i
      exact (hGd i.1 _).smul (differentiable_pi.mpr fun v => hFd i.1 _)
    let P (z : ℂ) (i : I) := b z i • a z i
    have hnorm (z : ℂ) : ‖P z‖ = ‖P (z.re : ℂ)‖ := by
      apply piNorm_eq (P z) (P (z.re : ℂ))
      intro i
      change ‖b z i • a z i‖ = ‖b (z.re : ℂ) i • a (z.re : ℂ) i‖
      rw [norm_smul, norm_smul]
      congr 1
      · exact seqStrip_norm_re _ _ _ _ _ _ _ _ _ _ _
      · exact piNorm_eq _ _ (fun v => seqStrip_norm_re _ _ _ _ _ _ _ _ _ _ _)
    have hcomp : Continuous (fun t : ℝ => ‖P (t : ℂ)‖) :=
      (hdiff.continuous.comp Complex.continuous_ofReal).norm
    obtain ⟨B', hB'⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).image hcomp).bddAbove
    have hbound (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) : ‖P z‖ ≤ B' :=
      (hnorm z).trans_le (hB' ⟨z.re, hz, rfl⟩)
    have hdecode (z : ℂ) (i : I) : U i (a z i) = F z i.1 :=
      decodeJoint_strip _ _ _ _ _ _ _ _ _ _ hN z
    have htail (z : ℂ) (j : ℕ) (hj : N ≤ j) : M (F z j) = 0 := by
      have he : F z j = 0 := funext fun x => seqStrip_zero _ _ _ _ _ _ _ _ _ _ _
        (congrFun (hN j hj) x)
      rw [he]
      funext y
      exact enorm_eq_zero.mp (map_enorm_zero hM y)
    have hpair (z : ℂ) :
        (∑ i : I, ‖b z i‖ₑ * ∫⁻ y in D i, ‖M (U i (a z i)) y‖ₑ ∂ν) =
          ∫⁻ y, ∑' j, ‖M (F z j) y‖ₑ * ‖G z j y‖ₑ ∂ν := by
      simp_rw [hdecode]
      exact fiberPair ν hg K N _ _ (fun j => hM.2.2 _ ((hFs z).2 j).1) (htail z)
        (hGj z) (hGz z) (b z) (fun i => rfl)
    have hedge (z : ℂ) {q' s' : ℝ≥0∞} (hq' : 1 ≤ q') (hs' : 1 ≤ s')
        (A : ℝ) (hA : mixedNorm ν q' s' (fun j => M (F z j)) ≤ ENNReal.ofReal A)
        (hG : mixedNorm ν (conjExp q') (conjExp s') (G z) ≤ 1) :
        (∑ i : I, ‖b z i‖ₑ * ∫⁻ y in D i, ‖M (U i (a z i)) y‖ₑ ∂ν) ≤ ENNReal.ofReal A := by
      rw [hpair]
      obtain ⟨L, hL⟩ := (hGs z).1
      exact (mixedHolder ν hq' hs' _ _ (fun j => hM.2.2 _ ((hFs z).2 j).1)
        (fun j => ((hGs z).2 j).1) (htail z) hL).trans
        ((mul_le_mul' hA hG).trans (mul_one _).le)
    have hctr := integratedThreeLines ν M hM U D (fun i v => (hU i v).1) hfin a b hdiff
      B' hbound hθ₀ hθ₁ hA₀ hA₁
      (fun z hz => hedge z hq₀ hs₀ A₀ ((H₀ _ (hFs z)).trans
        (mul_le_of_le_one_right' (hF₀ z hz))) (hG₀ z hz))
      (fun z hz => hedge z hq₁ hs₁ A₁ ((H₁ _ (hFs z)).trans
        (mul_le_of_le_one_right' (hF₁ z hz))) (hG₁ z hz))
    rw [hpair] at hctr
    have hMctr (j : ℕ) (y : Y) :
        ‖M (F θ j) y‖ₑ = (ENNReal.ofReal B)⁻¹ * ‖M (f j) y‖ₑ := by
      have he : F θ j = (B : ℂ)⁻¹ • f j := by
        funext x
        simpa only [div_eq_mul_inv, mul_comm, Pi.smul_apply, smul_eq_mul] using hFc j x
      rw [he, map_enorm_smul hM]
      congr 1
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB₀.le, ENNReal.ofReal_inv_of_pos hB₀]
    have hGctr (j : ℕ) (y : Y) : G θ j y = g j y := by simpa using hGc j y
    simp_rw [hMctr, hGctr, mul_assoc, ENNReal.tsum_mul_left] at hctr
    rw [lintegral_const_mul' _ _ (by simpa using ne_of_gt (ENNReal.ofReal_pos.mpr hB₀))] at hctr
    have ht := mul_le_mul' hctr (le_refl (ENNReal.ofReal B))
    rw [mul_right_comm (ENNReal.ofReal B)⁻¹, ENNReal.inv_mul_cancel
      (ne_of_gt (ENNReal.ofReal_pos.mpr hB₀)) ENNReal.ofReal_ne_top, one_mul] at ht
    exact ht
  obtain ⟨t, _, htt, htl⟩ := exists_seq_strictAnti_tendsto (mixedNorm μ p r f).toReal
  have hpos (n : ℕ) : 0 < t n := ENNReal.toReal_nonneg.trans_lt (htt n)
  have hnl (n : ℕ) : mixedNorm μ p r f ≤ ENNReal.ofReal (t n) := by
    rw [← ENNReal.ofReal_toReal hn]
    exact ENNReal.ofReal_le_ofReal (htt n).le
  have hlt : Tendsto (fun n => ENNReal.ofReal (t n)) atTop (𝓝 (mixedNorm μ p r f)) := by
    rw [← ENNReal.ofReal_toReal hn]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htl
  have hlim := ENNReal.Tendsto.const_mul hlt (Or.inr hC)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hB (t n) (hpos n) (hnl n))

private theorem interp_between {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (h : IsInterpExp θ p₀ p₁ p) :
    min p₀ p₁ ≤ p ∧ p ≤ max p₀ p₁ := by
  have hlin (a : ℝ≥0∞) :
      ENNReal.ofReal (1 - θ) * a + ENNReal.ofReal θ * a = a := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ₁) hθ₀]
    simp
  constructor
  · apply ENNReal.inv_le_inv.mp
    rw [h, ← hlin ((min p₀ p₁)⁻¹)]
    exact add_le_add (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr (min_le_left _ _)))
      (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr (min_le_right _ _)))
  · apply ENNReal.inv_le_inv.mp
    rw [h, ← hlin ((max p₀ p₁)⁻¹)]
    exact add_le_add (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr (le_max_left _ _)))
      (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr (le_max_right _ _)))

private theorem memLp_between {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p₀ p₁ p : ℝ≥0∞} (h₀ : p₀ ≠ 0) (h₁ : p₁ ≠ 0) (h₀t : p₀ ≠ ⊤) (h₁t : p₁ ≠ ⊤)
    (hb₀ : min p₀ p₁ ≤ p) (hb₁ : p ≤ max p₀ p₁)
    {f : X → ℂ} (hf : Measurable f) (hf₀ : MemLp f p₀ μ) (hf₁ : MemLp f p₁ μ) :
    MemLp f p μ := by
  have hmin₀ : min p₀ p₁ ≠ 0 := by
    rcases le_total p₀ p₁ with h | h
    · simpa [min_eq_left h] using h₀
    · simpa [min_eq_right h] using h₁
  have hp₀ : p ≠ 0 := ne_of_gt (hmin₀.bot_lt.trans_le hb₀)
  have hmaxt : max p₀ p₁ ≠ ⊤ := by
    rcases le_total p₀ p₁ with h | h
    · simpa [max_eq_right h] using h₁t
    · simpa [max_eq_left h] using h₀t
  have hpt : p ≠ ⊤ := ne_of_lt (hb₁.trans_lt hmaxt.lt_top)
  have hminR := ENNReal.toReal_mono hpt hb₀
  have hmaxR := ENNReal.toReal_mono hmaxt hb₁
  have hI (a : ℝ≥0∞) (ha₀ : a ≠ 0) (hat : a ≠ ⊤) (hfa : MemLp f a μ) :
      (∫⁻ x, ‖f x‖ₑ ^ a.toReal ∂μ) < ⊤ := by
    have ha : 0 < a.toReal := ENNReal.toReal_pos ha₀ hat
    have he : (eLpNorm f a μ) ^ a.toReal = ∫⁻ x, ‖f x‖ₑ ^ a.toReal ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal ha₀ hat, ← ENNReal.rpow_mul,
        one_div_mul_cancel ha.ne', ENNReal.rpow_one]
    rw [← he]
    exact (ENNReal.rpow_ne_top_of_nonneg ha.le hfa.2.ne).lt_top
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpt]
  apply Ne.lt_top
  apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
  apply ne_of_lt
  calc
    (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ≤
        ∫⁻ x, (‖f x‖ₑ ^ p₀.toReal + ‖f x‖ₑ ^ p₁.toReal) ∂μ := by
      apply lintegral_mono
      intro x
      have hlow (hx : ‖f x‖ₑ ≤ 1) :
          ‖f x‖ₑ ^ p.toReal ≤ ‖f x‖ₑ ^ (min p₀ p₁).toReal :=
        ENNReal.rpow_le_rpow_of_exponent_ge hx hminR
      have hhigh (hx : 1 ≤ ‖f x‖ₑ) :
          ‖f x‖ₑ ^ p.toReal ≤ ‖f x‖ₑ ^ (max p₀ p₁).toReal :=
        ENNReal.rpow_le_rpow_of_exponent_le hx hmaxR
      rcases le_total ‖f x‖ₑ 1 with hx | hx <;> rcases le_total p₀ p₁ with h | h
      · exact ((min_eq_left h) ▸ hlow hx).trans le_self_add
      · exact ((min_eq_right h) ▸ hlow hx).trans le_add_self
      · exact ((max_eq_right h) ▸ hhigh hx).trans le_add_self
      · exact ((max_eq_left h) ▸ hhigh hx).trans le_self_add
    _ = (∫⁻ x, ‖f x‖ₑ ^ p₀.toReal ∂μ) + (∫⁻ x, ‖f x‖ₑ ^ p₁.toReal ∂μ) :=
      lintegral_add_left (ENNReal.continuous_rpow_const.measurable.comp hf.enorm) _
    _ < ⊤ := (ENNReal.add_ne_top.mpr ⟨(hI p₀ h₀ h₀t hf₀).ne, (hI p₁ h₁ h₁t hf₁).ne⟩).lt_top

set_option maxHeartbeats 1500000 in
private theorem finiteApproxPassage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    {p₀ q₀ r₀ s₀ p q r s : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hp₀t : p₀ ≠ ⊤) (hpt : p ≠ ⊤)
    {A C : ℝ≥0∞} (hA : A ≠ ⊤) (hC : C ≠ ⊤)
    {M : (X → ℂ) → (Y → ℂ)} (hM : IsSublinear M)
    (H₀ : ∀ f, (∀ j, Measurable (f j)) →
      mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤ A * mixedNorm μ p₀ r₀ f)
    (H : ∀ f, IsFiniteSimpleSeq μ f →
      mixedNorm ν q s (fun j => M (f j)) ≤ C * mixedNorm μ p r f)
    (f : ℕ → X → ℂ) (hf : ∀ j, Measurable (f j))
    (hf₀ : ∀ j, MemLp (f j) p₀ μ) (hfp : ∀ j, MemLp (f j) p μ)
    (N : ℕ) (hN : ∀ j, N ≤ j → f j = 0) :
    mixedNorm ν q s (fun j => M (f j)) ≤ C * mixedNorm μ p r f := by
  classical
  have hq00 : q₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq₀)
  have hs00 : s₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hs₀)
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
  have hs0 : s ≠ 0 := ne_of_gt (zero_lt_one.trans_le hs)
  choose k hkf hk₀ hkp using fun j =>
    scalarSimpleApprox μ hp₀ hp hp₀t hpt (hf j) (hf₀ j) (hfp j)
  let g (n : ℕ) := cutSeq N (fun j => (k j n : X → ℂ))
  have hgm (n j : ℕ) : Measurable (g n j) := by
    by_cases hj : j < N
    · simpa only [g, cutSeq, if_pos hj] using (k j n).measurable
    · simp only [g, cutSeq, if_neg hj]
      exact measurable_const
  have hg (n : ℕ) : IsFiniteSimpleSeq μ (g n) := by
    refine ⟨⟨N, fun j hj => if_neg (Nat.not_lt.mpr hj)⟩, fun j => ⟨hgm n j, ?_, ?_⟩⟩
    · by_cases hj : j < N
      · exact (by simpa only [g, cutSeq, if_pos hj] using (k j n).finite_range)
      · simp only [g, cutSeq, if_neg hj]
        exact (finite_singleton 0).subset (by rintro _ ⟨x, rfl⟩; simp)
    · by_cases hj : j < N
      · simpa only [g, cutSeq, if_pos hj] using hkf j n
      · simp [g, cutSeq, hj]
  let d (n : ℕ) := g n - f
  have hdm (n j : ℕ) : Measurable (d n j) := (hgm n j).sub (hf j)
  have hdn (n j : ℕ) (hj : N ≤ j) : d n j = 0 := by
    simp [d, g, cutSeq, Nat.not_lt.mpr hj, hN j hj]
  have hdl {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
      (hl : ∀ j, Tendsto (fun n => eLpNorm ((k j n : X → ℂ) - f j) a μ) atTop (𝓝 0)) :
      Tendsto (fun n => mixedNorm μ a b (d n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ∑ j ∈ Finset.range N, eLpNorm (d n j) a μ) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finset_sum (Finset.range N) (a := fun _ => (0 : ℝ≥0∞)) fun j hj => by
          simpa only [d, Pi.sub_apply, g, cutSeq, if_pos (Finset.mem_range.mp hj)] using hl j)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => mixed_finite_sum_le μ ha hb _ (hdm n) N (hdn n))
  have hl₀ := hdl hp₀ hr₀ hk₀
  have hlp := hdl hp hr hkp
  let E (n : ℕ) (y : Y) := ∑ j ∈ Finset.range N, ‖M (d n j) y‖
  have hEm (n : ℕ) : Measurable (E n) :=
    Finset.measurable_sum _ (fun j _ => (hM.2.2 _ (hdm n j)).norm)
  have hEscalar (n j : ℕ) :
      eLpNorm (fun y => ‖M (d n j) y‖) q₀ ν ≤ A * mixedNorm μ p₀ r₀ (d n) := by
    have he : eLpNorm (fun y => ‖M (d n j) y‖) q₀ ν = eLpNorm (M (d n j)) q₀ ν := by
      apply eLpNorm_congr_enorm_ae
      exact Eventually.of_forall fun y => by simp
    rw [he]
    exact (mixed_coord ν hq00 hs00 (fun i => M (d n i)) j).trans (H₀ (d n) (hdm n))
  have hEbound (n : ℕ) : eLpNorm (E n) q₀ ν ≤
      ∑ _j ∈ Finset.range N, A * mixedNorm μ p₀ r₀ (d n) := by
    have he := eLpNorm_sum_le (μ := ν) (p := q₀) (s := Finset.range N)
      (f := fun j y => ‖M (d n j) y‖) (fun j _ => (hM.2.2 _ (hdm n j)).norm.aestronglyMeasurable) hq₀
    have hsum : (∑ j ∈ Finset.range N, fun y => ‖M (d n j) y‖) = E n := by
      funext y
      simp only [Finset.sum_apply, E]
    rw [hsum] at he
    exact he.trans (Finset.sum_le_sum fun j _ => hEscalar n j)
  have hElim : Tendsto (fun n => eLpNorm (E n) q₀ ν) atTop (𝓝 0) := by
    have hl : Tendsto (fun n => A * mixedNorm μ p₀ r₀ (d n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl₀ (Or.inr hA)
    have hsum : Tendsto (fun n => ∑ _j ∈ Finset.range N, A * mixedNorm μ p₀ r₀ (d n))
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finset_sum (Finset.range N) (a := fun _ => (0 : ℝ≥0∞)) fun _ _ => hl)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) hEbound
  have hmeasure : TendstoInMeasure ν E atTop (0 : Y → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hq00 (fun n => (hEm n).aestronglyMeasurable)
      aestronglyMeasurable_const (by simpa only [sub_zero] using hElim)
  obtain ⟨ns, hns, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hconv : ∀ᵐ y ∂ν, ∀ j,
      Tendsto (fun n => ‖M (g (ns n) j) y‖ₑ) atTop (𝓝 ‖M (f j) y‖ₑ) := by
    filter_upwards [hae] with y hy j
    have hdist (n : ℕ) : dist ‖M (g (ns n) j) y‖ ‖M (f j) y‖ ≤ E (ns n) y := by
      rw [Real.dist_eq]
      have h := map_norm_sub_le hM (g (ns n) j) (f j) y
      by_cases hj : j < N
      · exact h.trans (Finset.single_le_sum (f := fun j => ‖M (d (ns n) j) y‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj))
      · have hz := hdn (ns n) j (Nat.le_of_not_gt hj)
        rw [show g (ns n) j - f j = d (ns n) j from rfl, hz] at h
        have h0 : M 0 y = 0 := enorm_eq_zero.mp (map_enorm_zero hM y)
        exact (h.trans_eq (by rw [h0, norm_zero])).trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hl : Tendsto (fun n => dist ‖M (g (ns n) j) y‖ ‖M (f j) y‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun _ => dist_nonneg) hdist
    have hn : Tendsto (fun n => ‖M (g (ns n) j) y‖) atTop (𝓝 ‖M (f j) y‖) :=
      tendsto_iff_dist_tendsto_zero.mpr hl
    simpa only [Function.comp_def, ofReal_norm] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn
  have hdle (ε : ℝ) (hε : 0 < ε) :
      mixedNorm ν q s (fun j => M (f j)) ≤ C * (mixedNorm μ p r f + ENNReal.ofReal ε) := by
    have hh := (tendsto_order.1 (hlp.comp hns.tendsto_atTop)).2 _ (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨L, hL⟩ := eventually_atTop.1 hh
    have htail (n : ℕ) : mixedNorm μ p r (d (ns (n + L))) ≤ ENNReal.ofReal ε :=
      (hL (n + L) (by omega)).le
    have hshift : Tendsto (fun n : ℕ => n + L) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => hn.trans (Nat.le_add_right n L)
    rw [← rawMixed_eq ν hq0 hs0]
    apply rawMixed_fatou ν hq0 hs0 (fun n j y => ‖M (g (ns (n + L)) j) y‖ₑ)
    · exact fun n j => (hM.2.2 _ (hgm (ns (n + L)) j)).enorm
    · exact hconv.mono fun y hy j => (hy j).comp hshift
    · intro n
      rw [rawMixed_eq ν hq0 hs0]
      refine (H _ (hg _)).trans (mul_le_mul' le_rfl ?_)
      have he : f + d (ns (n + L)) = g (ns (n + L)) := by dsimp [d]; abel
      calc
        _ = mixedNorm μ p r (f + d (ns (n + L))) := congrArg (mixedNorm μ p r) he.symm
        _ ≤ mixedNorm μ p r f + mixedNorm μ p r (d (ns (n + L))) :=
          mixed_add_norm μ hp hr hf (hdm (ns (n + L)))
        _ ≤ _ := add_le_add le_rfl (htail n)
  obtain ⟨t, _, ht, htl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hl : Tendsto (fun n => ENNReal.ofReal (t n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htl
  have hl' : Tendsto (fun n => mixedNorm μ p r f + ENNReal.ofReal (t n)) atTop
      (𝓝 (mixedNorm μ p r f)) := by simpa only [add_zero] using tendsto_const_nhds.add hl
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul hl' (Or.inr hC))
    (Eventually.of_forall fun n => hdle (t n) (ht n))

theorem OMA.solution : type_of% @OMA.S_mo_364687.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ μ ν _ p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s θ hθ₀ hθ₁
      hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs A₀ A₁ hA₀ hA₁ M hM
    exact finiteSimpleInterp μ ν hθ₀ hθ₁ hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁
      hp hq hr hs hA₀ hA₁ hM
  · intro X Y _ _ μ ν _ p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s θ hθ₀ hθ₁
      hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp₀t hp₁t _ _ hp hq hr hs A₀ A₁ hA₀ hA₁ M hM
      H₀ H₁ f hf hfn₀ hfn₁
    have hp' := interp_ge_one hθ₀.le hθ₁.le hp₀ hp₁ hp
    have hq' := interp_ge_one hθ₀.le hθ₁.le hq₀ hq₁ hq
    have hr' := interp_ge_one hθ₀.le hθ₁.le hr₀ hr₁ hr
    have hs' := interp_ge_one hθ₀.le hθ₁.le hs₀ hs₁ hs
    have hp00 : p₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₀)
    have hp10 : p₁ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₁)
    have hr00 : r₀ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr₀)
    have hr10 : r₁ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr₁)
    have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp')
    have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq')
    have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr')
    have hs0 : s ≠ 0 := ne_of_gt (zero_lt_one.trans_le hs')
    have hpt : p ≠ ⊤ := fun ht => hp₀t (interp_top_endpoint hθ₀ hθ₁ hp ht).1
    have hmp₀ (j : ℕ) : MemLp (f j) p₀ μ :=
      ⟨(hf j).aestronglyMeasurable, (mixed_coord μ hp00 hr00 f j).trans_lt hfn₀⟩
    have hmp₁ (j : ℕ) : MemLp (f j) p₁ μ :=
      ⟨(hf j).aestronglyMeasurable, (mixed_coord μ hp10 hr10 f j).trans_lt hfn₁⟩
    have hpb := interp_between hθ₀.le hθ₁.le hp
    have hmp (j : ℕ) : MemLp (f j) p μ :=
      memLp_between μ hp00 hp10 hp₀t hp₁t hpb.1 hpb.2 (hf j) (hmp₀ j) (hmp₁ j)
    have H := finiteSimpleInterp μ ν hθ₀ hθ₁ hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs
      hA₀ hA₁ hM (fun f hf => H₀ f (fun j => (hf.2 j).1)) (fun f hf => H₁ f (fun j => (hf.2 j).1))
    rw [mixed_cut_sup ν hq0 hs0 _ (fun j => hM.2.2 _ (hf j))]
    refine iSup_le fun N => ?_
    have he : cutSeq N (fun j => M (f j)) = fun j => M (cutSeq N f j) := by
      funext j
      by_cases hj : j < N
      · simp [cutSeq, hj]
      · simp only [cutSeq, if_neg hj]
        funext y
        exact (enorm_eq_zero.mp (map_enorm_zero hM y)).symm
    rw [he]
    have hcut (j : ℕ) : Measurable (cutSeq N f j) := by
      by_cases hj : j < N
      · simpa [cutSeq, hj] using hf j
      · simp only [cutSeq, if_neg hj]
        exact measurable_const
    have hmcut (a : ℝ≥0∞) (hmem : ∀ j, MemLp (f j) a μ) (j : ℕ) : MemLp (cutSeq N f j) a μ := by
      by_cases hj : j < N
      · simpa [cutSeq, hj] using hmem j
      · simp [cutSeq, hj, MemLp.zero]
    refine (finiteApproxPassage μ ν hp₀ hq₀ hr₀ hs₀ hp' hq' hr' hs' hp₀t hpt
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hM H₀ H _ hcut (hmcut _ hmp₀)
      (hmcut _ hmp) N (fun j hj => if_neg (Nat.not_lt.mpr hj))).trans ?_
    apply mul_le_mul' le_rfl
    apply mixed_mono μ hp0 hr0
    exact Eventually.of_forall fun x j => by
      by_cases hj : j < N <;> simp [cutSeq, hj]
