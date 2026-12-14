import OMAStatements.S_mo_91179

namespace MO91179Proof

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Classical

/-! # Part 1: Gaussian Moments and Joint Brownian Increments -/

/-! ## Section 1: Moments, cosine expectation, and integrability of centered Gaussians -/

lemma hasDerivAt_exp_mul_sq (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s ^ 2)) (2 * c * t * Real.exp (c * t ^ 2)) t := by
  have h1 : HasDerivAt (fun s => c * s ^ 2) (2 * c * t) t := by
    rw [show 2 * c * t = c * ((2 : ℕ) * t ^ (2 - 1)) by norm_num; ring]
    exact (hasDerivAt_pow 2 t).const_mul c
  simpa [mul_comm] using h1.exp

lemma iteratedDeriv_exp_mul_sq_zero (c : ℝ) :
    iteratedDeriv 1 (fun s => Real.exp (c * s ^ 2)) 0 = 0 ∧
    iteratedDeriv 2 (fun s => Real.exp (c * s ^ 2)) 0 = 2 * c ∧
    iteratedDeriv 3 (fun s => Real.exp (c * s ^ 2)) 0 = 0 ∧
    iteratedDeriv 4 (fun s => Real.exp (c * s ^ 2)) 0 = 12 * c ^ 2 := by
  have hd1 : deriv (fun s => Real.exp (c * s ^ 2)) = fun s => 2 * c * s * Real.exp (c * s ^ 2) := by
    ext s; exact (hasDerivAt_exp_mul_sq c s).deriv
  have hd2_at : ∀ s, HasDerivAt (fun t => 2 * c * t * Real.exp (c * t ^ 2))
      ((2 * c + 4 * c ^ 2 * s ^ 2) * Real.exp (c * s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun t => 2 * c * t) (2 * c) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * c)
    rw [show (2 * c + 4 * c ^ 2 * s ^ 2) * Real.exp (c * s ^ 2) =
        2 * c * Real.exp (c * s ^ 2) + 2 * c * s * (2 * c * s * Real.exp (c * s ^ 2)) by ring]
    exact h1.mul (hasDerivAt_exp_mul_sq c s)
  have hd2 : deriv (fun s => 2 * c * s * Real.exp (c * s ^ 2)) =
      fun s => (2 * c + 4 * c ^ 2 * s ^ 2) * Real.exp (c * s ^ 2) := by
    ext s; exact (hd2_at s).deriv
  have hd3_at : ∀ s, HasDerivAt (fun t => (2 * c + 4 * c ^ 2 * t ^ 2) * Real.exp (c * t ^ 2))
      ((12 * c ^ 2 * s + 8 * c ^ 3 * s ^ 3) * Real.exp (c * s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun t => 2 * c + 4 * c ^ 2 * t ^ 2) (8 * c ^ 2 * s) s := by
      rw [show 8 * c ^ 2 * s = 0 + 4 * c ^ 2 * ((2 : ℕ) * s ^ (2 - 1)) by norm_num; ring]
      exact (hasDerivAt_const s (2 * c)).add ((hasDerivAt_pow 2 s).const_mul (4 * c ^ 2))
    rw [show (12 * c ^ 2 * s + 8 * c ^ 3 * s ^ 3) * Real.exp (c * s ^ 2) =
        8 * c ^ 2 * s * Real.exp (c * s ^ 2) +
          (2 * c + 4 * c ^ 2 * s ^ 2) * (2 * c * s * Real.exp (c * s ^ 2)) by ring]
    exact h1.mul (hasDerivAt_exp_mul_sq c s)
  have hd3 : deriv (fun s => (2 * c + 4 * c ^ 2 * s ^ 2) * Real.exp (c * s ^ 2)) =
      fun s => (12 * c ^ 2 * s + 8 * c ^ 3 * s ^ 3) * Real.exp (c * s ^ 2) := by
    ext s; exact (hd3_at s).deriv
  have hd4_at : ∀ s, HasDerivAt (fun t => (12 * c ^ 2 * t + 8 * c ^ 3 * t ^ 3) * Real.exp (c * t ^ 2))
      ((12 * c ^ 2 + 48 * c ^ 3 * s ^ 2 + 16 * c ^ 4 * s ^ 4) * Real.exp (c * s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun t => 12 * c ^ 2 * t + 8 * c ^ 3 * t ^ 3)
        (12 * c ^ 2 + 24 * c ^ 3 * s ^ 2) s := by
      rw [show 12 * c ^ 2 + 24 * c ^ 3 * s ^ 2 =
          12 * c ^ 2 * 1 + 8 * c ^ 3 * ((3 : ℕ) * s ^ (3 - 1)) by norm_num; ring]
      exact ((hasDerivAt_id s).const_mul (12 * c ^ 2)).add
        ((hasDerivAt_pow 3 s).const_mul (8 * c ^ 3))
    rw [show (12 * c ^ 2 + 48 * c ^ 3 * s ^ 2 + 16 * c ^ 4 * s ^ 4) * Real.exp (c * s ^ 2) =
        (12 * c ^ 2 + 24 * c ^ 3 * s ^ 2) * Real.exp (c * s ^ 2) +
          (12 * c ^ 2 * s + 8 * c ^ 3 * s ^ 3) * (2 * c * s * Real.exp (c * s ^ 2)) by ring]
    exact h1.mul (hasDerivAt_exp_mul_sq c s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_zero, hd1]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      hd1, hd2, hd3]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_zero, hd1, hd2, hd3, (hd4_at 0).deriv]; simp

lemma integral_pow_gaussianReal_zero (v : ℝ≥0) :
    (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 ∧
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) ∧
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) = 0 ∧
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial
  have hmgf : mgf id (gaussianReal 0 v) = fun s => Real.exp (((v : ℝ) / 2) * s ^ 2) := by
    rw [mgf_id_gaussianReal]
    ext s; congr 1; ring
  have hd := iteratedDeriv_exp_mul_sq_zero ((v : ℝ) / 2)
  have h1 := iteratedDeriv_mgf_zero hmem 1
  have h2 := iteratedDeriv_mgf_zero hmem 2
  have h3 := iteratedDeriv_mgf_zero hmem 3
  have h4 := iteratedDeriv_mgf_zero hmem 4
  rw [hmgf] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · have := h2.symm.trans hd.2.1
    simpa [Pi.pow_apply] using this.trans (by ring)
  · simpa [Pi.pow_apply] using h3.symm.trans hd.2.2.1
  · have := h4.symm.trans hd.2.2.2
    simpa [Pi.pow_apply] using this.trans (by ring)

lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hmlp : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal 0 v) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)
    have hnorm := hmlp.integrable_norm_pow hk
    refine hnorm.mono' ((continuous_pow k).aestronglyMeasurable) ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]

lemma integral_cos_sin_gaussianReal_zero (v : ℝ≥0) (lam : ℝ) :
    (∫ x : ℝ, Real.cos (lam * x) ∂gaussianReal 0 v) = Real.exp (-((v : ℝ) * lam ^ 2 / 2)) ∧
    (∫ x : ℝ, Real.sin (lam * x) ∂gaussianReal 0 v) = 0 := by
  have hcf := charFun_gaussianReal (μ := 0) (v := v) lam
  rw [charFun_apply_real] at hcf
  have hint : Integrable (fun x : ℝ => Complex.exp (↑lam * ↑x * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    · filter_upwards with x
      have harg : (lam : ℂ) * (x : ℂ) * Complex.I = ((lam * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ x : ℝ, Complex.exp (↑lam * ↑x * Complex.I) ∂gaussianReal 0 v).re =
      ∫ x : ℝ, Real.cos (lam * x) ∂gaussianReal 0 v := by
    have := Complex.reCLM.integral_comp_comm hint
    dsimp [Complex.reCLM] at this
    rw [← this]
    congr 1; ext x
    have harg : (lam : ℂ) * (x : ℂ) * Complex.I = ((lam * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (∫ x : ℝ, Complex.exp (↑lam * ↑x * Complex.I) ∂gaussianReal 0 v).im =
      ∫ x : ℝ, Real.sin (lam * x) ∂gaussianReal 0 v := by
    have := Complex.imCLM.integral_comp_comm hint
    dsimp [Complex.imCLM] at this
    rw [← this]
    congr 1; ext x
    have harg : (lam : ℂ) * (x : ℂ) * Complex.I = ((lam * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs : Complex.exp (↑lam * ↑(0 : ℝ) * Complex.I - ↑(v : ℝ) * (lam : ℂ) ^ 2 / 2) =
      ↑(Real.exp (-((v : ℝ) * lam ^ 2 / 2))) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hrhs] at hcf
  constructor
  · rw [← hre, hcf, Complex.ofReal_re]
  · rw [← him, hcf, Complex.ofReal_im]

lemma hasLaw_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {v : ℝ≥0} (hf : HasLaw f (gaussianReal 0 v) P) (k : ℕ) :
    Integrable (fun ω => f ω ^ k) P := by
  have hi : Integrable (fun x : ℝ => x ^ k) (P.map f) := by
    rw [hf.map_eq]; exact integrable_pow_gaussianReal v k
  exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable hf.aemeasurable).mp hi

lemma hasLaw_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {v : ℝ≥0} (hf : HasLaw f (gaussianReal 0 v) P) :
    (∫ ω, f ω ∂P) = 0 ∧
    (∫ ω, f ω ^ 2 ∂P) = (v : ℝ) ∧
    (∫ ω, f ω ^ 3 ∂P) = 0 ∧
    (∫ ω, f ω ^ 4 ∂P) = 3 * (v : ℝ) ^ 2 := by
  have hm := integral_pow_gaussianReal_zero v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using (hf.integral_comp continuous_id.aestronglyMeasurable).trans hm.1
  · simpa [Function.comp_def] using (hf.integral_comp (continuous_pow 2).aestronglyMeasurable).trans hm.2.1
  · simpa [Function.comp_def] using (hf.integral_comp (continuous_pow 3).aestronglyMeasurable).trans hm.2.2.1
  · simpa [Function.comp_def] using (hf.integral_comp (continuous_pow 4).aestronglyMeasurable).trans hm.2.2.2

lemma hasLaw_cos_sin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {v : ℝ≥0} (hf : HasLaw f (gaussianReal 0 v) P) (lam : ℝ) :
    (∫ ω, Real.cos (lam * f ω) ∂P) = Real.exp (-((v : ℝ) * lam ^ 2 / 2)) ∧
    (∫ ω, Real.sin (lam * f ω) ∂P) = 0 := by
  have hcs := integral_cos_sin_gaussianReal_zero v lam
  constructor
  · have hc : Continuous (fun x : ℝ => Real.cos (lam * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    simpa [Function.comp_def] using (hf.integral_comp hc.aestronglyMeasurable).trans hcs.1
  · have hs : Continuous (fun x : ℝ => Real.sin (lam * x)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    simpa [Function.comp_def] using (hf.integral_comp hs.aestronglyMeasurable).trans hcs.2

/-! ## Section 2: Product independence and joint Brownian increments -/

lemma indepFun_prod_of_indepFun_pairs {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A₁ : Ω → α₁} {B₁ : Ω → β₁} {A₂ : Ω → α₂} {B₂ : Ω → β₂}
    (hA₁ : AEMeasurable A₁ P) (hB₁ : AEMeasurable B₁ P)
    (hA₂ : AEMeasurable A₂ P) (hB₂ : AEMeasurable B₂ P)
    (h12 : IndepFun (fun ω => (A₁ ω, B₁ ω)) (fun ω => (A₂ ω, B₂ ω)) P)
    (h1 : IndepFun A₁ B₁ P) (h2 : IndepFun A₂ B₂ P) :
    IndepFun (fun ω => (A₁ ω, A₂ ω)) (fun ω => (B₁ ω, B₂ ω)) P := by
  have hA12 : AEMeasurable (fun ω => (A₁ ω, A₂ ω)) P := hA₁.prodMk hA₂
  have hB12 : AEMeasurable (fun ω => (B₁ ω, B₂ ω)) P := hB₁.prodMk hB₂
  have hAB1 : AEMeasurable (fun ω => (A₁ ω, B₁ ω)) P := hA₁.prodMk hB₁
  have hAB2 : AEMeasurable (fun ω => (A₂ ω, B₂ ω)) P := hA₂.prodMk hB₂
  rw [indepFun_iff_map_prod_eq_prod_map_map hA12 hB12]
  have hmap12 := (indepFun_iff_map_prod_eq_prod_map_map hAB1 hAB2).mp h12
  have hmap1 := (indepFun_iff_map_prod_eq_prod_map_map hA₁ hB₁).mp h1
  have hmap2 := (indepFun_iff_map_prod_eq_prod_map_map hA₂ hB₂).mp h2
  have hA_ind : IndepFun A₁ A₂ P :=
    h12.comp (measurable_fst : Measurable (Prod.fst : α₁ × β₁ → α₁))
      (measurable_fst : Measurable (Prod.fst : α₂ × β₂ → α₂))
  have hB_ind : IndepFun B₁ B₂ P :=
    h12.comp (measurable_snd : Measurable (Prod.snd : α₁ × β₁ → β₁))
      (measurable_snd : Measurable (Prod.snd : α₂ × β₂ → β₂))
  have hmapA := (indepFun_iff_map_prod_eq_prod_map_map hA₁ hA₂).mp hA_ind
  have hmapB := (indepFun_iff_map_prod_eq_prod_map_map hB₁ hB₂).mp hB_ind
  let swap : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hswap_meas : Measurable swap :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hLHS : P.map (fun ω => ((A₁ ω, A₂ ω), (B₁ ω, B₂ ω))) =
      ((P.map A₁).prod (P.map B₁) |>.prod ((P.map A₂).prod (P.map B₂))).map swap := by
    rw [← hmap1, ← hmap2, ← hmap12, AEMeasurable.map_map_of_aemeasurable hswap_meas.aemeasurable
      (hAB1.prodMk hAB2)]
    rfl
  rw [hLHS, hmapA, hmapB]
  have : IsProbabilityMeasure (P.map A₁) := Measure.isProbabilityMeasure_map hA₁
  have : IsProbabilityMeasure (P.map B₁) := Measure.isProbabilityMeasure_map hB₁
  have : IsProbabilityMeasure (P.map A₂) := Measure.isProbabilityMeasure_map hA₂
  have : IsProbabilityMeasure (P.map B₂) := Measure.isProbabilityMeasure_map hB₂
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hswap_meas (hs.prod ht)]
  rw [Measure.prod_apply (hswap_meas (hs.prod ht))]
  have hslice : ∀ p : α₁ × β₁,
      ((P.map A₂).prod (P.map B₂)) (Prod.mk p ⁻¹' (swap ⁻¹' (s ×ˢ t))) =
      (P.map A₂) (Prod.mk p.1 ⁻¹' s) * (P.map B₂) (Prod.mk p.2 ⁻¹' t) := by
    intro p
    have hset : Prod.mk p ⁻¹' (swap ⁻¹' (s ×ˢ t)) = (Prod.mk p.1 ⁻¹' s) ×ˢ (Prod.mk p.2 ⁻¹' t) := by
      ext q; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hslice]
  have hf1 : AEMeasurable (fun a₁ : α₁ => (P.map A₂) (Prod.mk a₁ ⁻¹' s)) (P.map A₁) :=
    (measurable_measure_prodMk_left hs).aemeasurable
  have hf2 : AEMeasurable (fun b₁ : β₁ => (P.map B₂) (Prod.mk b₁ ⁻¹' t)) (P.map B₁) :=
    (measurable_measure_prodMk_left ht).aemeasurable
  rw [lintegral_prod_mul hf1 hf2, ← Measure.prod_apply hs, ← Measure.prod_apply ht]

/-- Countable past index: evaluates at `min q t₀`, capturing all rationals `≤ t₀` AND `t₀` itself. -/
noncomputable def pastIdx (t₀ : ℝ≥0) (q : ℚ≥0) : ℝ≥0 := min (q : ℝ≥0) t₀

lemma pastIdx_le (t₀ : ℝ≥0) (q : ℚ≥0) : pastIdx t₀ q ≤ t₀ := min_le_right _ _

/-- Past trajectory of `(X, Z)` up to time `t₀` indexed by countable `ℚ≥0`. -/
noncomputable def pastPair {Ω : Type*} (X Z : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) :=
  (fun q => X (pastIdx t₀ q) ω, fun q => Z (pastIdx t₀ q) ω)

/-- Past trajectory of a single process `X` up to time `t₀` indexed by countable `ℚ≥0`. -/
noncomputable def pastOne {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (ω : Ω) : ℚ≥0 → ℝ :=
  fun q => X (pastIdx t₀ q) ω

lemma aemeasurable_pastOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (t₀ : ℝ≥0) :
    AEMeasurable (pastOne X t₀) P :=
  aemeasurable_pi_iff.mpr fun q => hX.aemeasurable (pastIdx t₀ q)

lemma aemeasurable_pastPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P) (t₀ : ℝ≥0) :
    AEMeasurable (pastPair X Z t₀) P :=
  (aemeasurable_pastOne hX t₀).prodMk (aemeasurable_pastOne hZ t₀)

/-- Extracting `X t₀` as a measurable coordinate of `pastOne X t₀`. -/
lemma eval_at_eq_pastOne {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) :
    X t₀ = (fun f : ℚ≥0 → ℝ => f (⌈(t₀ : ℝ)⌉₊ : ℚ≥0)) ∘ pastOne X t₀ := by
  ext ω
  simp only [Function.comp_apply, pastOne, pastIdx]
  have hle : t₀ ≤ ((⌈(t₀ : ℝ)⌉₊ : ℚ≥0) : ℝ≥0) := by
    exact_mod_cast Nat.le_ceil (t₀ : ℝ)
  rw [min_eq_right hle]

lemma indepFun_inc_pastOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (t₀ h : ℝ≥0) :
    IndepFun (fun ω => X (t₀ + h) ω - X t₀ ω) (pastOne X t₀) P := by
  have hind := hX.indepFun_shift t₀
  have hφ : Measurable (fun f : ℝ≥0 → ℝ => f h) := measurable_pi_apply h
  have hψ : Measurable (fun g : Set.Iic t₀ → ℝ => fun q : ℚ≥0 => g ⟨pastIdx t₀ q, pastIdx_le t₀ q⟩) :=
    measurable_pi_lambda _ fun q => measurable_pi_apply (⟨pastIdx t₀ q, pastIdx_le t₀ q⟩ : Set.Iic t₀)
  exact hind.comp hφ hψ

lemma indepFun_joint_inc_pastPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) (t₀ h : ℝ≥0) :
    IndepFun (fun ω => (X (t₀ + h) ω - X t₀ ω, Z (t₀ + h) ω - Z t₀ ω)) (pastPair X Z t₀) P := by
  have hA₁ : AEMeasurable (fun ω => X (t₀ + h) ω - X t₀ ω) P :=
    (hX.aemeasurable (t₀ + h)).sub (hX.aemeasurable t₀)
  have hA₂ : AEMeasurable (fun ω => Z (t₀ + h) ω - Z t₀ ω) P :=
    (hZ.aemeasurable (t₀ + h)).sub (hZ.aemeasurable t₀)
  have hB₁ : AEMeasurable (pastOne X t₀) P := aemeasurable_pastOne hX t₀
  have hB₂ : AEMeasurable (pastOne Z t₀) P := aemeasurable_pastOne hZ t₀
  have hφ : Measurable (fun f : ℝ≥0 → ℝ => (f (t₀ + h) - f t₀, fun q : ℚ≥0 => f (pastIdx t₀ q))) :=
    ((measurable_pi_apply (t₀ + h)).sub (measurable_pi_apply t₀)).prodMk
      (measurable_pi_lambda _ fun q => measurable_pi_apply (pastIdx t₀ q))
  have h12 := hXZ.comp hφ hφ
  exact indepFun_prod_of_indepFun_pairs hA₁ hB₁ hA₂ hB₂ h12
    (indepFun_inc_pastOne hX t₀ h) (indepFun_inc_pastOne hZ t₀ h)

lemma indepFun_inc_X_Z {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    (t₀ h : ℝ≥0) :
    IndepFun (fun ω => X (t₀ + h) ω - X t₀ ω) (fun ω => Z (t₀ + h) ω - Z t₀ ω) P := by
  have hφ : Measurable (fun f : ℝ≥0 → ℝ => f (t₀ + h) - f t₀) :=
    (measurable_pi_apply (t₀ + h)).sub (measurable_pi_apply t₀)
  exact hXZ.comp hφ hφ

/-- Correlated linear combination `Y_t = ρ X_t + √(1 - ρ²) Z_t`. -/
noncomputable def corrProc {Ω : Type*} (X Z : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Z t ω

lemma hasLaw_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (t₀ h : ℝ≥0) :
    HasLaw (fun ω => X (t₀ + h) ω - X t₀ ω) (gaussianReal 0 h) P := by
  have hl := hX.hasLaw_sub (t₀ + h) t₀
  change HasLaw (X (t₀ + h) - X t₀) (gaussianReal 0 h) P
  convert hl using 1
  congr 1
  ext
  simp [NNReal.coe_add]

lemma corrProc_inc_indep_pastPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) (ρ : ℝ) (t₀ h : ℝ≥0) :
    IndepFun (fun ω => corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) (pastPair X Z t₀) P := by
  have hind := indepFun_joint_inc_pastPair hX hZ hXZ t₀ h
  have hφ : Measurable (fun p : ℝ × ℝ => ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hcomp := hind.comp hφ measurable_id
  have heq : (fun ω => corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) =
      (fun p : ℝ × ℝ => ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) ∘
        (fun ω => (X (t₀ + h) ω - X t₀ ω, Z (t₀ + h) ω - Z t₀ ω)) := by
    ext ω; simp only [Function.comp_apply, corrProc]; ring
  rw [heq]
  exact hcomp

lemma corrProc_inc_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (ρ : ℝ) (t₀ h : ℝ≥0) (k : ℕ) :
    Integrable (fun ω => (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ k) P := by
  set dX : Ω → ℝ := fun ω => X (t₀ + h) ω - X t₀ ω
  set dZ : Ω → ℝ := fun ω => Z (t₀ + h) ω - Z t₀ ω
  set a : ℝ := ρ
  set b : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hXint : Integrable (fun ω => |dX ω| ^ k) P := by
    have := hasLaw_integrable_pow (hasLaw_sub_add hX t₀ h) (2 * k)
    have hnorm := (hasLaw_integrable_pow (hasLaw_sub_add hX t₀ h) k).norm
    simpa [Real.norm_eq_abs, abs_pow] using hnorm
  have hZint : Integrable (fun ω => |dZ ω| ^ k) P := by
    have hnorm := (hasLaw_integrable_pow (hasLaw_sub_add hZ t₀ h) k).norm
    simpa [Real.norm_eq_abs, abs_pow] using hnorm
  have heq : (fun ω => (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ k) =
      fun ω => (a * dX ω + b * dZ ω) ^ k := by
    ext ω; simp only [corrProc, dX, dZ, a, b]; ring
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun ω => (a * dX ω + b * dZ ω) ^ k) P := by
    have hmX := ((hX.aemeasurable (t₀ + h)).sub (hX.aemeasurable t₀)).aestronglyMeasurable
    have hmZ := ((hZ.aemeasurable (t₀ + h)).sub (hZ.aemeasurable t₀)).aestronglyMeasurable
    exact ((hmX.const_mul a).add (hmZ.const_mul b)).pow k
  have hdom : Integrable (fun ω => (2 * max |a| |b|) ^ k * (|dX ω| ^ k + |dZ ω| ^ k)) P :=
    (hXint.add hZint).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |a * dX ω + b * dZ ω| ≤ (2 * max |a| |b|) * max |dX ω| |dZ ω| := by
    calc |a * dX ω + b * dZ ω| ≤ |a| * |dX ω| + |b| * |dZ ω| := by
          simpa [abs_mul] using abs_add_le (a * dX ω) (b * dZ ω)
      _ ≤ max |a| |b| * max |dX ω| |dZ ω| + max |a| |b| * max |dX ω| |dZ ω| := by
          gcongr <;> simp
      _ = (2 * max |a| |b|) * max |dX ω| |dZ ω| := by ring
  calc |a * dX ω + b * dZ ω| ^ k
      ≤ ((2 * max |a| |b|) * max |dX ω| |dZ ω|) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) h1 k
    _ = (2 * max |a| |b|) ^ k * (max |dX ω| |dZ ω|) ^ k := mul_pow _ _ _
    _ ≤ (2 * max |a| |b|) ^ k * (|dX ω| ^ k + |dZ ω| ^ k) := by
        gcongr
        rcases le_total |dX ω| |dZ ω| with hle | hle
        · rw [max_eq_right hle]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left hle]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)

lemma corrProc_inc_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (t₀ h : ℝ≥0) :
    (∫ ω, (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ∂P) = 0 ∧
    (∫ ω, (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ 2 ∂P) = (h : ℝ) ∧
    (∫ ω, (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ 3 ∂P) = 0 ∧
    (∫ ω, (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ 4 ∂P) = 3 * (h : ℝ) ^ 2 := by
  set dX : Ω → ℝ := fun ω => X (t₀ + h) ω - X t₀ ω
  set dZ : Ω → ℝ := fun ω => Z (t₀ + h) ω - Z t₀ ω
  set a : ℝ := ρ
  set b : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
    simp only [a, b, Real.sq_sqrt hnonneg]; ring
  have hlX := hasLaw_sub_add hX t₀ h
  have hlZ := hasLaw_sub_add hZ t₀ h
  have hmX := hasLaw_moments hlX
  have hmZ := hasLaw_moments hlZ
  have hind : IndepFun dX dZ P := indepFun_inc_X_Z hXZ t₀ h
  have hprod : ∀ i j : ℕ, ∫ ω, dX ω ^ i * dZ ω ^ j ∂P =
      (∫ ω, dX ω ^ i ∂P) * (∫ ω, dZ ω ^ j ∂P) := by
    intro i j
    have hind' : IndepFun (fun ω => dX ω ^ i) (fun ω => dZ ω ^ j) P :=
      hind.comp (measurable_id.pow_const i) (measurable_id.pow_const j)
    have hm1 := (hasLaw_integrable_pow hlX i).aestronglyMeasurable
    have hm2 := (hasLaw_integrable_pow hlZ j).aestronglyMeasurable
    simpa [Pi.mul_apply] using hind'.integral_mul_eq_mul_integral hm1 hm2
  have hint_prod : ∀ i j : ℕ, Integrable (fun ω => dX ω ^ i * dZ ω ^ j) P := by
    intro i j
    have hind' : IndepFun (fun ω => dX ω ^ i) (fun ω => dZ ω ^ j) P :=
      hind.comp (measurable_id.pow_const i) (measurable_id.pow_const j)
    exact hind'.integrable_mul (hasLaw_integrable_pow hlX i) (hasLaw_integrable_pow hlZ j)
  have hdY : ∀ ω, corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω = a * dX ω + b * dZ ω := by
    intro ω; simp only [corrProc, dX, dZ, a, b]; ring
  have hiX1 : Integrable dX P := by simpa using hasLaw_integrable_pow hlX 1
  have hiZ1 : Integrable dZ P := by simpa using hasLaw_integrable_pow hlZ 1
  have hiX2 : Integrable (fun ω => dX ω ^ 2) P := hasLaw_integrable_pow hlX 2
  have hiZ2 : Integrable (fun ω => dZ ω ^ 2) P := hasLaw_integrable_pow hlZ 2
  have hiX3 : Integrable (fun ω => dX ω ^ 3) P := hasLaw_integrable_pow hlX 3
  have hiZ3 : Integrable (fun ω => dZ ω ^ 3) P := hasLaw_integrable_pow hlZ 3
  have hiX4 : Integrable (fun ω => dX ω ^ 4) P := hasLaw_integrable_pow hlX 4
  have hiZ4 : Integrable (fun ω => dZ ω ^ 4) P := hasLaw_integrable_pow hlZ 4
  have hX0 : ∫ ω, dX ω ∂P = 0 := hmX.1
  have hZ0 : ∫ ω, dZ ω ∂P = 0 := hmZ.1
  have hX2 : ∫ ω, dX ω ^ 2 ∂P = (h : ℝ) := hmX.2.1
  have hZ2 : ∫ ω, dZ ω ^ 2 ∂P = (h : ℝ) := hmZ.2.1
  have hX3 : ∫ ω, dX ω ^ 3 ∂P = 0 := hmX.2.2.1
  have hZ3 : ∫ ω, dZ ω ^ 3 ∂P = 0 := hmZ.2.2.1
  have hX4 : ∫ ω, dX ω ^ 4 ∂P = 3 * (h : ℝ) ^ 2 := hmX.2.2.2
  have hZ4 : ∫ ω, dZ ω ^ 4 ∂P = 3 * (h : ℝ) ^ 2 := hmZ.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexp : (fun ω => corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) =
        fun ω => a * dX ω + b * dZ ω := funext hdY
    rw [hexp, integral_add (hiX1.const_mul a) (hiZ1.const_mul b),
      integral_const_mul, integral_const_mul, hX0, hZ0]
    ring
  · have hexp : (fun ω => (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ 2) =
        fun ω => (a ^ 2 * dX ω ^ 2 + (2 * a * b) * (dX ω ^ 1 * dZ ω ^ 1)) + b ^ 2 * dZ ω ^ 2 := by
      ext ω; rw [hdY ω]; ring
    rw [hexp]
    have h12 : Integrable (fun ω => a ^ 2 * dX ω ^ 2 + (2 * a * b) * (dX ω ^ 1 * dZ ω ^ 1)) P :=
      (hiX2.const_mul _).add ((hint_prod 1 1).const_mul _)
    rw [integral_add h12 (hiZ2.const_mul _),
      integral_add (hiX2.const_mul _) ((hint_prod 1 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hprod 1 1]
    simp only [pow_one, hX0, hX2, hZ0, hZ2]
    nlinarith [hab]
  · have hexp : (fun ω => (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ 3) =
        fun ω => ((a ^ 3 * dX ω ^ 3 + (3 * a ^ 2 * b) * (dX ω ^ 2 * dZ ω ^ 1)) +
          (3 * a * b ^ 2) * (dX ω ^ 1 * dZ ω ^ 2)) + b ^ 3 * dZ ω ^ 3 := by
      ext ω; rw [hdY ω]; ring
    rw [hexp]
    have h1 : Integrable (fun ω => a ^ 3 * dX ω ^ 3 + (3 * a ^ 2 * b) * (dX ω ^ 2 * dZ ω ^ 1)) P :=
      (hiX3.const_mul _).add ((hint_prod 2 1).const_mul _)
    have h2 : Integrable (fun ω => (a ^ 3 * dX ω ^ 3 + (3 * a ^ 2 * b) * (dX ω ^ 2 * dZ ω ^ 1)) +
        (3 * a * b ^ 2) * (dX ω ^ 1 * dZ ω ^ 2)) P := h1.add ((hint_prod 1 2).const_mul _)
    rw [integral_add h2 (hiZ3.const_mul _),
      integral_add h1 ((hint_prod 1 2).const_mul _),
      integral_add (hiX3.const_mul _) ((hint_prod 2 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hprod 2 1, hprod 1 2]
    simp only [pow_one, hX0, hX2, hX3, hZ0, hZ2, hZ3]
    ring
  · have hexp : (fun ω => (corrProc X Z ρ (t₀ + h) ω - corrProc X Z ρ t₀ ω) ^ 4) =
        fun ω => (((a ^ 4 * dX ω ^ 4 + (4 * a ^ 3 * b) * (dX ω ^ 3 * dZ ω ^ 1)) +
          (6 * a ^ 2 * b ^ 2) * (dX ω ^ 2 * dZ ω ^ 2)) +
          (4 * a * b ^ 3) * (dX ω ^ 1 * dZ ω ^ 3)) + b ^ 4 * dZ ω ^ 4 := by
      ext ω; rw [hdY ω]; ring
    rw [hexp]
    have h1 : Integrable (fun ω => a ^ 4 * dX ω ^ 4 + (4 * a ^ 3 * b) * (dX ω ^ 3 * dZ ω ^ 1)) P :=
      (hiX4.const_mul _).add ((hint_prod 3 1).const_mul _)
    have h2 : Integrable (fun ω => (a ^ 4 * dX ω ^ 4 + (4 * a ^ 3 * b) * (dX ω ^ 3 * dZ ω ^ 1)) +
        (6 * a ^ 2 * b ^ 2) * (dX ω ^ 2 * dZ ω ^ 2)) P := h1.add ((hint_prod 2 2).const_mul _)
    have h3 : Integrable (fun ω => ((a ^ 4 * dX ω ^ 4 + (4 * a ^ 3 * b) * (dX ω ^ 3 * dZ ω ^ 1)) +
        (6 * a ^ 2 * b ^ 2) * (dX ω ^ 2 * dZ ω ^ 2)) +
        (4 * a * b ^ 3) * (dX ω ^ 1 * dZ ω ^ 3)) P := h2.add ((hint_prod 1 3).const_mul _)
    rw [integral_add h3 (hiZ4.const_mul _),
      integral_add h2 ((hint_prod 1 3).const_mul _),
      integral_add h1 ((hint_prod 2 2).const_mul _),
      integral_add (hiX4.const_mul _) ((hint_prod 3 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hprod 3 1, hprod 2 2, hprod 1 3]
    simp only [pow_one, hX0, hX2, hX3, hX4, hZ0, hZ2, hZ3, hZ4]
    have hab2 : (a ^ 2 + b ^ 2) ^ 2 = 1 := by rw [hab]; ring
    nlinarith [hab2]

/-! # Part 2: Hitting Times and Martingale Optional Stopping -/

/-! ## Section 1: 1D and 2D hitting times and pathwise properties -/

/-- One-dimensional first hitting time of `{-1, 1}` at positive time. -/
noncomputable def hitting1D {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧ |X t ω| = 1}

lemma hitting_eq_min {Ω : Type} (X Z : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (ω : Ω) :
    OMA.S_mo_91179.hitting X Z ρ ω =
      min (hitting1D X ω) (hitting1D (corrProc X Z ρ) ω) := by
  unfold OMA.S_mo_91179.hitting hitting1D corrProc
  have hset :
      {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧
        (|X t ω| = 1 ∨ |ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Z t ω| = 1)} =
      {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧ |X t ω| = 1} ∪
      {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧
        |ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Z t ω| = 1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht, rfl, h | h⟩
      · exact Or.inl ⟨t, ht, rfl, h⟩
      · exact Or.inr ⟨t, ht, rfl, h⟩
    · rintro (⟨t, ht, rfl, h⟩ | ⟨t, ht, rfl, h⟩)
      · exact ⟨t, ht, rfl, Or.inl h⟩
      · exact ⟨t, ht, rfl, Or.inr h⟩
  rw [hset, sInf_union]

lemma hitting_le_hitting1D {Ω : Type} (X Z : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (ω : Ω) :
    OMA.S_mo_91179.hitting X Z ρ ω ≤ hitting1D X ω := by
  rw [hitting_eq_min]; exact min_le_left _ _

lemma hitting_eq_hitting1D_of_abs_eq_one {Ω : Type} (X Z : ℝ≥0 → Ω → ℝ)
    {ρ : ℝ} (hρ : |ρ| = 1) (ω : Ω) :
    OMA.S_mo_91179.hitting X Z ρ ω = hitting1D X ω := by
  rw [hitting_eq_min]
  have hsq : 1 - ρ ^ 2 = 0 := by
    have : ρ ^ 2 = 1 := by rw [← sq_abs, hρ]; norm_num
    linarith
  have heq : hitting1D (corrProc X Z ρ) ω = hitting1D X ω := by
    unfold hitting1D corrProc
    congr 1; ext r
    simp [hsq, abs_mul, hρ]
  rw [heq, min_self]

/-- Pathwise 1D hitting time for a single continuous path `f : ℝ≥0 → ℝ`. -/
noncomputable def pathHit (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧ |f t| = 1}

lemma hitting1D_eq_pathHit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    hitting1D X ω = pathHit (fun t => X t ω) := rfl

lemma pathHit_pos {f : ℝ≥0 → ℝ} (hcont : Continuous f) (h0 : f 0 = 0) :
    0 < pathHit f := by
  have hca : Continuous (fun t : ℝ≥0 => |f t|) := continuous_abs.comp hcont
  have hlt : |f 0| < 1 := by simp [h0]
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ≥0), |f t| < 1 :=
    hca.continuousAt.eventually (Iio_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨δ, hδ, hball⟩
  set d : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hd_pos : (0 : ℝ≥0∞) < (d : ℝ≥0∞) := by
    exact_mod_cast (show (0 : ℝ≥0) < d by exact_mod_cast (half_pos hδ))
  refine lt_of_lt_of_le hd_pos (le_sInf ?_)
  rintro r ⟨t, _, rfl, ht1⟩
  by_contra hlt_t
  have htd : t < d := by exact_mod_cast (not_le.mp hlt_t)
  have hdist : dist t 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
    have h1 : (t : ℝ) < δ / 2 := by exact_mod_cast htd
    rw [abs_of_nonneg t.coe_nonneg]
    linarith
  have := hball hdist
  linarith

lemma pathHit_abs_eq_one_of_lt_top {f : ℝ≥0 → ℝ} (hcont : Continuous f) (h0 : f 0 = 0)
    (hlt : pathHit f < ⊤) :
    |(f (pathHit f).toNNReal)| = 1 := by
  set t₀ : ℝ≥0 := (pathHit f).toNNReal
  have ht₀_eq : (t₀ : ℝ≥0∞) = pathHit f := ENNReal.coe_toNNReal hlt.ne
  have hca : Continuous (fun t : ℝ≥0 => |f t|) := continuous_abs.comp hcont
  have hex : ∀ n : ℕ, ∃ t : ℝ≥0, t₀ ≤ t ∧ (t : ℝ) ≤ (t₀ : ℝ) + 1 / ((n : ℝ) + 1) ∧ |f t| = 1 := by
    intro n
    set ε : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
    have hε_pos : (0 : ℝ≥0) < ε := by
      rw [← NNReal.coe_lt_coe]; exact show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity
    have hlt_add : pathHit f < ((t₀ + ε : ℝ≥0) : ℝ≥0∞) := by
      rw [← ht₀_eq]
      exact_mod_cast lt_add_of_pos_right t₀ hε_pos
    rcases sInf_lt_iff.mp hlt_add with ⟨r, ⟨t, _, rfl, ht1⟩, hrt⟩
    have hle1 : t₀ ≤ t := by
      have : pathHit f ≤ (t : ℝ≥0∞) := sInf_le ⟨t, by
        by_contra hle0
        have ht0 : t = 0 := le_antisymm (not_lt.mp hle0) zero_le
        subst ht0; simp [h0] at ht1, rfl, ht1⟩
      rw [← ht₀_eq] at this
      exact_mod_cast this
    have hle2 : t ≤ t₀ + ε := le_of_lt (by exact_mod_cast hrt)
    have hle2R : (t : ℝ) ≤ (t₀ : ℝ) + (ε : ℝ) := by exact_mod_cast hle2
    exact ⟨t, hle1, hle2R, ht1⟩
  choose u hu_ge hu_le hu_one using hex
  have hu_tend : Tendsto u atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu_ge n))]
    have h1 : (u n : ℝ) - (t₀ : ℝ) ≤ 1 / ((n : ℝ) + 1) := by linarith [hu_le n]
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have : 1 / ε < (n : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at this
    linarith
  have hlim : Tendsto (fun n => |f (u n)|) atTop (𝓝 |f t₀|) :=
    (hca.tendsto t₀).comp hu_tend
  have hconst : Tendsto (fun n => |f (u n)|) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [hu_one]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

lemma pathHit_abs_lt_one_of_lt {f : ℝ≥0 → ℝ} (hcont : Continuous f) (h0 : f 0 = 0)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < pathHit f) :
    |f s| < 1 := by
  by_contra hge
  push Not at hge
  let g : ℝ → ℝ := fun x => |f x.toNNReal|
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (s : ℝ)) :=
    (continuous_abs.comp (hcont.comp continuous_real_toNNReal)).continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (g 0) (g (s : ℝ)) := by
    simp only [g, Real.toNNReal_zero, h0, abs_zero, Real.toNNReal_coe]
    exact ⟨by norm_num, hge⟩
  rcases intermediate_value_Icc s.coe_nonneg hg_cont hmem with ⟨x, hxIcc, hgx⟩
  set u : ℝ≥0 := x.toNNReal
  have hu_eq : (u : ℝ) = x := Real.coe_toNNReal x hxIcc.1
  have hu_le : u ≤ s := by exact_mod_cast (hu_eq.symm ▸ hxIcc.2)
  have hu_abs : |f u| = 1 := hgx
  have hu_pos : 0 < u := by
    by_contra hle0
    have hu0 : u = 0 := le_antisymm (not_lt.mp hle0) zero_le
    rw [hu0] at hu_abs; simp [h0] at hu_abs
  have hle_hit : pathHit f ≤ (u : ℝ≥0∞) := sInf_le ⟨u, hu_pos, rfl, hu_abs⟩
  have hle_s : pathHit f ≤ (s : ℝ≥0∞) := le_trans hle_hit (by exact_mod_cast hu_le)
  exact not_lt_of_ge hle_s hs

lemma pathHit_abs_le_one_of_le {f : ℝ≥0 → ℝ} (hcont : Continuous f) (h0 : f 0 = 0)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ pathHit f) :
    |f s| ≤ 1 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact le_of_lt (pathHit_abs_lt_one_of_lt hcont h0 hlt)
  · have hlt_top : pathHit f < ⊤ := by rw [← heq]; exact ENNReal.coe_lt_top
    have h1 := pathHit_abs_eq_one_of_lt_top hcont h0 hlt_top
    have hs_eq : (pathHit f).toNNReal = s := by rw [← heq]; simp
    rw [hs_eq] at h1
    exact le_of_eq h1

/-! ## Section 2: Countable rational characterization and measurability -/

/-- Measurable event on `ℚ≥0 → ℝ` characterizing `pathHit f ≤ t` via `pastIdx t`. -/
def hitSet1D : Set (ℚ≥0 → ℝ) :=
  ⋂ m : ℕ, ⋃ q : ℚ≥0, {g : ℚ≥0 → ℝ | 1 - 1 / ((m : ℝ) + 1) < |g q|}

lemma measurableSet_hitSet1D : MeasurableSet hitSet1D := by
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
  exact isOpen_Ioi.measurableSet.preimage (continuous_abs.measurable.comp (measurable_pi_apply q))

/-- Measurable event on `(ℚ≥0 → ℝ) × (ℚ≥0 → ℝ)` characterizing `hitting X Z ρ ≤ t`. -/
def hitSet2D (ρ : ℝ) : Set ((ℚ≥0 → ℝ) × (ℚ≥0 → ℝ)) :=
  {p | p.1 ∈ hitSet1D ∨ (fun q => ρ * p.1 q + Real.sqrt (1 - ρ ^ 2) * p.2 q) ∈ hitSet1D}

lemma measurableSet_hitSet2D (ρ : ℝ) : MeasurableSet (hitSet2D ρ) := by
  have h1 : MeasurableSet {p : (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) | p.1 ∈ hitSet1D} :=
    measurableSet_hitSet1D.preimage measurable_fst
  have hmap : Measurable (fun p : (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) =>
      fun q : ℚ≥0 => ρ * p.1 q + Real.sqrt (1 - ρ ^ 2) * p.2 q) :=
    measurable_pi_lambda _ fun q =>
      (measurable_const.mul ((measurable_pi_apply q).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply q).comp measurable_snd))
  have h2 : MeasurableSet {p : (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) |
      (fun q => ρ * p.1 q + Real.sqrt (1 - ρ ^ 2) * p.2 q) ∈ hitSet1D} :=
    measurableSet_hitSet1D.preimage hmap
  exact h1.union h2

lemma pathHit_le_iff_mem_hitSet1D {f : ℝ≥0 → ℝ} (hcont : Continuous f) (h0 : f 0 = 0)
    (t : ℝ≥0) :
    pathHit f ≤ (t : ℝ≥0∞) ↔ (fun q : ℚ≥0 => f (pastIdx t q)) ∈ hitSet1D := by
  have hca : Continuous (fun u : ℝ≥0 => |f u|) := continuous_abs.comp hcont
  constructor
  · intro hle
    have hlt_top : pathHit f < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
    set s : ℝ≥0 := (pathHit f).toNNReal
    have hs_eq : (s : ℝ≥0∞) = pathHit f := ENNReal.coe_toNNReal hlt_top.ne
    have hs_le : s ≤ t := by exact_mod_cast (hs_eq.symm ▸ hle)
    have hs_abs : |f s| = 1 := pathHit_abs_eq_one_of_lt_top hcont h0 hlt_top
    simp only [hitSet1D, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    intro m
    have hlt1 : 1 - 1 / ((m : ℝ) + 1) < |f s| := by
      rw [hs_abs]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    rcases lt_or_eq_of_le hs_le with hst | rfl
    · have hnhds : ∀ᶠ u in 𝓝 s, 1 - 1 / ((m : ℝ) + 1) < |f u| :=
        hca.continuousAt.eventually (Ioi_mem_nhds hlt1)
      rw [Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨δ, hδ, hball⟩
      have hlt_real : (s : ℝ) < min (t : ℝ) ((s : ℝ) + δ) :=
        lt_min (by exact_mod_cast hst) (by linarith)
      rcases exists_rat_btwn hlt_real with ⟨r, hr1, hr2⟩
      have hr_nonneg : (0 : ℚ) ≤ r := by
        exact_mod_cast le_trans s.coe_nonneg (le_of_lt hr1)
      set q : ℚ≥0 := ⟨r, hr_nonneg⟩
      have hq_coe : ((q : ℝ≥0) : ℝ) = (r : ℝ) := rfl
      have hq_le : (q : ℝ≥0) ≤ t := by
        exact_mod_cast le_of_lt (lt_of_lt_of_le hr2 (min_le_left _ _))
      have hidx : pastIdx t q = (q : ℝ≥0) := min_eq_left hq_le
      refine ⟨q, ?_⟩
      rw [hidx]
      apply hball
      rw [NNReal.dist_eq, hq_coe, abs_of_pos (sub_pos.mpr hr1)]
      linarith [lt_of_lt_of_le hr2 (min_le_right _ _)]
    · refine ⟨(⌈(s : ℝ)⌉₊ : ℚ≥0), ?_⟩
      have hceil : s ≤ ((⌈(s : ℝ)⌉₊ : ℚ≥0) : ℝ≥0) := by
        exact_mod_cast Nat.le_ceil (s : ℝ)
      rw [show pastIdx s (⌈(s : ℝ)⌉₊ : ℚ≥0) = s from min_eq_right hceil]
      exact hlt1
  · intro hmem
    simp only [hitSet1D, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    choose q hq using hmem
    set u : ℕ → ℝ≥0 := fun m => pastIdx t (q m)
    have hu_mem : ∀ m, u m ∈ Set.Icc (0 : ℝ≥0) t := fun m => ⟨zero_le, pastIdx_le t (q m)⟩
    rcases isCompact_Icc.tendsto_subseq hu_mem with ⟨s, hsIcc, φ, hφ_mono, hφ_tend⟩
    have hlim : Tendsto (fun k => |f (u (φ k))|) atTop (𝓝 |f s|) :=
      (hca.tendsto s).comp hφ_tend
    have hlow : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub hdiv
    have hs_ge1 : 1 ≤ |f s| :=
      le_of_tendsto_of_tendsto hlow hlim (Eventually.of_forall fun k => le_of_lt (hq (φ k)))
    let g : ℝ → ℝ := fun x => |f x.toNNReal|
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (s : ℝ)) :=
      (continuous_abs.comp (hcont.comp continuous_real_toNNReal)).continuousOn
    have h1mem : (1 : ℝ) ∈ Set.Icc (g 0) (g (s : ℝ)) := by
      simp only [g, Real.toNNReal_zero, h0, abs_zero, Real.toNNReal_coe]
      exact ⟨by norm_num, hs_ge1⟩
    rcases intermediate_value_Icc s.coe_nonneg hg_cont h1mem with ⟨x, hxIcc, hgx⟩
    set v : ℝ≥0 := x.toNNReal
    have hv_eq : (v : ℝ) = x := Real.coe_toNNReal x hxIcc.1
    have hv_le : v ≤ t := le_trans (by exact_mod_cast (hv_eq.symm ▸ hxIcc.2)) hsIcc.2
    have hv_abs : |f v| = 1 := hgx
    have hv_pos : 0 < v := by
      by_contra hle0
      have hv0 : v = 0 := le_antisymm (not_lt.mp hle0) zero_le
      rw [hv0] at hv_abs; simp [h0] at hv_abs
    exact le_trans (sInf_le ⟨v, hv_pos, rfl, hv_abs⟩) (by exact_mod_cast hv_le)

lemma hitting_le_iff_mem_hitSet2D {Ω : Type} {X Z : ℝ≥0 → Ω → ℝ} {ρ : ℝ} {ω : Ω}
    (hcX : Continuous fun t => X t ω) (h0X : X 0 ω = 0)
    (hcZ : Continuous fun t => Z t ω) (h0Z : Z 0 ω = 0) (t : ℝ≥0) :
    OMA.S_mo_91179.hitting X Z ρ ω ≤ (t : ℝ≥0∞) ↔ pastPair X Z t ω ∈ hitSet2D ρ := by
  have hcY : Continuous fun s => corrProc X Z ρ s ω :=
    (continuous_const.mul hcX).add (continuous_const.mul hcZ)
  have h0Y : corrProc X Z ρ 0 ω = 0 := by simp [corrProc, h0X, h0Z]
  rw [hitting_eq_min, min_le_iff, hitting1D_eq_pathHit, hitting1D_eq_pathHit,
    pathHit_le_iff_mem_hitSet1D hcX h0X t, pathHit_le_iff_mem_hitSet1D hcY h0Y t]
  rfl

lemma aemeasurable_hitting1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    AEMeasurable (hitting1D X) P := by
  let approx : Ω → ℝ≥0∞ := fun ω =>
    ⨅ q : ℚ≥0, if pastOne X (q : ℝ≥0) ω ∈ hitSet1D then ((q : ℝ≥0) : ℝ≥0∞) else ⊤
  have hmeas : AEMeasurable approx P := by
    refine AEMeasurable.iInf fun q => ?_
    have hf : Measurable (fun g : ℚ≥0 → ℝ => if g ∈ hitSet1D then ((q : ℝ≥0) : ℝ≥0∞) else ⊤) :=
      Measurable.ite measurableSet_hitSet1D measurable_const measurable_const
    exact hf.comp_aemeasurable (aemeasurable_pastOne hX.toIsPreBrownianReal q)
  refine hmeas.congr ?_
  filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
  change (⨅ q : ℚ≥0, if pastOne X (q : ℝ≥0) ω ∈ hitSet1D then ((q : ℝ≥0) : ℝ≥0∞) else ⊤) =
    hitting1D X ω
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact le_top
    · lift r to ℝ≥0 using hr_top
      have hlt_top : hitting1D X ω < ⊤ := lt_of_lt_of_le hr le_top
      set t := (hitting1D X ω).toNNReal
      have ht_lt : (t : ℝ) < (r : ℝ) := by
        have : (t : ℝ≥0∞) < (r : ℝ≥0∞) := by rwa [ENNReal.coe_toNNReal hlt_top.ne]
        exact_mod_cast this
      rcases exists_rat_btwn ht_lt with ⟨q₀, hq1, hq2⟩
      have hq_nn : (0 : ℚ) ≤ q₀ := by exact_mod_cast le_trans t.coe_nonneg (le_of_lt hq1)
      set q : ℚ≥0 := ⟨q₀, hq_nn⟩
      have hle : hitting1D X ω ≤ ((q : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hlt_top.ne]
        exact_mod_cast (show (t : ℝ) ≤ (q : ℝ) from le_of_lt hq1)
      have hmem : pastOne X (q : ℝ≥0) ω ∈ hitSet1D :=
        (pathHit_le_iff_mem_hitSet1D hc h0 q).mp hle
      refine le_trans (iInf_le _ q) ?_
      rw [if_pos hmem]
      exact_mod_cast (show (q : ℝ) ≤ (r : ℝ) from le_of_lt hq2)
  · refine le_iInf fun q => ?_
    split_ifs with hmem
    · exact (pathHit_le_iff_mem_hitSet1D hc h0 q).mpr hmem
    · exact le_top

lemma aemeasurable_hitting {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P) (ρ : ℝ) :
    AEMeasurable (OMA.S_mo_91179.hitting X Z ρ) P := by
  let approx : Ω → ℝ≥0∞ := fun ω =>
    ⨅ q : ℚ≥0, if pastPair X Z (q : ℝ≥0) ω ∈ hitSet2D ρ then ((q : ℝ≥0) : ℝ≥0∞) else ⊤
  have hmeas : AEMeasurable approx P := by
    refine AEMeasurable.iInf fun q => ?_
    have hf : Measurable (fun p : (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) =>
        if p ∈ hitSet2D ρ then ((q : ℝ≥0) : ℝ≥0∞) else ⊤) :=
      Measurable.ite (measurableSet_hitSet2D ρ) measurable_const measurable_const
    exact hf.comp_aemeasurable
      (aemeasurable_pastPair hX.toIsPreBrownianReal hZ.toIsPreBrownianReal q)
  refine hmeas.congr ?_
  filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hZ.cont, hZ.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcX h0X hcZ h0Z
  change (⨅ q : ℚ≥0, if pastPair X Z (q : ℝ≥0) ω ∈ hitSet2D ρ then ((q : ℝ≥0) : ℝ≥0∞) else ⊤) =
    OMA.S_mo_91179.hitting X Z ρ ω
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact le_top
    · lift r to ℝ≥0 using hr_top
      have hlt_top : OMA.S_mo_91179.hitting X Z ρ ω < ⊤ := lt_of_lt_of_le hr le_top
      set t := (OMA.S_mo_91179.hitting X Z ρ ω).toNNReal
      have ht_lt : (t : ℝ) < (r : ℝ) := by
        have : (t : ℝ≥0∞) < (r : ℝ≥0∞) := by rwa [ENNReal.coe_toNNReal hlt_top.ne]
        exact_mod_cast this
      rcases exists_rat_btwn ht_lt with ⟨q₀, hq1, hq2⟩
      have hq_nn : (0 : ℚ) ≤ q₀ := by exact_mod_cast le_trans t.coe_nonneg (le_of_lt hq1)
      set q : ℚ≥0 := ⟨q₀, hq_nn⟩
      have hle : OMA.S_mo_91179.hitting X Z ρ ω ≤ ((q : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hlt_top.ne]
        exact_mod_cast (show (t : ℝ) ≤ (q : ℝ) from le_of_lt hq1)
      have hmem : pastPair X Z (q : ℝ≥0) ω ∈ hitSet2D ρ :=
        (hitting_le_iff_mem_hitSet2D hcX h0X hcZ h0Z q).mp hle
      refine le_trans (iInf_le _ q) ?_
      rw [if_pos hmem]
      exact_mod_cast (show (q : ℝ) ≤ (r : ℝ) from le_of_lt hq2)
  · refine le_iInf fun q => ?_
    split_ifs with hmem
    · exact (hitting_le_iff_mem_hitSet2D hcX h0X hcZ h0Z q).mpr hmem
    · exact le_top

lemma measure_hitting_zero_gt_eq_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) (t : ℝ≥0) :
    P {ω | (t : ℝ≥0∞) < OMA.S_mo_91179.hitting X Z 0 ω} =
      P {ω | (t : ℝ≥0∞) < hitting1D X ω} * P {ω | (t : ℝ≥0∞) < hitting1D Z ω} := by
  have hind : IndepFun (pastOne X t) (pastOne Z t) P :=
    hXZ.comp (measurable_pi_lambda _ fun q => measurable_pi_apply (pastIdx t q))
      (measurable_pi_lambda _ fun q => measurable_pi_apply (pastIdx t q))
  have hSX : {ω | (t : ℝ≥0∞) < hitting1D X ω} =ᵐ[P] pastOne X t ⁻¹' hitSet1Dᶜ := by
    filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
    change ((t : ℝ≥0∞) < hitting1D X ω) = (pastOne X t ω ∉ hitSet1D)
    rw [← not_le]
    exact propext (pathHit_le_iff_mem_hitSet1D hc h0 t).not
  have hSZ : {ω | (t : ℝ≥0∞) < hitting1D Z ω} =ᵐ[P] pastOne Z t ⁻¹' hitSet1Dᶜ := by
    filter_upwards [hZ.cont, hZ.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
    change ((t : ℝ≥0∞) < hitting1D Z ω) = (pastOne Z t ω ∉ hitSet1D)
    rw [← not_le]
    exact propext (pathHit_le_iff_mem_hitSet1D hc h0 t).not
  have hS0 : {ω | (t : ℝ≥0∞) < OMA.S_mo_91179.hitting X Z 0 ω} =
      {ω | (t : ℝ≥0∞) < hitting1D X ω} ∩ {ω | (t : ℝ≥0∞) < hitting1D Z ω} := by
    ext ω
    have hZ0 : corrProc X Z 0 = Z := by ext s ω'; simp [corrProc]
    change (t : ℝ≥0∞) < OMA.S_mo_91179.hitting X Z 0 ω ↔ _
    rw [hitting_eq_min, hZ0]
    simp
  rw [hS0, measure_congr (hSX.inter hSZ), measure_congr hSX, measure_congr hSZ]
  exact hind.measure_inter_preimage_eq_mul _ _ measurableSet_hitSet1D.compl
    measurableSet_hitSet1D.compl

/-! ## Section 3: Discrete-grid stopping, telescoping, and optional stopping -/

/-- Number of grid steps `k < N` strictly before `τ`, i.e., `σ ∈ {0, ..., N}` with
`k < σ ↔ (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ`. -/
noncomputable def gridStop (N : ℕ) (h : ℝ≥0) (τ : ℝ≥0∞) : ℕ :=
  ((Finset.range N).filter (fun k : ℕ => (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ)).card

lemma gridStop_le (N : ℕ) (h : ℝ≥0) (τ : ℝ≥0∞) : gridStop N h τ ≤ N :=
  le_trans (Finset.card_filter_le _ _) (by simp)

lemma lt_gridStop_iff (N : ℕ) (h : ℝ≥0) (τ : ℝ≥0∞) {k : ℕ} (hk : k < N) :
    k < gridStop N h τ ↔ (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ := by
  have hmono : ∀ a b : ℕ, a ≤ b → (((b : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ →
      (((a : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ := by
    intro a b hab hb
    refine lt_of_le_of_lt ?_ hb
    exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) zero_le)
  set S := (Finset.range N).filter (fun j : ℕ => (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ)
  have hS_eq : S = Finset.range S.card := by
    have hdown : ∀ a b : ℕ, b ∈ S → a < b → a ∈ S := by
      intro a b hb hab
      rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
      exact ⟨lt_trans hab hb.1, hmono a b (le_of_lt hab) hb.2⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_range]
      have hsub : Finset.range (x + 1) ⊆ S := by
        intro y hy
        rw [Finset.mem_range] at hy
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
        · exact hdown y x hx hlt
        · exact hx
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
    · simp
  have hmem : k ∈ S ↔ k < S.card := by
    conv_lhs => rw [hS_eq]
    rw [Finset.mem_range]
  change k < S.card ↔ (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ
  rw [← hmem, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

lemma gridStop_bounds (N : ℕ) (h : ℝ≥0) (τ : ℝ≥0∞) :
    min τ (((N : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) ≤ (((gridStop N h τ : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) ∧
    (((gridStop N h τ : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) ≤
      min τ (((N : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) + (h : ℝ≥0∞) := by
  set m := gridStop N h τ
  have hmN : m ≤ N := gridStop_le N h τ
  constructor
  · rcases eq_or_lt_of_le hmN with hm_eq | hm_lt
    · rw [hm_eq]; exact min_le_right _ _
    · have hnot : ¬ (((m : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ := by
        intro hlt
        have := (lt_gridStop_iff N h τ hm_lt).mpr hlt
        exact lt_irrefl m this
      exact le_trans (min_le_left _ _) (not_lt.mp hnot)
  · rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0]; simp
    · have hm1_lt : m - 1 < N := by omega
      have hprev : ((((m - 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ :=
        (lt_gridStop_iff N h τ hm1_lt).mp (by omega)
      have hadd : (((m : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) =
          ((((m - 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) + (h : ℝ≥0∞) := by
        have : (m : ℝ≥0) * h = ((m - 1 : ℕ) : ℝ≥0) * h + h := by
          have hm' : (m : ℝ≥0) = ((m - 1 : ℕ) : ℝ≥0) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm_pos).symm
          rw [hm', add_mul, one_mul]
        rw [this, ENNReal.coe_add]
      have hle_N : (((m : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) ≤ (((N : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmN) zero_le)
      have hle_τ : (((m : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) ≤ τ + (h : ℝ≥0∞) := by
        rw [hadd]; exact add_le_add (le_of_lt hprev) le_rfl
      rcases le_total τ (((N : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) with hle | hle
      · rw [min_eq_left hle]; exact hle_τ
      · rw [min_eq_right hle]; exact le_trans hle_N le_self_add

lemma telescope_gridStop (N : ℕ) (h : ℝ≥0) (τ : ℝ≥0∞) (M : ℕ → ℝ) :
    M (gridStop N h τ) - M 0 =
      ∑ k ∈ Finset.range N,
        if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ then M (k + 1) - M k else 0 := by
  set m := gridStop N h τ
  have hmN : m ≤ N := gridStop_le N h τ
  have hcond : ∀ k ∈ Finset.range N,
      (if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ then M (k + 1) - M k else 0) =
      (if k < m then M (k + 1) - M k else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hlt : k < m
    · rw [if_pos ((lt_gridStop_iff N h τ hk).mp hlt), if_pos hlt]
    · rw [if_neg (fun h' => hlt ((lt_gridStop_iff N h τ hk).mpr h')), if_neg hlt]
  rw [Finset.sum_congr rfl hcond]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range N).filter (fun k => k < m) = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hmN, h⟩⟩
  rw [hfilt]
  exact (Finset.sum_range_sub M m).symm

/-! ## Section 4: Martingale identities on dyadic/uniform grids -/

/-- Integrable helper for `H ∘ past` when `past` is `AEMeasurable`. -/
lemma integrable_indicator_comp_past {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {past : Ω → α} (hpast : AEMeasurable past P)
    {S : Set α} (hS : MeasurableSet S)
    {g : α → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (g ∘ past) P) :
    Integrable ((S.indicator g) ∘ past) P := by
  refine hg_int.norm.mono' ((hg_meas.indicator hS).comp_aemeasurable hpast).aestronglyMeasurable ?_
  filter_upwards with ω
  simp only [Function.comp_apply]
  by_cases h : past ω ∈ S
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma integral_ind_mul_inc_eq_zero' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {past : Ω → α} (hpast : AEMeasurable past P)
    {S : Set α} (hS : MeasurableSet S)
    {E : Set Ω} (hE : E =ᵐ[P] past ⁻¹' S)
    {g : α → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (g ∘ past) P)
    {A : Ω → ℝ} (hA_ind : IndepFun A past P) (hA_int : Integrable A P)
    (hA_zero : ∫ ω, A ω ∂P = 0) :
    Integrable (E.indicator (fun ω => g (past ω) * A ω)) P ∧
    ∫ ω, E.indicator (fun ω => g (past ω) * A ω) ω ∂P = 0 := by
  let H : α → ℝ := S.indicator g
  have hH_meas : Measurable H := hg_meas.indicator hS
  have hH_int : Integrable (H ∘ past) P := integrable_indicator_comp_past hpast hS hg_meas hg_int
  have hind : IndepFun (H ∘ past) A P := (hA_ind.symm).comp hH_meas measurable_id
  have hmul_int : Integrable (fun ω => H (past ω) * A ω) P :=
    hind.integrable_mul hH_int hA_int
  have heq : E.indicator (fun ω => g (past ω) * A ω) =ᵐ[P]
      (fun ω => H (past ω) * A ω) := by
    filter_upwards [hE] with ω hω
    have hiff : ω ∈ E ↔ past ω ∈ S := by
      change E ω ↔ (past ⁻¹' S) ω
      rw [hω]
    by_cases h1 : ω ∈ E
    · have h2 : past ω ∈ S := hiff.mp h1
      simp [H, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : past ω ∉ S := fun h => h1 (hiff.mpr h)
      simp [H, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  constructor
  · exact hmul_int.congr heq.symm
  · rw [integral_congr_ae heq]
    have hmul := hind.integral_mul_eq_mul_integral hH_int.aestronglyMeasurable hA_int.aestronglyMeasurable
    change ∫ ω, ((H ∘ past) * A) ω ∂P = 0
    rw [hmul, hA_zero, mul_zero]

/-- Coordinates extracting `Y(t₀)` from `pastPair X Z t₀`. -/
noncomputable def evalCorrPast (ρ : ℝ) (t₀ : ℝ≥0) (p : (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ)) : ℝ :=
  ρ * p.1 (⌈(t₀ : ℝ)⌉₊ : ℚ≥0) + Real.sqrt (1 - ρ ^ 2) * p.2 (⌈(t₀ : ℝ)⌉₊ : ℚ≥0)

lemma measurable_evalCorrPast (ρ : ℝ) (t₀ : ℝ≥0) : Measurable (evalCorrPast ρ t₀) :=
  (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))

lemma evalCorrPast_comp_pastPair {Ω : Type*} (X Z : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t₀ : ℝ≥0) :
    evalCorrPast ρ t₀ ∘ pastPair X Z t₀ = corrProc X Z ρ t₀ := by
  ext ω
  simp only [Function.comp_apply, evalCorrPast, pastPair, corrProc, pastIdx]
  have hle : t₀ ≤ ((⌈(t₀ : ℝ)⌉₊ : ℚ≥0) : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t₀ : ℝ)
  rw [min_eq_right hle]

lemma corrProc_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (ρ : ℝ) (t : ℝ≥0) (k : ℕ) :
    Integrable (fun ω => corrProc X Z ρ t ω ^ k) P := by
  have h0X := hX.eval_zero_ae_eq_zero
  have h0Z := hZ.eval_zero_ae_eq_zero
  have hinc := corrProc_inc_integrable_pow hX hZ ρ 0 t k
  refine hinc.congr ?_
  filter_upwards [h0X, h0Z] with ω hx hz
  simp [corrProc, hx, hz]

/-- Quadratic and quartic optional stopping identities for `Y_t = corrProc X Z ρ t`
at any hitting time `τ` whose `{t < τ}` agrees a.e. with `(pastPair X Z t)⁻¹' S`. -/
lemma gridStop_sq_and_fourth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {τ : Ω → ℝ≥0∞} {S : Set ((ℚ≥0 → ℝ) × (ℚ≥0 → ℝ))} (hS : MeasurableSet S)
    (hτ : ∀ t : ℝ≥0, {ω | (t : ℝ≥0∞) < τ ω} =ᵐ[P] pastPair X Z t ⁻¹' S)
    (N : ℕ) (h : ℝ≥0) :
    let Y := corrProc X Z ρ
    let σ := fun ω => gridStop N h (τ ω)
    Integrable (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 2) P ∧
    Integrable (fun ω => ((σ ω : ℝ≥0) * h : ℝ)) P ∧
    Integrable (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 4) P ∧
    (∫ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 2 ∂P) = ∫ ω, ((σ ω : ℝ≥0) * h : ℝ) ∂P ∧
    (∫ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 4 ∂P) ≤ 6 * ((N : ℝ) * (h : ℝ)) ^ 2 := by
  intro Y σ
  have hpX := hX.toIsPreBrownianReal
  have hpZ := hZ.toIsPreBrownianReal
  -- Step 1: Quadratic martingale `M2 k ω = Y (k * h) ω ^ 2 - k * h`
  let M2 : ℕ → Ω → ℝ := fun k ω => Y ((k : ℝ≥0) * h) ω ^ 2 - ((k : ℝ) * (h : ℝ))
  have hM2_step : ∀ k : ℕ,
      Integrable (fun ω => if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0) P ∧
      ∫ ω, (if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0) ∂P = 0 := by
    intro k
    set t₀ : ℝ≥0 := (k : ℝ≥0) * h
    have ht1 : ((k + 1 : ℕ) : ℝ≥0) * h = t₀ + h := by push_cast; ring
    set Δ : Ω → ℝ := fun ω => Y (t₀ + h) ω - Y t₀ ω
    have hΔ_ind : IndepFun Δ (pastPair X Z t₀) P := corrProc_inc_indep_pastPair hpX hpZ hXZ ρ t₀ h
    have hΔ_mom := corrProc_inc_moments hpX hpZ hXZ hρ t₀ h
    have hpast := aemeasurable_pastPair hpX hpZ t₀
    have hE := hτ t₀
    have hterm1 := integral_ind_mul_inc_eq_zero' hpast hS hE
      (g := fun p => 2 * evalCorrPast ρ t₀ p)
      (measurable_const.mul (measurable_evalCorrPast ρ t₀))
      (by
        have heq : (fun p => 2 * evalCorrPast ρ t₀ p) ∘ pastPair X Z t₀ = fun ω => 2 * Y t₀ ω := by
          ext ω; simp only [Function.comp_apply]
          have := congrFun (evalCorrPast_comp_pastPair X Z ρ t₀) ω
          simp only [Function.comp_apply] at this; rw [this]
        rw [heq]
        simpa using (corrProc_integrable_pow hpX hpZ ρ t₀ 1).const_mul 2)
      hΔ_ind
      (by simpa using corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 1)
      hΔ_mom.1
    have hterm2 := integral_ind_mul_inc_eq_zero' hpast hS hE
      (g := fun _ => (1 : ℝ)) measurable_const (integrable_const 1)
      (A := fun ω => Δ ω ^ 2 - (h : ℝ))
      (hΔ_ind.comp ((measurable_id.pow_const 2).sub measurable_const) measurable_id)
      ((corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2).sub (integrable_const _))
      (by
        rw [integral_sub (corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2) (integrable_const _),
          hΔ_mom.2.1]
        simp)
    have halg : (fun ω => if (t₀ : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0) =
        fun ω =>
          ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω => (2 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω)) * Δ ω) ω) +
          ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω => 1 * (Δ ω ^ 2 - (h : ℝ))) ω) := by
      ext ω
      have hev : evalCorrPast ρ t₀ (pastPair X Z t₀ ω) = Y t₀ ω :=
        congrFun (evalCorrPast_comp_pastPair X Z ρ t₀) ω
      by_cases hc : (t₀ : ℝ≥0∞) < τ ω
      · have hmem : ω ∈ {ω | (t₀ : ℝ≥0∞) < τ ω} := hc
        rw [if_pos hc, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        simp only [M2, ht1, hev, Δ]
        change (Y (t₀ + h) ω) ^ 2 - ((k + 1 : ℕ) : ℝ) * (h : ℝ) - (Y t₀ ω ^ 2 - (k : ℝ) * (h : ℝ)) =
          2 * Y t₀ ω * (Y (t₀ + h) ω - Y t₀ ω) + 1 * ((Y (t₀ + h) ω - Y t₀ ω) ^ 2 - (h : ℝ))
        push_cast; ring
      · have hmem : ω ∉ {ω | (t₀ : ℝ≥0∞) < τ ω} := hc
        rw [if_neg hc, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, add_zero]
    change Integrable (fun ω => if (t₀ : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0) P ∧
      ∫ ω, (if (t₀ : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0) ∂P = 0
    rw [halg]
    exact ⟨hterm1.1.add hterm2.1, by rw [integral_add hterm1.1 hterm2.1, hterm1.2, hterm2.2, add_zero]⟩
  have hM2_int : Integrable (fun ω => M2 (σ ω) ω - M2 0 ω) P := by
    have htel : (fun ω => M2 (σ ω) ω - M2 0 ω) =
        fun ω => ∑ k ∈ Finset.range N,
          if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0 := by
      ext ω; exact telescope_gridStop N h (τ ω) (fun k => M2 k ω)
    rw [htel]
    exact integrable_finsetSum _ fun k _ => (hM2_step k).1
  have hM2_zero : ∫ ω, (M2 (σ ω) ω - M2 0 ω) ∂P = 0 := by
    have htel : (fun ω => M2 (σ ω) ω - M2 0 ω) =
        fun ω => ∑ k ∈ Finset.range N,
          if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M2 (k + 1) ω - M2 k ω else 0 := by
      ext ω; exact telescope_gridStop N h (τ ω) (fun k => M2 k ω)
    rw [htel, integral_finsetSum _ fun k _ => (hM2_step k).1]
    exact Finset.sum_eq_zero fun k _ => (hM2_step k).2
  have hM2_0_ae : (fun ω => M2 0 ω) =ᵐ[P] 0 := by
    filter_upwards [hpX.eval_zero_ae_eq_zero, hpZ.eval_zero_ae_eq_zero] with ω hx hz
    simp [M2, Y, corrProc, hx, hz]
  have hM2_σ_int : Integrable (fun ω => M2 (σ ω) ω) P := by
    refine hM2_int.congr ?_
    filter_upwards [hM2_0_ae] with ω h0
    simp [h0]
  have hM2_σ_zero : ∫ ω, M2 (σ ω) ω ∂P = 0 := by
    rw [← hM2_zero]
    refine integral_congr_ae ?_
    filter_upwards [hM2_0_ae] with ω h0
    simp [h0]
  have hσ_int : Integrable (fun ω => ((σ ω : ℝ≥0) * h : ℝ)) P := by
    have hsum : (fun ω => ((σ ω : ℝ≥0) * h : ℝ)) =
        fun ω => ∑ k ∈ Finset.range N, if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then (h : ℝ) else 0 := by
      ext ω
      have htel := telescope_gridStop N h (τ ω) (fun k => (k : ℝ) * (h : ℝ))
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at htel
      have hsub : ∀ k : ℕ, ((k : ℝ) + 1) * (h : ℝ) - (k : ℝ) * (h : ℝ) = (h : ℝ) := fun k => by ring
      simp_rw [hsub] at htel
      simpa using htel
    rw [hsum]
    refine integrable_finsetSum _ fun k _ => ?_
    set t₀ : ℝ≥0 := (k : ℝ≥0) * h
    have h1 := integrable_indicator_comp_past (aemeasurable_pastPair hpX hpZ t₀) hS
      measurable_const (integrable_const (h : ℝ))
    refine h1.congr ?_
    filter_upwards [hτ t₀] with ω hω
    have hiff : (t₀ : ℝ≥0∞) < τ ω ↔ pastPair X Z t₀ ω ∈ S := by
      change {ω | (t₀ : ℝ≥0∞) < τ ω} ω ↔ (pastPair X Z t₀ ⁻¹' S) ω
      rw [hω]
    change S.indicator (fun _ => (h : ℝ)) (pastPair X Z t₀ ω) =
      if (t₀ : ℝ≥0∞) < τ ω then (h : ℝ) else 0
    by_cases hc : (t₀ : ℝ≥0∞) < τ ω
    · rw [Set.indicator_of_mem (hiff.mp hc), if_pos hc]
    · rw [Set.indicator_of_notMem (fun hh => hc (hiff.mpr hh)), if_neg hc]
  have hY2_int : Integrable (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 2) P := by
    have heq : (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 2) =
        fun ω => M2 (σ ω) ω + ((σ ω : ℝ≥0) * h : ℝ) := by
      ext ω; simp [M2]
    rw [heq]
    exact hM2_σ_int.add hσ_int
  have hY2_eq : (∫ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 2 ∂P) = ∫ ω, ((σ ω : ℝ≥0) * h : ℝ) ∂P := by
    have hsub := integral_sub hY2_int hσ_int
    have heq : (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 2 - ((σ ω : ℝ≥0) * h : ℝ)) =
        fun ω => M2 (σ ω) ω := by ext ω; simp [M2]
    rw [heq, hM2_σ_zero] at hsub
    linarith
  -- Step 2: Quartic martingale `M4 k ω = Y (k * h) ω ^ 4 - 6 * (k * h) * Y (k * h) ω ^ 2 + 3 * (k * h) ^ 2`
  let M4 : ℕ → Ω → ℝ := fun k ω =>
    Y ((k : ℝ≥0) * h) ω ^ 4 - 6 * ((k : ℝ) * (h : ℝ)) * Y ((k : ℝ≥0) * h) ω ^ 2 +
      3 * ((k : ℝ) * (h : ℝ)) ^ 2
  have hM4_step : ∀ k : ℕ,
      Integrable (fun ω => if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0) P ∧
      ∫ ω, (if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0) ∂P = 0 := by
    intro k
    set t₀ : ℝ≥0 := (k : ℝ≥0) * h
    have ht1 : ((k + 1 : ℕ) : ℝ≥0) * h = t₀ + h := by push_cast; ring
    set Δ : Ω → ℝ := fun ω => Y (t₀ + h) ω - Y t₀ ω
    have hΔ_ind : IndepFun Δ (pastPair X Z t₀) P := corrProc_inc_indep_pastPair hpX hpZ hXZ ρ t₀ h
    have hΔ_mom := corrProc_inc_moments hpX hpZ hXZ hρ t₀ h
    have hpast := aemeasurable_pastPair hpX hpZ t₀
    have hE := hτ t₀
    have hev : ∀ ω, evalCorrPast ρ t₀ (pastPair X Z t₀ ω) = Y t₀ ω := fun ω =>
      congrFun (evalCorrPast_comp_pastPair X Z ρ t₀) ω
    have ht1_int := integral_ind_mul_inc_eq_zero' hpast hS hE
      (g := fun p => 4 * evalCorrPast ρ t₀ p ^ 3 - 12 * ((t₀ : ℝ) + (h : ℝ)) * evalCorrPast ρ t₀ p)
      (((measurable_evalCorrPast ρ t₀).pow_const 3).const_mul 4 |>.sub
        ((measurable_evalCorrPast ρ t₀).const_mul _))
      (by
        have hcomp : (fun p => 4 * evalCorrPast ρ t₀ p ^ 3 -
            12 * ((t₀ : ℝ) + (h : ℝ)) * evalCorrPast ρ t₀ p) ∘ pastPair X Z t₀ =
            fun ω => 4 * Y t₀ ω ^ 3 - 12 * ((t₀ : ℝ) + (h : ℝ)) * Y t₀ ω := by
          ext ω; simp only [Function.comp_apply, hev ω]
        rw [hcomp]
        have hi1 : Integrable (fun ω => Y t₀ ω) P := by simpa using corrProc_integrable_pow hpX hpZ ρ t₀ 1
        exact ((corrProc_integrable_pow hpX hpZ ρ t₀ 3).const_mul 4).sub (hi1.const_mul _))
      hΔ_ind
      (by simpa using corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 1)
      hΔ_mom.1
    have ht2_int := integral_ind_mul_inc_eq_zero' hpast hS hE
      (g := fun p => 6 * evalCorrPast ρ t₀ p ^ 2 - 6 * (t₀ : ℝ))
      ((((measurable_evalCorrPast ρ t₀).pow_const 2).const_mul 6).sub measurable_const)
      (by
        have hcomp : (fun p => 6 * evalCorrPast ρ t₀ p ^ 2 - 6 * (t₀ : ℝ)) ∘ pastPair X Z t₀ =
            fun ω => 6 * Y t₀ ω ^ 2 - 6 * (t₀ : ℝ) := by
          ext ω; simp only [Function.comp_apply, hev ω]
        rw [hcomp]
        exact ((corrProc_integrable_pow hpX hpZ ρ t₀ 2).const_mul 6).sub (integrable_const _))
      (A := fun ω => Δ ω ^ 2 - (h : ℝ))
      (hΔ_ind.comp ((measurable_id.pow_const 2).sub measurable_const) measurable_id)
      ((corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2).sub (integrable_const _))
      (by
        rw [integral_sub (corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2) (integrable_const _),
          hΔ_mom.2.1]
        simp)
    have ht3_int := integral_ind_mul_inc_eq_zero' hpast hS hE
      (g := fun p => 4 * evalCorrPast ρ t₀ p)
      ((measurable_evalCorrPast ρ t₀).const_mul 4)
      (by
        have hcomp : (fun p => 4 * evalCorrPast ρ t₀ p) ∘ pastPair X Z t₀ = fun ω => 4 * Y t₀ ω := by
          ext ω; simp only [Function.comp_apply, hev ω]
        rw [hcomp]
        have hi1 : Integrable (fun ω => Y t₀ ω) P := by simpa using corrProc_integrable_pow hpX hpZ ρ t₀ 1
        exact hi1.const_mul 4)
      (A := fun ω => Δ ω ^ 3)
      (hΔ_ind.comp (measurable_id.pow_const 3) measurable_id)
      (corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 3)
      hΔ_mom.2.2.1
    have hA4_int : Integrable (fun ω => Δ ω ^ 4 - 6 * (h : ℝ) * Δ ω ^ 2 + 3 * (h : ℝ) ^ 2) P :=
      ((corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 4).sub
        ((corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2).const_mul _)).add (integrable_const _)
    have ht4_int := integral_ind_mul_inc_eq_zero' hpast hS hE
      (g := fun _ => (1 : ℝ)) measurable_const (integrable_const 1)
      (A := fun ω => Δ ω ^ 4 - 6 * (h : ℝ) * Δ ω ^ 2 + 3 * (h : ℝ) ^ 2)
      (hΔ_ind.comp (((measurable_id.pow_const 4).sub ((measurable_id.pow_const 2).const_mul _)).add
        measurable_const) measurable_id)
      hA4_int
      (by
        have h12 : Integrable (fun ω => Δ ω ^ 4 - 6 * (h : ℝ) * Δ ω ^ 2) P :=
          (corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 4).sub
            ((corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2).const_mul _)
        rw [integral_add h12 (integrable_const _),
          integral_sub (corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 4)
            ((corrProc_inc_integrable_pow hpX hpZ ρ t₀ h 2).const_mul _),
          integral_const_mul, hΔ_mom.2.2.2, hΔ_mom.2.1]
        simp; ring)
    have halg : (fun ω => if (t₀ : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0) =
        fun ω =>
          ((({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
              (4 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω) ^ 3 -
                12 * ((t₀ : ℝ) + (h : ℝ)) * evalCorrPast ρ t₀ (pastPair X Z t₀ ω)) * Δ ω) ω) +
            ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
              (6 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω) ^ 2 - 6 * (t₀ : ℝ)) * (Δ ω ^ 2 - (h : ℝ))) ω)) +
            ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
              (4 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω)) * Δ ω ^ 3) ω)) +
            ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
              1 * (Δ ω ^ 4 - 6 * (h : ℝ) * Δ ω ^ 2 + 3 * (h : ℝ) ^ 2)) ω) := by
      ext ω
      by_cases hc : (t₀ : ℝ≥0∞) < τ ω
      · have hmem : ω ∈ {ω | (t₀ : ℝ≥0∞) < τ ω} := hc
        rw [if_pos hc, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        simp only [M4, ht1, hev ω, Δ]
        have ht₀R : (t₀ : ℝ) = (k : ℝ) * (h : ℝ) := by simp [t₀]
        rw [ht₀R]
        change (Y (t₀ + h) ω ^ 4 - 6 * (((k + 1 : ℕ) : ℝ) * (h : ℝ)) * Y (t₀ + h) ω ^ 2 +
            3 * (((k + 1 : ℕ) : ℝ) * (h : ℝ)) ^ 2) -
          (Y t₀ ω ^ 4 - 6 * ((k : ℝ) * (h : ℝ)) * Y t₀ ω ^ 2 + 3 * ((k : ℝ) * (h : ℝ)) ^ 2) = _
        push_cast; ring
      · have hmem : ω ∉ {ω | (t₀ : ℝ≥0∞) < τ ω} := hc
        rw [if_neg hc, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        ring
    change Integrable (fun ω => if (t₀ : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0) P ∧
      ∫ ω, (if (t₀ : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0) ∂P = 0
    rw [halg]
    have ha12 : Integrable (fun ω =>
        ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
            (4 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω) ^ 3 -
              12 * ((t₀ : ℝ) + (h : ℝ)) * evalCorrPast ρ t₀ (pastPair X Z t₀ ω)) * Δ ω) ω) +
        ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
            (6 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω) ^ 2 - 6 * (t₀ : ℝ)) * (Δ ω ^ 2 - (h : ℝ))) ω)) P :=
      ht1_int.1.add ht2_int.1
    have ha123 : Integrable (fun ω =>
        (({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
            (4 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω) ^ 3 -
              12 * ((t₀ : ℝ) + (h : ℝ)) * evalCorrPast ρ t₀ (pastPair X Z t₀ ω)) * Δ ω) ω) +
        ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
            (6 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω) ^ 2 - 6 * (t₀ : ℝ)) * (Δ ω ^ 2 - (h : ℝ))) ω)) +
        ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
            (4 * evalCorrPast ρ t₀ (pastPair X Z t₀ ω)) * Δ ω ^ 3) ω)) P :=
      ha12.add ht3_int.1
    refine ⟨ha123.add ht4_int.1, ?_⟩
    rw [integral_add ha123 ht4_int.1, integral_add ha12 ht3_int.1, integral_add ht1_int.1 ht2_int.1,
      ht1_int.2, ht2_int.2, ht3_int.2, ht4_int.2]
    ring
  have hM4_int : Integrable (fun ω => M4 (σ ω) ω - M4 0 ω) P := by
    have htel : (fun ω => M4 (σ ω) ω - M4 0 ω) =
        fun ω => ∑ k ∈ Finset.range N,
          if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0 := by
      ext ω; exact telescope_gridStop N h (τ ω) (fun k => M4 k ω)
    rw [htel]
    exact integrable_finsetSum _ fun k _ => (hM4_step k).1
  have hM4_zero : ∫ ω, (M4 (σ ω) ω - M4 0 ω) ∂P = 0 := by
    have htel : (fun ω => M4 (σ ω) ω - M4 0 ω) =
        fun ω => ∑ k ∈ Finset.range N,
          if (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M4 (k + 1) ω - M4 k ω else 0 := by
      ext ω; exact telescope_gridStop N h (τ ω) (fun k => M4 k ω)
    rw [htel, integral_finsetSum _ fun k _ => (hM4_step k).1]
    exact Finset.sum_eq_zero fun k _ => (hM4_step k).2
  have hM4_0_ae : (fun ω => M4 0 ω) =ᵐ[P] 0 := by
    filter_upwards [hpX.eval_zero_ae_eq_zero, hpZ.eval_zero_ae_eq_zero] with ω hx hz
    simp [M4, Y, corrProc, hx, hz]
  have hM4_σ_int : Integrable (fun ω => M4 (σ ω) ω) P := by
    refine hM4_int.congr ?_
    filter_upwards [hM4_0_ae] with ω h0; simp [h0]
  have hM4_σ_zero : ∫ ω, M4 (σ ω) ω ∂P = 0 := by
    rw [← hM4_zero]; refine integral_congr_ae ?_
    filter_upwards [hM4_0_ae] with ω h0; simp [h0]
  have hσ_le : ∀ ω, ((σ ω : ℝ≥0) * h : ℝ) ≤ (N : ℝ) * (h : ℝ) := fun ω => by
    have : (σ ω : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (gridStop_le N h (τ ω))
    simpa using mul_le_mul_of_nonneg_right this h.coe_nonneg
  have hσ_nonneg : ∀ ω, (0 : ℝ) ≤ ((σ ω : ℝ≥0) * h : ℝ) := fun ω => by positivity
  have hσ2_int : Integrable (fun ω => ((σ ω : ℝ≥0) * h : ℝ) ^ 2) P := by
    refine (integrable_const (((N : ℝ) * (h : ℝ)) ^ 2)).mono'
      (hσ_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hσ_nonneg ω) (hσ_le ω) 2
  have hσY2_int : Integrable (fun ω => ((σ ω : ℝ≥0) * h : ℝ) * Y ((σ ω : ℝ≥0) * h) ω ^ 2) P := by
    refine (hY2_int.const_mul ((N : ℝ) * (h : ℝ))).mono'
      (hσ_int.aestronglyMeasurable.mul hY2_int.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hσ_nonneg ω) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hσ_le ω) (sq_nonneg _)
  have hY4_int : Integrable (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 4) P := by
    have heq : (fun ω => Y ((σ ω : ℝ≥0) * h) ω ^ 4) =
        fun ω => (M4 (σ ω) ω + 6 * (((σ ω : ℝ≥0) * h : ℝ) * Y ((σ ω : ℝ≥0) * h) ω ^ 2)) -
          3 * ((σ ω : ℝ≥0) * h : ℝ) ^ 2 := by
      ext ω; simp only [M4]; push_cast; ring
    rw [heq]
    exact (hM4_σ_int.add (hσY2_int.const_mul 6)).sub (hσ2_int.const_mul 3)
  have hY4_le : ∫ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 4 ∂P ≤ 6 * ((N : ℝ) * (h : ℝ)) ^ 2 := by
    have hpt : ∀ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 4 ≤
        M4 (σ ω) ω + 6 * ((N : ℝ) * (h : ℝ)) * Y ((σ ω : ℝ≥0) * h) ω ^ 2 := by
      intro ω
      have h1 : ((σ ω : ℝ≥0) * h : ℝ) * Y ((σ ω : ℝ≥0) * h) ω ^ 2 ≤
          ((N : ℝ) * (h : ℝ)) * Y ((σ ω : ℝ≥0) * h) ω ^ 2 :=
        mul_le_mul_of_nonneg_right (hσ_le ω) (sq_nonneg _)
      have h2 : (0 : ℝ) ≤ 3 * (((σ ω : ℝ) * (h : ℝ)) ^ 2) := by positivity
      simp only [M4]
      have h1' : (σ ω : ℝ) * (h : ℝ) * Y ((σ ω : ℝ≥0) * h) ω ^ 2 ≤
          (N : ℝ) * (h : ℝ) * Y ((σ ω : ℝ≥0) * h) ω ^ 2 := by simpa using h1
      linarith
    have hle1 : ∫ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 4 ∂P ≤
        ∫ ω, (M4 (σ ω) ω + 6 * ((N : ℝ) * (h : ℝ)) * Y ((σ ω : ℝ≥0) * h) ω ^ 2) ∂P :=
      integral_mono hY4_int (hM4_σ_int.add (hY2_int.const_mul _)) hpt
    rw [integral_add hM4_σ_int (hY2_int.const_mul _), hM4_σ_zero, zero_add,
      integral_const_mul, hY2_eq] at hle1
    have hσ_mean : ∫ ω, ((σ ω : ℝ≥0) * h : ℝ) ∂P ≤ (N : ℝ) * (h : ℝ) := by
      calc ∫ ω, ((σ ω : ℝ≥0) * h : ℝ) ∂P
          ≤ ∫ _ω, ((N : ℝ) * (h : ℝ)) ∂P := integral_mono hσ_int (integrable_const _) hσ_le
        _ = (N : ℝ) * (h : ℝ) := by simp
    have hNh_nn : 0 ≤ 6 * ((N : ℝ) * (h : ℝ)) := by positivity
    calc ∫ ω, Y ((σ ω : ℝ≥0) * h) ω ^ 4 ∂P
        ≤ 6 * ((N : ℝ) * (h : ℝ)) * ∫ ω, ((σ ω : ℝ≥0) * h : ℝ) ∂P := hle1
      _ ≤ 6 * ((N : ℝ) * (h : ℝ)) * ((N : ℝ) * (h : ℝ)) := mul_le_mul_of_nonneg_left hσ_mean hNh_nn
      _ = 6 * ((N : ℝ) * (h : ℝ)) ^ 2 := by ring
  exact ⟨hY2_int, hσ_int, hY4_int, hY2_eq, hY4_le⟩

/-! ## Section 5: Continuous-time optional stopping via uniform `L²`-bound & bounded DCT -/

/-- Elementary uniform-integrability limit: if `0 ≤ f n → f` a.e. with `f ≤ B` a.e.
and `∫ (f n)^2 ≤ C` uniformly, then `∫ f n → ∫ f`. -/
lemma tendsto_integral_of_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B C : ℝ}
    (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hf_int : ∀ n, Integrable (f n) P)
    (hf2_int : ∀ n, Integrable (fun ω => f n ω ^ 2) P)
    (hf2_le : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ C)
    (hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hg_le : ∀ᵐ ω ∂P, g ω ≤ B)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hg_meas : AEStronglyMeasurable g P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf_int n).aestronglyMeasurable) htend
  have hg_int : Integrable g P := by
    refine (integrable_const B).mono' hg_meas ?_
    filter_upwards [hg_nn, hg_le] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max (B + 1) (2 * C / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_ge_B : B ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hCR : C / R < ε / 2 := by
    have hR_gt : 2 * C / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hR_pos]
    have h1 : 2 * C < R * ε := by
      have := (div_lt_iff₀ hε).mp hR_gt
      linarith
    linarith
  let trunc : ℕ → Ω → ℝ := fun n ω => min (f n ω) R
  have htrunc_int : ∀ n, Integrable (trunc n) P := fun n =>
    (integrable_const R).mono' ((hf_int n).aestronglyMeasurable.inf aestronglyMeasurable_const)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nn n ω) hR_pos.le)]
        exact min_le_right _ _)
  have htrunc_tend : Tendsto (fun n => ∫ ω, trunc n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => (htrunc_int n).aestronglyMeasurable) (integrable_const R)
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nn n ω) hR_pos.le)]
        exact min_le_right _ _) ?_
    filter_upwards [htend, hg_le] with ω hω hgB
    have hmin : min (g ω) R = g ω := min_eq_left (le_trans hgB hR_ge_B)
    rw [← hmin]
    exact hω.min tendsto_const_nhds
  rw [Metric.tendsto_atTop] at htrunc_tend
  rcases htrunc_tend (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have htail_le : ∀ ω, 0 ≤ f n ω - trunc n ω ∧ f n ω - trunc n ω ≤ f n ω ^ 2 / R := by
    intro ω
    constructor
    · exact sub_nonneg.mpr (min_le_left _ _)
    · by_cases hle : f n ω ≤ R
      · simp only [trunc, min_eq_left hle, sub_self]
        exact div_nonneg (sq_nonneg _) hR_pos.le
      · push Not at hle
        rw [show trunc n ω = R from min_eq_right hle.le, le_div_iff₀ hR_pos]
        nlinarith [hf_nn n ω]
  have hdiff_nn : 0 ≤ ∫ ω, (f n ω - trunc n ω) ∂P :=
    integral_nonneg fun ω => (htail_le ω).1
  have hdiff_ub : ∫ ω, (f n ω - trunc n ω) ∂P ≤ C / R := by
    calc ∫ ω, (f n ω - trunc n ω) ∂P
        ≤ ∫ ω, (f n ω ^ 2 / R) ∂P :=
          integral_mono ((hf_int n).sub (htrunc_int n)) ((hf2_int n).div_const R)
            fun ω => (htail_le ω).2
      _ = (∫ ω, f n ω ^ 2 ∂P) / R := integral_div R _
      _ ≤ C / R := div_le_div_of_nonneg_right (hf2_le n) hR_pos.le
  rw [integral_sub (hf_int n) (htrunc_int n)] at hdiff_nn hdiff_ub
  have h1 := hN n hn
  rw [Real.dist_eq] at h1 ⊢
  have habs : |∫ ω, f n ω ∂P - ∫ ω, trunc n ω ∂P| ≤ C / R := by
    rw [abs_of_nonneg hdiff_nn]; exact hdiff_ub
  calc |∫ ω, f n ω ∂P - ∫ ω, g ω ∂P|
      ≤ |∫ ω, f n ω ∂P - ∫ ω, trunc n ω ∂P| + |∫ ω, trunc n ω ∂P - ∫ ω, g ω ∂P| := by
        simpa using abs_sub_le (∫ ω, f n ω ∂P) (∫ ω, trunc n ω ∂P) (∫ ω, g ω ∂P)
    _ < C / R + ε / 2 := add_lt_add_of_le_of_lt habs h1
    _ < ε := by linarith

/-- Continuous-time quadratic identity for `Y = corrProc X Z ρ` stopped at `τ ∧ T`. -/
lemma integral_corrProc_sq_stopped_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {τ : Ω → ℝ≥0∞} {S : Set ((ℚ≥0 → ℝ) × (ℚ≥0 → ℝ))} (hS : MeasurableSet S)
    (hτ_meas : ∀ t : ℝ≥0, {ω | (t : ℝ≥0∞) < τ ω} =ᵐ[P] pastPair X Z t ⁻¹' S)
    (hτ_bd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ τ ω → |corrProc X Z ρ s ω| ≤ 1)
    (T : ℝ≥0) :
    let Y := corrProc X Z ρ
    AEStronglyMeasurable (fun ω => Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P ∧
    (∫ ω, Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P) =
      ∫ ω, ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P := by
  intro Y
  let hstep : ℕ → ℝ≥0 := fun n => T / ((n + 1 : ℕ) : ℝ≥0)
  let σ : ℕ → Ω → ℕ := fun n ω => gridStop (n + 1) (hstep n) (τ ω)
  let tgrid : ℕ → Ω → ℝ≥0 := fun n ω => (σ n ω : ℝ≥0) * hstep n
  have hNh : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ≥0) * hstep n) = T := fun n => by
    simp only [hstep]
    exact mul_div_cancel₀ T (by positivity)
  have htgrid_tend : ∀ ω, Tendsto (fun n => tgrid n ω) atTop (𝓝 (min (τ ω) (T : ℝ≥0∞)).toNNReal) := by
    intro ω
    set tlim : ℝ≥0 := (min (τ ω) (T : ℝ≥0∞)).toNNReal
    have htlim_eq : (tlim : ℝ≥0∞) = min (τ ω) (T : ℝ≥0∞) :=
      ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.coe_lt_top).ne
    have hbd : ∀ n, tlim ≤ tgrid n ω ∧ (tgrid n ω : ℝ) ≤ (tlim : ℝ) + (T : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hgb := gridStop_bounds (n + 1) (hstep n) (τ ω)
      rw [hNh n, ← htlim_eq] at hgb
      constructor
      · exact_mod_cast hgb.1
      · have h2 : (tgrid n ω : ℝ≥0) ≤ tlim + hstep n := by
          have := hgb.2
          rw [← ENNReal.coe_add] at this
          exact_mod_cast this
        simpa [hstep] using (show (tgrid n ω : ℝ) ≤ (tlim : ℝ) + (hstep n : ℝ) by exact_mod_cast h2)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((T : ℝ) / ε)
    refine ⟨M, fun n hn => ?_⟩
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hbd n).1))]
    have h1 : (tgrid n ω : ℝ) - (tlim : ℝ) ≤ (T : ℝ) / ((n : ℝ) + 1) := by linarith [(hbd n).2]
    have h2 : (T : ℝ) / ((n : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hn' : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have : (T : ℝ) / ε < (n : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at this
    linarith
  have hgrid : ∀ n,
      Integrable (fun ω => Y (tgrid n ω) ω ^ 2) P ∧
      Integrable (fun ω => (tgrid n ω : ℝ)) P ∧
      Integrable (fun ω => Y (tgrid n ω) ω ^ 4) P ∧
      (∫ ω, Y (tgrid n ω) ω ^ 2 ∂P) = ∫ ω, (tgrid n ω : ℝ) ∂P ∧
      (∫ ω, Y (tgrid n ω) ω ^ 4 ∂P) ≤ 6 * (T : ℝ) ^ 2 := by
    intro n
    have hg := gridStop_sq_and_fourth hX hZ hXZ hρ hS hτ_meas (n + 1) (hstep n)
    have hNhR : ((n + 1 : ℕ) : ℝ) * (hstep n : ℝ) = (T : ℝ) := by
      exact_mod_cast congrArg NNReal.toReal (hNh n)
    rw [hNhR] at hg
    exact hg
  have hpt_tend : ∀ᵐ ω ∂P, Tendsto (fun n => Y (tgrid n ω) ω ^ 2) atTop
      (𝓝 (Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2)) := by
    filter_upwards [hX.cont, hZ.cont] with ω hcX hcZ
    have hcY : Continuous fun s => Y s ω ^ 2 :=
      ((continuous_const.mul hcX).add (continuous_const.mul hcZ)).pow 2
    exact (hcY.tendsto _).comp (htgrid_tend ω)
  have hmeas_lim : AEStronglyMeasurable (fun ω => Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hgrid n).1.aestronglyMeasurable) hpt_tend
  have hLHS : Tendsto (fun n => ∫ ω, Y (tgrid n ω) ω ^ 2 ∂P) atTop
      (𝓝 (∫ ω, Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P)) := by
    refine tendsto_integral_of_sq_bound (B := 1) (C := 6 * (T : ℝ) ^ 2)
      (by norm_num) (by positivity)
      (fun n ω => sq_nonneg _)
      (fun n => (hgrid n).1)
      (fun n => by
        have hsq : (fun ω => (Y (tgrid n ω) ω ^ 2) ^ 2) = fun ω => Y (tgrid n ω) ω ^ 4 := by
          ext ω; ring
        rw [hsq]; exact (hgrid n).2.2.1)
      (fun n => by
        have hsq : (fun ω => (Y (tgrid n ω) ω ^ 2) ^ 2) = fun ω => Y (tgrid n ω) ω ^ 4 := by
          ext ω; ring
        rw [hsq]; exact (hgrid n).2.2.2.2)
      (Eventually.of_forall fun ω => sq_nonneg _)
      ?_ hpt_tend
    filter_upwards [hτ_bd] with ω hω
    set s := (min (τ ω) (T : ℝ≥0∞)).toNNReal
    have hs_le : (s : ℝ≥0∞) ≤ τ ω := by
      rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.coe_lt_top).ne]
      exact min_le_left _ _
    have habs : |Y s ω| ≤ 1 := hω s hs_le
    nlinarith [sq_abs (Y s ω), abs_nonneg (Y s ω)]
  have hRHS : Tendsto (fun n => ∫ ω, (tgrid n ω : ℝ) ∂P) atTop
      (𝓝 (∫ ω, ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (T : ℝ))
      (fun n => (hgrid n).2.1.aestronglyMeasurable) (integrable_const (T : ℝ))
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (tgrid n ω).coe_nonneg]
        have hle : (σ n ω : ℝ≥0) * hstep n ≤ ((n + 1 : ℕ) : ℝ≥0) * hstep n :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gridStop_le _ _ _)) zero_le
        rw [hNh n] at hle
        exact_mod_cast hle)
      (Eventually.of_forall fun ω => (NNReal.continuous_coe.tendsto _).comp (htgrid_tend ω))
  have heq : (fun n => ∫ ω, Y (tgrid n ω) ω ^ 2 ∂P) = fun n => ∫ ω, (tgrid n ω : ℝ) ∂P :=
    funext fun n => (hgrid n).2.2.2.1
  rw [heq] at hLHS
  exact ⟨hmeas_lim, tendsto_nhds_unique hLHS hRHS⟩

/-! ## Section 6: Clauses 1, 2, 3 (`mean(τ_X) = 1`, `1/2 ≤ mean ≤ 1`, `|ρ| = 1 → mean = 1`) -/

lemma iSup_min_natCast_eq (a : ℝ≥0∞) : ⨆ T : ℕ, min a (T : ℝ≥0∞) = a := by
  apply le_antisymm (iSup_le fun _ => min_le_left _ _)
  rcases eq_or_ne a ⊤ with rfl | hne
  · simp [ENNReal.iSup_natCast]
  · lift a to ℝ≥0 using hne
    obtain ⟨N, hN⟩ := exists_nat_ge (a : ℝ)
    refine le_trans ?_ (le_iSup (fun T : ℕ => min (a : ℝ≥0∞) (T : ℝ≥0∞)) N)
    exact le_min le_rfl (by exact_mod_cast hN)

lemma lintegral_hitting1D_eq_one_of_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    ∫⁻ ω, hitting1D X ω ∂P = 1 := by
  have hY1 : corrProc X Z 1 = X := by ext t ω; simp [corrProc]
  have hS : MeasurableSet (hitSet2D 1)ᶜ := (measurableSet_hitSet2D 1).compl
  have hτ_meas : ∀ t : ℝ≥0, {ω | (t : ℝ≥0∞) < hitting1D X ω} =ᵐ[P] pastPair X Z t ⁻¹' (hitSet2D 1)ᶜ := by
    intro t
    filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero,
      hZ.cont, hZ.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcX h0X hcZ h0Z
    have hhit : OMA.S_mo_91179.hitting X Z 1 ω = hitting1D X ω :=
      hitting_eq_hitting1D_of_abs_eq_one X Z (by norm_num) ω
    change ((t : ℝ≥0∞) < hitting1D X ω) = (pastPair X Z t ω ∉ hitSet2D 1)
    rw [← not_le, ← hhit]
    exact propext (hitting_le_iff_mem_hitSet2D hcX h0X hcZ h0Z t).not
  have hτ_bd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ hitting1D X ω → |corrProc X Z 1 s ω| ≤ 1 := by
    filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcX h0X s hs
    rw [hY1]
    exact pathHit_abs_le_one_of_le hcX h0X hs
  have hT_all : ∀ T : ℕ,
      AEStronglyMeasurable (fun ω => X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P ∧
      ∫ ω, X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P =
        ∫ ω, ((min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P := by
    intro T
    have h := integral_corrProc_sq_stopped_eq hX hZ hXZ (ρ := 1) (by norm_num)
      hS hτ_meas hτ_bd (T : ℝ≥0)
    simpa [hY1] using h
  have hmeas_min : ∀ T : ℕ, AEMeasurable (fun ω => min (hitting1D X ω) (T : ℝ≥0∞)) P := fun T =>
    (aemeasurable_hitting1D hX).min aemeasurable_const
  have hlint_eq : ∀ T : ℕ,
      ∫⁻ ω, min (hitting1D X ω) (T : ℝ≥0∞) ∂P =
        ENNReal.ofReal (∫ ω, ((min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P) := by
    intro T
    have hint : Integrable (fun ω => ((min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal : ℝ)) P := by
      refine (integrable_const (T : ℝ)).mono' ?_ ?_
      · exact ((NNReal.continuous_coe.measurable.comp ENNReal.measurable_toNNReal).comp_aemeasurable
          (hmeas_min T)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        have hle : (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ≤ (T : ℝ≥0) := by
          have := (ENNReal.toNNReal_le_toNNReal
            (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne (by simp)).mpr
            (min_le_right (hitting1D X ω) (T : ℝ≥0∞))
          simpa using this
        exact_mod_cast hle
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    congr 1; ext ω
    have hne : min (hitting1D X ω) (T : ℝ≥0∞) ≠ ⊤ :=
      (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]
  have hX2_le1 : ∀ T : ℕ, ∫ ω, X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P ≤ 1 := by
    intro T
    have hle : (fun ω => X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) ≤ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hτ_bd] with ω hω
      set s := (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal
      have hs : (s : ℝ≥0∞) ≤ hitting1D X ω := by
        rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne]
        exact min_le_left _ _
      have habs : |X s ω| ≤ 1 := by simpa [hY1] using hω s hs
      nlinarith [sq_abs (X s ω), abs_nonneg (X s ω)]
    have hint : Integrable (fun ω => X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P := by
      refine (integrable_const (1 : ℝ)).mono' (hT_all T).1 ?_
      filter_upwards [hle] with ω h1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact h1
    calc ∫ ω, X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae hint (integrable_const 1) hle
      _ = 1 := by simp
  have hmct : Tendsto (fun T : ℕ => ∫⁻ ω, min (hitting1D X ω) (T : ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ ω, hitting1D X ω ∂P)) := by
    have hmono : ∀ ω, Monotone (fun T : ℕ => min (hitting1D X ω) (T : ℝ≥0∞)) :=
      fun ω a b hab => min_le_min_left _ (Nat.cast_le.mpr hab)
    have htend : ∀ ω, Tendsto (fun T : ℕ => min (hitting1D X ω) (T : ℝ≥0∞)) atTop
        (𝓝 (hitting1D X ω)) := fun ω => by
      have ht := tendsto_atTop_iSup (hmono ω)
      rwa [iSup_min_natCast_eq] at ht
    exact lintegral_tendsto_of_tendsto_of_monotone hmeas_min
      (Eventually.of_forall hmono) (Eventually.of_forall htend)
  have hle1 : ∫⁻ ω, hitting1D X ω ∂P ≤ 1 := by
    refine le_of_tendsto hmct (Eventually.of_forall fun T => ?_)
    rw [hlint_eq T, ← (hT_all T).2]
    exact ENNReal.ofReal_le_one.mpr (hX2_le1 T)
  have hfin : ∀ᵐ ω ∂P, hitting1D X ω < ⊤ :=
    ae_lt_top' (aemeasurable_hitting1D hX) (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
  have hlim1 : Tendsto (fun T : ℕ => ∫ ω, X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P)
      atTop (𝓝 (1 : ℝ)) := by
    have h1 : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P := by simp
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun T => (hT_all T).1)
      (integrable_const 1) ?_ ?_
    · intro T
      filter_upwards [hτ_bd] with ω hω
      set s := (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal
      have hs : (s : ℝ≥0∞) ≤ hitting1D X ω := by
        rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne]
        exact min_le_left _ _
      have habs : |X s ω| ≤ 1 := by simpa [hY1] using hω s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (X s ω), abs_nonneg (X s ω)]
    · filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero, hfin] with ω hc h0 hlt
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun T hT => ?_
      have hmin : min (hitting1D X ω) (T : ℝ≥0∞) = hitting1D X ω :=
        min_eq_left (le_trans (le_of_lt hN) (Nat.cast_le.mpr hT))
      rw [hmin]
      have habs : |X (hitting1D X ω).toNNReal ω| = 1 := pathHit_abs_eq_one_of_lt_top hc h0 hlt
      nlinarith [sq_abs (X (hitting1D X ω).toNNReal ω)]
  have hmct2 : Tendsto (fun T : ℕ => ∫⁻ ω, min (hitting1D X ω) (T : ℝ≥0∞) ∂P) atTop (𝓝 1) := by
    have h2 : Tendsto (fun T : ℕ => ENNReal.ofReal (∫ ω, X (min (hitting1D X ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hlim1
    simp only [ENNReal.ofReal_one] at h2
    simpa [hlint_eq, fun T => (hT_all T).2] using h2
  exact tendsto_nhds_unique hmct hmct2

/-- Clauses 1, 2, 3 for `OMA.S_mo_91179.hitting X Z ρ`. -/
lemma hitting_bounds_and_abs_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    let mean := ∫⁻ ω, OMA.S_mo_91179.hitting X Z ρ ω ∂P
    (1 / 2 : ℝ≥0∞) ≤ mean ∧ mean ≤ 1 ∧ (|ρ| = 1 → mean = 1) := by
  intro mean
  have h1D : ∫⁻ ω, hitting1D X ω ∂P = 1 := lintegral_hitting1D_eq_one_of_pair hX hZ hXZ
  have hupper : mean ≤ 1 := by
    rw [← h1D]
    exact lintegral_mono fun ω => hitting_le_hitting1D X Z ρ ω
  have habs1 : |ρ| = 1 → mean = 1 := by
    intro h1
    have heq : OMA.S_mo_91179.hitting X Z ρ = hitting1D X :=
      funext fun ω => hitting_eq_hitting1D_of_abs_eq_one X Z h1 ω
    simp only [mean, heq, h1D]
  have hlower : (1 / 2 : ℝ≥0∞) ≤ mean := by
    set τ := OMA.S_mo_91179.hitting X Z ρ
    set Y := corrProc X Z ρ
    have hS : MeasurableSet (hitSet2D ρ)ᶜ := (measurableSet_hitSet2D ρ).compl
    have hτ_meas : ∀ t : ℝ≥0, {ω | (t : ℝ≥0∞) < τ ω} =ᵐ[P] pastPair X Z t ⁻¹' (hitSet2D ρ)ᶜ := by
      intro t
      filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero,
        hZ.cont, hZ.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcX h0X hcZ h0Z
      change ((t : ℝ≥0∞) < τ ω) = (pastPair X Z t ω ∉ hitSet2D ρ)
      rw [← not_le]
      exact propext (hitting_le_iff_mem_hitSet2D hcX h0X hcZ h0Z t).not
    have hτ_bdX : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ τ ω → |corrProc X Z 1 s ω| ≤ 1 := by
      filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcX h0X s hs
      have h1 : corrProc X Z 1 s ω = X s ω := by simp [corrProc]
      rw [h1]
      exact pathHit_abs_le_one_of_le hcX h0X (le_trans hs (hitting_le_hitting1D X Z ρ ω))
    have hτ_bdY : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ τ ω → |Y s ω| ≤ 1 := by
      filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero,
        hZ.cont, hZ.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcX h0X hcZ h0Z s hs
      have hcY : Continuous fun u => Y u ω := (continuous_const.mul hcX).add (continuous_const.mul hcZ)
      have h0Y : Y 0 ω = 0 := by simp [Y, corrProc, h0X, h0Z]
      have hleY : (s : ℝ≥0∞) ≤ hitting1D Y ω := by
        refine le_trans hs ?_
        change OMA.S_mo_91179.hitting X Z ρ ω ≤ hitting1D (corrProc X Z ρ) ω
        rw [hitting_eq_min]; exact min_le_right _ _
      exact pathHit_abs_le_one_of_le hcY h0Y hleY
    have hX_stop : ∀ T : ℕ,
        AEStronglyMeasurable (fun ω => X (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P ∧
        ∫ ω, X (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P =
          ∫ ω, ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P := by
      intro T
      have h := integral_corrProc_sq_stopped_eq hX hZ hXZ (ρ := 1) (by norm_num)
        hS hτ_meas hτ_bdX (T : ℝ≥0)
      have hY1 : corrProc X Z 1 = X := by ext t ω; simp [corrProc]
      simpa [hY1] using h
    have hY_stop : ∀ T : ℕ,
        AEStronglyMeasurable (fun ω => Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P ∧
        ∫ ω, Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 ∂P =
          ∫ ω, ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P := by
      intro T
      exact integral_corrProc_sq_stopped_eq hX hZ hXZ hρ hS hτ_meas hτ_bdY (T : ℝ≥0)
    have hfin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
      ae_lt_top' (aemeasurable_hitting hX hZ ρ) (lt_of_le_of_lt hupper ENNReal.one_lt_top).ne
    have hmeas_min : ∀ T : ℕ, AEMeasurable (fun ω => min (τ ω) (T : ℝ≥0∞)) P := fun T =>
      (aemeasurable_hitting hX hZ ρ).min aemeasurable_const
    have hlint_eq : ∀ T : ℕ,
        ∫⁻ ω, min (τ ω) (T : ℝ≥0∞) ∂P =
          ENNReal.ofReal (∫ ω, ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P) := by
      intro T
      have hint : Integrable (fun ω => ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ)) P := by
        refine (integrable_const (T : ℝ)).mono' ?_ ?_
        · exact ((NNReal.continuous_coe.measurable.comp ENNReal.measurable_toNNReal).comp_aemeasurable
            (hmeas_min T)).aestronglyMeasurable
        · filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
          have hle : (min (τ ω) (T : ℝ≥0∞)).toNNReal ≤ (T : ℝ≥0) := by
            have := (ENNReal.toNNReal_le_toNNReal
              (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne (by simp)).mpr
              (min_le_right (τ ω) (T : ℝ≥0∞))
            simpa using this
          exact_mod_cast hle
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
      congr 1; ext ω
      have hne : min (τ ω) (T : ℝ≥0∞) ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]
    -- `X_{τ∧T}^2 + Y_{τ∧T}^2 → X_τ^2 + Y_τ^2 ≥ 1` a.e. and is bounded by `2`.
    let ZT : ℕ → Ω → ℝ := fun T ω =>
      X (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2 + Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2
    let Zlim : Ω → ℝ := fun ω => X (τ ω).toNNReal ω ^ 2 + Y (τ ω).toNNReal ω ^ 2
    have hZT_bd : ∀ T, ∀ᵐ ω ∂P, ‖ZT T ω‖ ≤ 2 := by
      intro T
      filter_upwards [hτ_bdX, hτ_bdY] with ω hωX hωY
      set s := (min (τ ω) (T : ℝ≥0∞)).toNNReal
      have hs : (s : ℝ≥0∞) ≤ τ ω := by
        rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne]
        exact min_le_left _ _
      have hx : |X s ω| ≤ 1 := by simpa [corrProc] using hωX s hs
      have hy : |Y s ω| ≤ 1 := hωY s hs
      have hnn : 0 ≤ ZT T ω := add_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      nlinarith [sq_abs (X s ω), sq_abs (Y s ω), abs_nonneg (X s ω), abs_nonneg (Y s ω)]
    have hZT_tend : ∀ᵐ ω ∂P, Tendsto (fun T : ℕ => ZT T ω) atTop (𝓝 (Zlim ω)) := by
      filter_upwards [hfin] with ω hlt
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun T hT => ?_
      have hmin : min (τ ω) (T : ℝ≥0∞) = τ ω :=
        min_eq_left (le_trans (le_of_lt hN) (Nat.cast_le.mpr hT))
      simp [ZT, Zlim, hmin]
    have hZlim_ge1 : ∀ᵐ ω ∂P, (1 : ℝ) ≤ Zlim ω := by
      filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero,
        hZ.cont, hZ.toIsPreBrownianReal.eval_zero_ae_eq_zero, hfin] with ω hcX h0X hcZ h0Z hlt
      have hcY : Continuous fun u => Y u ω := (continuous_const.mul hcX).add (continuous_const.mul hcZ)
      have h0Y : Y 0 ω = 0 := by simp [Y, corrProc, h0X, h0Z]
      have hmin_eq : τ ω = min (hitting1D X ω) (hitting1D Y ω) := hitting_eq_min X Z ρ ω
      rcases le_total (hitting1D X ω) (hitting1D Y ω) with hle | hle
      · have hτX : τ ω = hitting1D X ω := by rw [hmin_eq, min_eq_left hle]
        have hltX : hitting1D X ω < ⊤ := hτX ▸ hlt
        have habs : |X (hitting1D X ω).toNNReal ω| = 1 := pathHit_abs_eq_one_of_lt_top hcX h0X hltX
        have hsq : X (τ ω).toNNReal ω ^ 2 = 1 := by
          rw [hτX]; nlinarith [sq_abs (X (hitting1D X ω).toNNReal ω)]
        dsimp only [Zlim]; linarith [sq_nonneg (Y (τ ω).toNNReal ω)]
      · have hτY : τ ω = hitting1D Y ω := by rw [hmin_eq, min_eq_right hle]
        have hltY : hitting1D Y ω < ⊤ := hτY ▸ hlt
        have habs : |Y (hitting1D Y ω).toNNReal ω| = 1 := pathHit_abs_eq_one_of_lt_top hcY h0Y hltY
        have hsq : Y (τ ω).toNNReal ω ^ 2 = 1 := by
          rw [hτY]; nlinarith [sq_abs (Y (hitting1D Y ω).toNNReal ω)]
        dsimp only [Zlim]; linarith [sq_nonneg (X (τ ω).toNNReal ω)]
    have hZlim_int : Integrable Zlim P := by
      have hm := aestronglyMeasurable_of_tendsto_ae atTop
        (fun T => (hX_stop T).1.add (hY_stop T).1) hZT_tend
      refine (integrable_const (2 : ℝ)).mono' hm ?_
      filter_upwards [hZT_tend, ae_all_iff.mpr hZT_bd] with ω hω hbd
      exact le_of_tendsto hω.norm (Eventually.of_forall hbd)
    have hDCT : Tendsto (fun T : ℕ => ∫ ω, ZT T ω ∂P) atTop (𝓝 (∫ ω, Zlim ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun T => (hX_stop T).1.add (hY_stop T).1) (integrable_const 2) hZT_bd hZT_tend
    have hZT_eq : ∀ T : ℕ, ∫ ω, ZT T ω ∂P = 2 * ∫ ω, ((min (τ ω) (T : ℝ≥0∞)).toNNReal : ℝ) ∂P := by
      intro T
      have hiX : Integrable (fun ω => X (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P := by
        refine (integrable_const (1 : ℝ)).mono' (hX_stop T).1 ?_
        filter_upwards [hτ_bdX] with ω hω
        set s := (min (τ ω) (T : ℝ≥0∞)).toNNReal
        have hs : (s : ℝ≥0∞) ≤ τ ω := by
          rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne]
          exact min_le_left _ _
        have hx : |X s ω| ≤ 1 := by simpa [corrProc] using hω s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_abs (X s ω), abs_nonneg (X s ω)]
      have hiY : Integrable (fun ω => Y (min (τ ω) (T : ℝ≥0∞)).toNNReal ω ^ 2) P := by
        refine (integrable_const (1 : ℝ)).mono' (hY_stop T).1 ?_
        filter_upwards [hτ_bdY] with ω hω
        set s := (min (τ ω) (T : ℝ≥0∞)).toNNReal
        have hs : (s : ℝ≥0∞) ≤ τ ω := by
          rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne]
          exact min_le_left _ _
        have hy : |Y s ω| ≤ 1 := hω s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_abs (Y s ω), abs_nonneg (Y s ω)]
      rw [integral_add hiX hiY, (hX_stop T).2, (hY_stop T).2]; ring
    have hZlim_mean_ge1 : (1 : ℝ) ≤ ∫ ω, Zlim ω ∂P := by
      calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P := by simp
        _ ≤ ∫ ω, Zlim ω ∂P := integral_mono_ae (integrable_const 1) hZlim_int hZlim_ge1
    have h2mean_ge : ∀ T : ℕ, ENNReal.ofReal (∫ ω, ZT T ω ∂P) ≤ 2 * mean := by
      intro T
      rw [hZT_eq T, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ← hlint_eq T]
      exact mul_le_mul_of_nonneg_left (lintegral_mono fun ω => min_le_left _ _) zero_le
    have h1_le_2mean : (1 : ℝ≥0∞) ≤ 2 * mean := by
      have hlimE : Tendsto (fun T : ℕ => ENNReal.ofReal (∫ ω, ZT T ω ∂P)) atTop
          (𝓝 (ENNReal.ofReal (∫ ω, Zlim ω ∂P))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp hDCT
      have hle := le_of_tendsto hlimE (Eventually.of_forall h2mean_ge)
      exact le_trans (by simpa using ENNReal.ofReal_le_ofReal hZlim_mean_ge1) hle
    calc (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * 1 := by simp [div_eq_mul_inv]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * mean) := mul_le_mul_of_nonneg_left h1_le_2mean zero_le
      _ = mean := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨hlower, hupper, habs1⟩

/-! ## Section 7: Cosine martingale Fourier moments of `hitting1D` for Clause 4 -/

/-- For any `IsBrownianReal X P`, `t > 0`, and `k : ℕ`, letting `λ_k = (2k+1)π/2`:
`∫ 1_{t < hitting1D X} * cos(λ_k * X t) dP = exp(-λ_k^2 * t / 2)`. -/
lemma integral_ind_cos_hitting1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (t : ℝ≥0) (k : ℕ) :
    let lam : ℝ := (2 * (k : ℝ) + 1) * Real.pi / 2
    ∫ ω, (if (t : ℝ≥0∞) < hitting1D X ω then Real.cos (lam * X t ω) else 0) ∂P =
      Real.exp (-(lam ^ 2 * (t : ℝ) / 2)) := by
  intro lam
  have hpX := hX.toIsPreBrownianReal
  set τ := hitting1D X
  have hS : MeasurableSet hitSet1Dᶜ := measurableSet_hitSet1D.compl
  have hτ_meas : ∀ s : ℝ≥0, {ω | (s : ℝ≥0∞) < τ ω} =ᵐ[P] pastOne X s ⁻¹' hitSet1Dᶜ := by
    intro s
    filter_upwards [hX.cont, hpX.eval_zero_ae_eq_zero] with ω hc h0
    change ((s : ℝ≥0∞) < τ ω) = (pastOne X s ω ∉ hitSet1D)
    rw [← not_le]
    exact propext (pathHit_le_iff_mem_hitSet1D hc h0 s).not
  -- Grid optional stopping for `M j ω = exp (lam^2 * j * h / 2) * cos (lam * X (j * h) ω)`.
  have hgrid : ∀ (N : ℕ) (h : ℝ≥0),
      let σ := fun ω => gridStop N h (τ ω)
      AEStronglyMeasurable (fun ω =>
        Real.exp (lam ^ 2 * ((σ ω : ℝ≥0) * h : ℝ) / 2) *
          Real.cos (lam * X ((σ ω : ℝ≥0) * h) ω)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * ((σ ω : ℝ≥0) * h : ℝ) / 2) *
          Real.cos (lam * X ((σ ω : ℝ≥0) * h) ω) ∂P = 1 := by
    intro N h σ
    let M : ℕ → Ω → ℝ := fun j ω =>
      Real.exp (lam ^ 2 * ((j : ℝ) * (h : ℝ)) / 2) * Real.cos (lam * X ((j : ℝ≥0) * h) ω)
    have hstep : ∀ j : ℕ,
        Integrable (fun ω => if (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0) P ∧
        ∫ ω, (if (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0) ∂P = 0 := by
      intro j
      set t₀ : ℝ≥0 := (j : ℝ≥0) * h
      have ht1 : ((j + 1 : ℕ) : ℝ≥0) * h = t₀ + h := by push_cast; ring
      set Δ : Ω → ℝ := fun ω => X (t₀ + h) ω - X t₀ ω
      have hΔ_ind : IndepFun Δ (pastOne X t₀) P := indepFun_inc_pastOne hpX t₀ h
      have hΔ_law : HasLaw Δ (gaussianReal 0 h) P := hasLaw_sub_add hpX t₀ h
      have hcs := hasLaw_cos_sin hΔ_law lam
      have hpast := aemeasurable_pastOne hpX t₀
      have hE := hτ_meas t₀
      let evX : (ℚ≥0 → ℝ) → ℝ := fun f => f (⌈(t₀ : ℝ)⌉₊ : ℚ≥0)
      have hev_meas : Measurable evX := measurable_pi_apply _
      have hev_eq : ∀ ω, evX (pastOne X t₀ ω) = X t₀ ω := fun ω =>
        (congrFun (eval_at_eq_pastOne X t₀) ω).symm
      set C0 : ℝ := Real.exp (lam ^ 2 * (t₀ : ℝ) / 2)
      set Ch : ℝ := Real.exp (lam ^ 2 * (h : ℝ) / 2)
      have hCh_cos : ∫ ω, (Ch * Real.cos (lam * Δ ω) - 1) ∂P = 0 := by
        have hint_c : Integrable (fun ω => Real.cos (lam * Δ ω)) P :=
          (integrable_const (1 : ℝ)).mono'
            ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
              hΔ_law.aemeasurable).aestronglyMeasurable
            (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
        rw [integral_sub (hint_c.const_mul Ch) (integrable_const 1), integral_const_mul, hcs.1]
        have hexp : Ch * Real.exp (-((h : ℝ) * lam ^ 2 / 2)) = 1 := by
          simp only [Ch, ← Real.exp_add]
          rw [show lam ^ 2 * (h : ℝ) / 2 + -((h : ℝ) * lam ^ 2 / 2) = 0 by ring, Real.exp_zero]
        simp [hexp]
      have hCh_sin : ∫ ω, (Ch * Real.sin (lam * Δ ω)) ∂P = 0 := by
        rw [integral_const_mul, hcs.2, mul_zero]
      have hint_Ac : Integrable (fun ω => Ch * Real.cos (lam * Δ ω) - 1) P := by
        refine (integrable_const (|Ch| + 1)).mono'
          (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.const_mul Ch |>.sub
            measurable_const).comp_aemeasurable hΔ_law.aemeasurable).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        calc |Ch * Real.cos (lam * Δ ω) - 1|
            ≤ |Ch * Real.cos (lam * Δ ω)| + 1 := by simpa using abs_sub (Ch * Real.cos (lam * Δ ω)) 1
          _ = |Ch| * |Real.cos (lam * Δ ω)| + 1 := by rw [abs_mul]
          _ ≤ |Ch| * 1 + 1 := by gcongr; exact Real.abs_cos_le_one _
          _ = |Ch| + 1 := by ring
      have hint_As : Integrable (fun ω => Ch * Real.sin (lam * Δ ω)) P := by
        refine (integrable_const |Ch|).mono'
          (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.const_mul Ch).comp_aemeasurable
            hΔ_law.aemeasurable).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul]
        calc |Ch| * |Real.sin (lam * Δ ω)| ≤ |Ch| * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = |Ch| := mul_one _
      have hg1_int : Integrable ((fun p => C0 * Real.cos (lam * evX p)) ∘ pastOne X t₀) P := by
        refine (integrable_const |C0|).mono'
          ((Real.continuous_cos.measurable.comp (measurable_const.mul hev_meas) |>.const_mul C0).comp_aemeasurable
            hpast).aestronglyMeasurable ?_
        filter_upwards with ω
        simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul]
        calc |C0| * |Real.cos (lam * evX (pastOne X t₀ ω))| ≤ |C0| * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ = |C0| := mul_one _
      have hg2_int : Integrable ((fun p => -(C0 * Real.sin (lam * evX p))) ∘ pastOne X t₀) P := by
        refine (integrable_const |C0|).mono'
          (((Real.continuous_sin.measurable.comp (measurable_const.mul hev_meas) |>.const_mul C0).neg).comp_aemeasurable
            hpast).aestronglyMeasurable ?_
        filter_upwards with ω
        simp only [Function.comp_apply, Real.norm_eq_abs, abs_neg, abs_mul]
        calc |C0| * |Real.sin (lam * evX (pastOne X t₀ ω))| ≤ |C0| * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = |C0| := mul_one _
      have hterm1 := integral_ind_mul_inc_eq_zero' hpast hS hE
        (g := fun p => C0 * Real.cos (lam * evX p))
        ((Real.continuous_cos.measurable.comp (measurable_const.mul hev_meas)).const_mul C0)
        hg1_int
        (A := fun ω => Ch * Real.cos (lam * Δ ω) - 1)
        (hΔ_ind.comp (((Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).const_mul Ch).sub
          measurable_const) measurable_id)
        hint_Ac hCh_cos
      have hterm2 := integral_ind_mul_inc_eq_zero' hpast hS hE
        (g := fun p => -(C0 * Real.sin (lam * evX p)))
        (((Real.continuous_sin.measurable.comp (measurable_const.mul hev_meas)).const_mul C0).neg)
        hg2_int
        (A := fun ω => Ch * Real.sin (lam * Δ ω))
        (hΔ_ind.comp ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).const_mul Ch)
          measurable_id)
        hint_As hCh_sin
      have halg : (fun ω => if (t₀ : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0) =
          fun ω =>
            ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
              (C0 * Real.cos (lam * evX (pastOne X t₀ ω))) * (Ch * Real.cos (lam * Δ ω) - 1)) ω) +
            ({ω | (t₀ : ℝ≥0∞) < τ ω}.indicator (fun ω =>
              (-(C0 * Real.sin (lam * evX (pastOne X t₀ ω)))) * (Ch * Real.sin (lam * Δ ω))) ω) := by
        ext ω
        by_cases hc : (t₀ : ℝ≥0∞) < τ ω
        · have hmem : ω ∈ {ω | (t₀ : ℝ≥0∞) < τ ω} := hc
          rw [if_pos hc, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          simp only [M, ht1, hev_eq ω, C0, Ch]
          have harg : lam * X (t₀ + h) ω = lam * X t₀ ω + lam * Δ ω := by simp only [Δ]; ring
          have ht₀R : (t₀ : ℝ) = (j : ℝ) * (h : ℝ) := by simp [t₀]
          have hexp : Real.exp (lam ^ 2 * (((j + 1 : ℕ) : ℝ) * (h : ℝ)) / 2) =
              Real.exp (lam ^ 2 * (t₀ : ℝ) / 2) * Real.exp (lam ^ 2 * (h : ℝ) / 2) := by
            rw [← Real.exp_add, ht₀R]; congr 1; push_cast; ring
          rw [hexp, harg, Real.cos_add, ht₀R]
          change Real.exp (lam ^ 2 * ((j : ℝ) * (h : ℝ)) / 2) * Real.exp (lam ^ 2 * (h : ℝ) / 2) *
              (Real.cos (lam * X t₀ ω) * Real.cos (lam * Δ ω) -
                Real.sin (lam * X t₀ ω) * Real.sin (lam * Δ ω)) -
            Real.exp (lam ^ 2 * ((j : ℝ) * (h : ℝ)) / 2) * Real.cos (lam * X t₀ ω) = _
          ring
        · have hmem : ω ∉ {ω | (t₀ : ℝ≥0∞) < τ ω} := hc
          rw [if_neg hc, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, add_zero]
      change Integrable (fun ω => if (t₀ : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0) P ∧
        ∫ ω, (if (t₀ : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0) ∂P = 0
      rw [halg]
      exact ⟨hterm1.1.add hterm2.1, by rw [integral_add hterm1.1 hterm2.1, hterm1.2, hterm2.2, add_zero]⟩
    have hM_int : Integrable (fun ω => M (σ ω) ω - M 0 ω) P := by
      have htel : (fun ω => M (σ ω) ω - M 0 ω) =
          fun ω => ∑ j ∈ Finset.range N,
            if (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0 := by
        ext ω; exact telescope_gridStop N h (τ ω) (fun j => M j ω)
      rw [htel]
      exact integrable_finsetSum _ fun j _ => (hstep j).1
    have hM_zero : ∫ ω, (M (σ ω) ω - M 0 ω) ∂P = 0 := by
      have htel : (fun ω => M (σ ω) ω - M 0 ω) =
          fun ω => ∑ j ∈ Finset.range N,
            if (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < τ ω then M (j + 1) ω - M j ω else 0 := by
        ext ω; exact telescope_gridStop N h (τ ω) (fun j => M j ω)
      rw [htel, integral_finsetSum _ fun j _ => (hstep j).1]
      exact Finset.sum_eq_zero fun j _ => (hstep j).2
    have hM0_ae : (fun ω => M 0 ω) =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hpX.eval_zero_ae_eq_zero] with ω h0
      simp [M, h0]
    have hMσ_int : Integrable (fun ω => M (σ ω) ω) P := by
      have := hM_int.add (integrable_const (1 : ℝ))
      refine this.congr ?_
      filter_upwards [hM0_ae] with ω h0
      simp only [Pi.add_apply, h0]; ring
    have hMσ_eq1 : ∫ ω, M (σ ω) ω ∂P = 1 := by
      have h1 : ∫ ω, (M (σ ω) ω - 1) ∂P = 0 := by
        rw [← hM_zero]; refine integral_congr_ae ?_
        filter_upwards [hM0_ae] with ω h0; simp [h0]
      rw [integral_sub hMσ_int (integrable_const 1)] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      linarith
    exact ⟨hMσ_int.aestronglyMeasurable, hMσ_eq1⟩
  -- Pass `N → ∞` with `h_n = t / (n + 1)` by ordinary bounded DCT!
  let hstep : ℕ → ℝ≥0 := fun n => t / ((n + 1 : ℕ) : ℝ≥0)
  let σ : ℕ → Ω → ℕ := fun n ω => gridStop (n + 1) (hstep n) (τ ω)
  let tgrid : ℕ → Ω → ℝ≥0 := fun n ω => (σ n ω : ℝ≥0) * hstep n
  have hNh : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ≥0) * hstep n) = t := fun n => by
    simp only [hstep]; exact mul_div_cancel₀ t (by positivity)
  have htgrid_le : ∀ n ω, (tgrid n ω : ℝ) ≤ (t : ℝ) := fun n ω => by
    have hle : (σ n ω : ℝ≥0) * hstep n ≤ ((n + 1 : ℕ) : ℝ≥0) * hstep n :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gridStop_le _ _ _)) zero_le
    rw [hNh n] at hle
    exact_mod_cast hle
  have htgrid_tend : ∀ ω, Tendsto (fun n => tgrid n ω) atTop (𝓝 (min (τ ω) (t : ℝ≥0∞)).toNNReal) := by
    intro ω
    set tlim : ℝ≥0 := (min (τ ω) (t : ℝ≥0∞)).toNNReal
    have htlim_eq : (tlim : ℝ≥0∞) = min (τ ω) (t : ℝ≥0∞) :=
      ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.coe_lt_top).ne
    have hbd : ∀ n, tlim ≤ tgrid n ω ∧ (tgrid n ω : ℝ) ≤ (tlim : ℝ) + (t : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hgb := gridStop_bounds (n + 1) (hstep n) (τ ω)
      rw [hNh n, ← htlim_eq] at hgb
      constructor
      · exact_mod_cast hgb.1
      · have h2 : (tgrid n ω : ℝ≥0) ≤ tlim + hstep n := by
          have := hgb.2; rw [← ENNReal.coe_add] at this; exact_mod_cast this
        simpa [hstep] using (show (tgrid n ω : ℝ) ≤ (tlim : ℝ) + (hstep n : ℝ) by exact_mod_cast h2)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / ε)
    refine ⟨M, fun n hn => ?_⟩
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hbd n).1))]
    have h1 : (tgrid n ω : ℝ) - (tlim : ℝ) ≤ (t : ℝ) / ((n : ℝ) + 1) := by linarith [(hbd n).2]
    have h2 : (t : ℝ) / ((n : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hn' : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have : (t : ℝ) / ε < (n : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at this
    linarith
  have hDCT : Tendsto (fun n => ∫ ω, Real.exp (lam ^ 2 * (tgrid n ω : ℝ) / 2) *
        Real.cos (lam * X (tgrid n ω) ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (lam ^ 2 * ((min (τ ω) (t : ℝ≥0∞)).toNNReal : ℝ) / 2) *
        Real.cos (lam * X (min (τ ω) (t : ℝ≥0∞)).toNNReal ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (lam ^ 2 * (t : ℝ) / 2))
      (fun n => (hgrid (n + 1) (hstep n)).1)
      (integrable_const _)
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (lam ^ 2 * (tgrid n ω : ℝ) / 2) * |Real.cos (lam * X (tgrid n ω) ω)|
            ≤ Real.exp (lam ^ 2 * (t : ℝ) / 2) * 1 := by
              gcongr
              · exact htgrid_le n ω
              · exact Real.abs_cos_le_one _
          _ = Real.exp (lam ^ 2 * (t : ℝ) / 2) := mul_one _) ?_
    filter_upwards [hX.cont] with ω hc
    have hcf : Continuous fun s : ℝ≥0 =>
        Real.exp (lam ^ 2 * (s : ℝ) / 2) * Real.cos (lam * X s ω) :=
      (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).div_const 2)).mul
        (Real.continuous_cos.comp (continuous_const.mul hc))
    exact (hcf.tendsto _).comp (htgrid_tend ω)
  have hconst : (fun n => ∫ ω, Real.exp (lam ^ 2 * (tgrid n ω : ℝ) / 2) *
        Real.cos (lam * X (tgrid n ω) ω) ∂P) = fun _ => (1 : ℝ) :=
    funext fun n => (hgrid (n + 1) (hstep n)).2
  rw [hconst] at hDCT
  have hstop_eq1 : ∫ ω, Real.exp (lam ^ 2 * ((min (τ ω) (t : ℝ≥0∞)).toNNReal : ℝ) / 2) *
        Real.cos (lam * X (min (τ ω) (t : ℝ≥0∞)).toNNReal ω) ∂P = 1 :=
    tendsto_nhds_unique hDCT tendsto_const_nhds
  -- On `τ ω ≤ t`, `|X (τ ω).toNNReal ω| = 1`, so `cos (lam * X ...) = 0`!
  have hcos_pm1 : ∀ x : ℝ, |x| = 1 → Real.cos (lam * x) = 0 := by
    intro x hx
    have hcases : x = 1 ∨ x = -1 := abs_eq (by norm_num) |>.mp hx
    rcases hcases with rfl | rfl
    · rw [mul_one]
      have harg : lam = (k : ℝ) * Real.pi + Real.pi / 2 := by simp only [lam]; ring
      rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    · rw [mul_neg, mul_one, Real.cos_neg]
      have harg : lam = (k : ℝ) * Real.pi + Real.pi / 2 := by simp only [lam]; ring
      rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hae_split :
      (fun ω => Real.exp (lam ^ 2 * ((min (τ ω) (t : ℝ≥0∞)).toNNReal : ℝ) / 2) *
        Real.cos (lam * X (min (τ ω) (t : ℝ≥0∞)).toNNReal ω)) =ᵐ[P]
      fun ω => Real.exp (lam ^ 2 * (t : ℝ) / 2) *
        (if (t : ℝ≥0∞) < τ ω then Real.cos (lam * X t ω) else 0) := by
    filter_upwards [hX.cont, hpX.eval_zero_ae_eq_zero] with ω hc h0
    by_cases hgt : (t : ℝ≥0∞) < τ ω
    · have hmin : min (τ ω) (t : ℝ≥0∞) = (t : ℝ≥0∞) := min_eq_right (le_of_lt hgt)
      simp [hgt, hmin]
    · have hle : τ ω ≤ (t : ℝ≥0∞) := not_lt.mp hgt
      have hmin : min (τ ω) (t : ℝ≥0∞) = τ ω := min_eq_left hle
      have hlt_top : τ ω < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
      have habs : |X (τ ω).toNNReal ω| = 1 := pathHit_abs_eq_one_of_lt_top hc h0 hlt_top
      rw [if_neg hgt, mul_zero, hmin, hcos_pm1 _ habs, mul_zero]
  rw [integral_congr_ae hae_split, integral_const_mul] at hstop_eq1
  have hmul := congrArg (fun z => Real.exp (-(lam ^ 2 * (t : ℝ) / 2)) * z) hstop_eq1
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-! # Part 3: Abel Square-Wave, Heat Survival Series, and Layer-Cake Fubini -/

/-! ## Section 1: Abel square-wave identity -/

lemma geom_cos_tsum {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * Real.cos ((2 * (k : ℝ) + 1) * θ) * s ^ (2 * k))
      (((1 + s ^ 2) * Real.cos θ) / ((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2)) := by
  let z : ℂ := -((s ^ 2 : ℝ) : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    have harg : 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show ‖z‖ = |s ^ 2| * ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ by
      simp only [z, harg, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]]
    rw [Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (sq_nonneg s)]
    nlinarith
  have hgeom : HasSum (fun k : ℕ => Complex.exp ((θ : ℂ) * Complex.I) * z ^ k)
      (Complex.exp ((θ : ℂ) * Complex.I) * (1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hz_norm).mul_left _
  have hre := Complex.reCLM.hasSum hgeom
  have hterm : ∀ k : ℕ,
      (Complex.exp ((θ : ℂ) * Complex.I) * z ^ k).re =
        (-1 : ℝ) ^ k * Real.cos ((2 * (k : ℝ) + 1) * θ) * s ^ (2 * k) := by
    intro k
    have hzpow : z ^ k = (((-1 : ℝ) ^ k * s ^ (2 * k) : ℝ) : ℂ) *
        Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      calc z ^ k = (-((s ^ 2 : ℝ) : ℂ)) ^ k * (Complex.exp (2 * (θ : ℂ) * Complex.I)) ^ k :=
            mul_pow _ _ k
        _ = ((-1 : ℂ) ^ k * ((s ^ 2 : ℝ) : ℂ) ^ k) * Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) := by
            rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
        _ = (((-1 : ℝ) ^ k * s ^ (2 * k) : ℝ) : ℂ) *
              Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.ofReal_pow, ← pow_mul]
            push_cast
            congr 2; ring
    rw [hzpow, show Complex.exp ((θ : ℂ) * Complex.I) *
        ((((-1 : ℝ) ^ k * s ^ (2 * k) : ℝ) : ℂ) *
          Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
        (((-1 : ℝ) ^ k * s ^ (2 * k) : ℝ) : ℂ) *
          Complex.exp ((((2 * (k : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) by
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hsum_re : (Complex.exp ((θ : ℂ) * Complex.I) * (1 - z)⁻¹).re =
      ((1 + s ^ 2) * Real.cos θ) / ((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2) := by
    have hden_pos : 0 < (1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 := by
      have h1 : 0 < (1 - s ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
      have h2 : 0 ≤ 4 * s ^ 2 * Real.cos θ ^ 2 := by positivity
      linarith
    have h1mz : 1 - z = 1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      simp only [z]; push_cast; ring_nf
    set w : ℂ := 1 - z
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 : z = 1 := sub_eq_zero.mp h0 |>.symm
      rw [h1, norm_one] at hz_norm
      exact lt_irrefl 1 hz_norm
    have hprod : w * (1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I)) =
        (((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
      rw [show w = 1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) from h1mz]
      have hexp_inv : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have : ((2 * θ : ℝ) : ℂ) * Complex.I + ((-(2 * θ) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
      have hexp_sum : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) = ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      calc (1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) *
            (1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I))
          = 1 + ((s ^ 2 : ℝ) : ℂ) * (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) +
              Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I)) +
            ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) *
              (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = 1 + ((s ^ 2 : ℝ) : ℂ) * ((2 * Real.cos (2 * θ) : ℝ) : ℂ) +
            ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) * 1 := by rw [hexp_sum, hexp_inv]
        _ = (((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
            rw [hcos2]; push_cast; ring
    have hinv : w⁻¹ =
        (1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I)) /
          (((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
      have hd_ne : (((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hden_pos.ne'
      rw [eq_div_iff hd_ne, inv_mul_eq_iff_eq_mul₀ hw_ne, eq_comm]
      exact hprod
    have hnum : Complex.exp ((θ : ℂ) * Complex.I) *
        (1 + ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((θ : ℂ) * Complex.I) +
          ((s ^ 2 : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)),
        mul_assoc, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [show (1 - z)⁻¹ = w⁻¹ from rfl, hinv, ← mul_div_assoc, hnum, div_eq_mul_inv,
      ← Complex.ofReal_inv]
    have hre1 : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hre2 : (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re = Real.cos θ := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      hre1, hre2, mul_zero, sub_zero, zero_mul]
    rw [div_eq_mul_inv]; ring
  convert hre using 1
  · ext k; exact (hterm k).symm
  · exact hsum_re.symm

lemma hasDerivAt_half_arctan_abel (θ : ℝ) {s : ℝ} (hs : s ^ 2 ≠ 1) :
    HasDerivAt (fun x => (1 / 2 : ℝ) * Real.arctan (2 * x * Real.cos θ / (1 - x ^ 2)))
      (((1 + s ^ 2) * Real.cos θ) / ((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2)) s := by
  have hden : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hnum_d : HasDerivAt (fun x => 2 * x * Real.cos θ) (2 * Real.cos θ) s := by
    have := ((hasDerivAt_id s).const_mul 2).mul_const (Real.cos θ)
    simpa [mul_assoc] using this
  have hden_d : HasDerivAt (fun x => 1 - x ^ 2) (-(2 * s)) s := by
    have h2 : HasDerivAt (fun x => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hsub := (hasDerivAt_const s (1 : ℝ)).sub h2
    rw [zero_sub] at hsub
    exact hsub
  have hq : HasDerivAt (fun x => 2 * x * Real.cos θ / (1 - x ^ 2))
      ((2 * Real.cos θ * (1 - s ^ 2) - 2 * s * Real.cos θ * (-(2 * s))) / (1 - s ^ 2) ^ 2) s :=
    hnum_d.div hden_d hden
  have ha := (hq.arctan).const_mul (1 / 2 : ℝ)
  have hval :
      (1 / 2 : ℝ) * (1 / (1 + (2 * s * Real.cos θ / (1 - s ^ 2)) ^ 2) *
        ((2 * Real.cos θ * (1 - s ^ 2) - 2 * s * Real.cos θ * -(2 * s)) / (1 - s ^ 2) ^ 2)) =
      ((1 + s ^ 2) * Real.cos θ) / ((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2) := by
    have hpos : (1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 ≠ 0 := by
      have h1 : 0 < (1 - s ^ 2) ^ 2 := sq_pos_of_ne_zero hden
      have h2 : 0 ≤ 4 * s ^ 2 * Real.cos θ ^ 2 := by positivity
      linarith
    field_simp [hden, hpos]
    ring
  rw [← hval]
  exact ha

/-- Exact Abel square-wave identity for all `0 ≤ r < 1` and `θ : ℝ`. -/
lemma abel_square_wave {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (4 / Real.pi) * ∑' k : ℕ, r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.cos ((2 * (k : ℝ) + 1) * θ) =
      (2 / Real.pi) * Real.arctan (2 * r * Real.cos θ / (1 - r ^ 2)) := by
  have hkey : ∑' k : ℕ, r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
      Real.cos ((2 * (k : ℝ) + 1) * θ) =
      (1 / 2 : ℝ) * Real.arctan (2 * r * Real.cos θ / (1 - r ^ 2)) := by
    let g : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.arctan (2 * x * Real.cos θ / (1 - x ^ 2))
    let g' : ℝ → ℝ := fun s =>
      ((1 + s ^ 2) * Real.cos θ) / ((1 - s ^ 2) ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2)
    have hFTC : ∫ s in (0 : ℝ)..r, g' s = g r - g 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) ?_
      · rw [Set.uIcc_of_le hr0] at hs
        have hne : s ^ 2 ≠ 1 := by nlinarith [hs.1, hs.2]
        exact hasDerivAt_half_arctan_abel θ hne
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hr0]
        refine ContinuousOn.div ?_ ?_ (fun s hs => ?_)
        · fun_prop
        · fun_prop
        · have h1 : 0 < (1 - s ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [hs.1, hs.2])
          have h2 : 0 ≤ 4 * s ^ 2 * Real.cos θ ^ 2 := by positivity
          linarith
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hFTC
    -- Rewrite `∫ s in 0..r, g' s` via `integral_tsum` over `Ioc 0 r`.
    let f : ℕ → ℝ → ℝ := fun k s => (-1 : ℝ) ^ k * Real.cos ((2 * (k : ℝ) + 1) * θ) * s ^ (2 * k)
    have hsum_eq : ∀ s ∈ Set.Ioc (0 : ℝ) r, g' s = ∑' k : ℕ, f k s := fun s hs =>
      (geom_cos_tsum (le_of_lt hs.1) (lt_of_le_of_lt hs.2 hr1) θ).tsum_eq.symm
    have hint_tsum : ∫ s in Set.Ioc (0 : ℝ) r, ∑' k : ℕ, f k s =
        ∑' k : ℕ, ∫ s in Set.Ioc (0 : ℝ) r, f k s := by
      refine integral_tsum (fun k => (by fun_prop : Continuous (f k)).aestronglyMeasurable) ?_
      have hbd : ∀ k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) r, ‖f k s‖ₑ ≤
          ENNReal.ofReal (r * (r ^ 2) ^ k) := by
        intro k
        calc ∫⁻ s in Set.Ioc (0 : ℝ) r, ‖f k s‖ₑ
            ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) r, ENNReal.ofReal ((r ^ 2) ^ k) := by
              refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
              rw [← ofReal_norm, Real.norm_eq_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : |f k s| ≤ s ^ (2 * k) := by
                simp only [f, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (pow_nonneg (le_of_lt hs.1) _)]
                calc |Real.cos ((2 * (k : ℝ) + 1) * θ)| * s ^ (2 * k)
                    ≤ 1 * s ^ (2 * k) := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
                      (pow_nonneg (le_of_lt hs.1) _)
                  _ = s ^ (2 * k) := one_mul _
              have h2 : s ^ (2 * k) ≤ (r ^ 2) ^ k := by
                rw [← pow_mul]
                exact pow_le_pow_left₀ (le_of_lt hs.1) hs.2 (2 * k)
              exact le_trans h1 h2
          _ = ENNReal.ofReal ((r ^ 2) ^ k) * volume (Set.Ioc (0 : ℝ) r) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (r * (r ^ 2) ^ k) := by
              rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (pow_nonneg (sq_nonneg r) _),
                mul_comm]
      have hsumm : Summable (fun k : ℕ => r * (r ^ 2) ^ k) :=
        (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left r
      have hlt : ∑' k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) r, ‖f k s‖ₑ < ⊤ :=
        calc ∑' k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) r, ‖f k s‖ₑ
            ≤ ∑' k : ℕ, ENNReal.ofReal (r * (r ^ 2) ^ k) := ENNReal.tsum_le_tsum hbd
          _ = ENNReal.ofReal (∑' k : ℕ, r * (r ^ 2) ^ k) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact hlt.ne
    have hterm_int : ∀ k : ℕ, ∫ s in Set.Ioc (0 : ℝ) r, f k s =
        r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * Real.cos ((2 * (k : ℝ) + 1) * θ) := by
      intro k
      rw [← intervalIntegral.integral_of_le hr0]
      simp only [f, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero]
      push_cast; ring
    rw [intervalIntegral.integral_of_le hr0, setIntegral_congr_fun measurableSet_Ioc hsum_eq,
      hint_tsum] at hFTC
    simp_rw [hterm_int] at hFTC
    exact hFTC
  rw [hkey]; ring

/-! ## Section 2: 1D heat survival series for `hitting1D` -/

lemma summable_exp_odd_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2))) := by
  let c : ℝ := Real.pi ^ 2 * t / 8
  have hc : 0 < c := by positivity
  have hgeom : Summable (fun k : ℕ => (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hsq : (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  have h1 : (k : ℝ) * c ≤ ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2 := by
    have : ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2 = (2 * (k : ℝ) + 1) ^ 2 * c := by
      simp only [c]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsq hc.le
  linarith

/-- Exact 1D survival probability formula for `hitting1D X` at any `t > 0`. -/
lemma prob_hitting1D_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    {t : ℝ≥0} (ht : 0 < t) :
    (P {ω | (t : ℝ≥0∞) < hitting1D X ω}).toReal =
      (4 / Real.pi) * ∑' k : ℕ, ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2)) := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set τ := hitting1D X
  -- For any `r ∈ (0, 1)`, compute `∫ 1_{t < τ} * (2/π) * arctan(2 r cos(π X t / 2) / (1 - r^2))`.
  have habel_int : ∀ r : ℝ, 0 ≤ r → r < 1 →
      AEStronglyMeasurable (fun ω =>
        if (t : ℝ≥0∞) < τ ω then
          (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * X t ω) / (1 - r ^ 2))
        else 0) P ∧
      ∫ ω, (if (t : ℝ≥0∞) < τ ω then
          (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * X t ω) / (1 - r ^ 2))
        else 0) ∂P =
        (4 / Real.pi) * ∑' k : ℕ, r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2)) := by
    intro r hr0 hr1
    let g : ℕ → Ω → ℝ := fun k ω =>
      (4 / Real.pi) * (r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))) *
        (if (t : ℝ≥0∞) < τ ω then
          Real.cos (((2 * (k : ℝ) + 1) * Real.pi / 2) * X t ω)
        else 0)
    have hE : {ω | (t : ℝ≥0∞) < τ ω} =ᵐ[P] pastOne X t ⁻¹' hitSet1Dᶜ := by
      filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
      change ((t : ℝ≥0∞) < τ ω) = (pastOne X t ω ∉ hitSet1D)
      rw [← not_le]
      exact propext (pathHit_le_iff_mem_hitSet1D hc h0 t).not
    have hg_meas : ∀ k, AEStronglyMeasurable (g k) P := by
      intro k
      let evX : (ℚ≥0 → ℝ) → ℝ := fun f => f (⌈(t : ℝ)⌉₊ : ℚ≥0)
      let c : ℝ := (4 / Real.pi) * (r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)))
      let H : (ℚ≥0 → ℝ) → ℝ := hitSet1Dᶜ.indicator
        (fun p => c * Real.cos (((2 * (k : ℝ) + 1) * Real.pi / 2) * evX p))
      have hH_meas : Measurable H :=
        ((Real.continuous_cos.measurable.comp (measurable_const.mul (measurable_pi_apply _))).const_mul c).indicator
          measurableSet_hitSet1D.compl
      refine (hH_meas.comp_aemeasurable (aemeasurable_pastOne hX.toIsPreBrownianReal t)).aestronglyMeasurable.congr ?_
      filter_upwards [hE] with ω hω
      have hiff : (t : ℝ≥0∞) < τ ω ↔ pastOne X t ω ∈ hitSet1Dᶜ := by
        change {ω | (t : ℝ≥0∞) < τ ω} ω ↔ (pastOne X t ⁻¹' hitSet1Dᶜ) ω
        rw [hω]
      have hev : evX (pastOne X t ω) = X t ω := (congrFun (eval_at_eq_pastOne X t) ω).symm
      by_cases hc : (t : ℝ≥0∞) < τ ω
      · simp [H, g, c, hev, hc, Set.indicator_of_mem (hiff.mp hc)]
      · simp [H, g, c, hc, Set.indicator_of_notMem (fun hh => hc (hiff.mpr hh))]
    have hpt : ∀ ω, ∑' k : ℕ, g k ω =
        if (t : ℝ≥0∞) < τ ω then
          (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * X t ω) / (1 - r ^ 2))
        else 0 := by
      intro ω
      by_cases hc : (t : ℝ≥0∞) < τ ω
      · simp only [g, hc, ↓reduceIte]
        have harg : ∀ k : ℕ, ((2 * (k : ℝ) + 1) * Real.pi / 2) * X t ω =
            (2 * (k : ℝ) + 1) * (Real.pi / 2 * X t ω) := fun k => by ring
        simp_rw [harg, mul_assoc, tsum_mul_left]
        simpa [mul_assoc] using abel_square_wave hr0 hr1 (Real.pi / 2 * X t ω)
      · simp [g, hc]
    have hnorm_sum : ∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P ≠ ⊤ := by
      have hbd : ∀ k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P ≤ ENNReal.ofReal ((4 / Real.pi) * r ^ (2 * k + 1)) := by
        intro k
        calc ∫⁻ ω, ‖g k ω‖ₑ ∂P
            ≤ ∫⁻ _ω, ENNReal.ofReal ((4 / Real.pi) * r ^ (2 * k + 1)) ∂P := by
              refine lintegral_mono fun ω => ?_
              rw [← ofReal_norm, Real.norm_eq_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpi : 0 < (4 / Real.pi) := by positivity
              have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
              have hcos : |if (t : ℝ≥0∞) < τ ω then
                  Real.cos (((2 * (k : ℝ) + 1) * Real.pi / 2) * X t ω) else 0| ≤ 1 := by
                split_ifs
                · exact Real.abs_cos_le_one _
                · norm_num
              have habs : |g k ω| = (4 / Real.pi) * r ^ (2 * k + 1) * (1 / (2 * (k : ℝ) + 1)) *
                  |if (t : ℝ≥0∞) < τ ω then
                    Real.cos (((2 * (k : ℝ) + 1) * Real.pi / 2) * X t ω) else 0| := by
                simp only [g, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
                  abs_of_pos hpi, abs_of_nonneg (pow_nonneg hr0 _),
                  abs_of_pos (show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity)]
                ring
              rw [habs]
              have hdiv1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; exact hden
              calc (4 / Real.pi) * r ^ (2 * k + 1) * (1 / (2 * (k : ℝ) + 1)) *
                    |if (t : ℝ≥0∞) < τ ω then
                      Real.cos (((2 * (k : ℝ) + 1) * Real.pi / 2) * X t ω) else 0|
                  ≤ (4 / Real.pi) * r ^ (2 * k + 1) * 1 * 1 := by gcongr
                _ = (4 / Real.pi) * r ^ (2 * k + 1) := by ring
          _ = ENNReal.ofReal ((4 / Real.pi) * r ^ (2 * k + 1)) := by simp
      have hsumm : Summable (fun k : ℕ => (4 / Real.pi) * r ^ (2 * k + 1)) := by
        have h1 : (fun k : ℕ => (4 / Real.pi) * r ^ (2 * k + 1)) =
            fun k => ((4 / Real.pi) * r) * (r ^ 2) ^ k := by
          ext k; rw [pow_add, pow_one, pow_mul]; ring
        rw [h1]
        exact (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left _
      have hlt : ∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P < ⊤ :=
        calc ∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P
            ≤ ∑' k : ℕ, ENNReal.ofReal ((4 / Real.pi) * r ^ (2 * k + 1)) := ENNReal.tsum_le_tsum hbd
          _ = ENNReal.ofReal (∑' k : ℕ, (4 / Real.pi) * r ^ (2 * k + 1)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact hlt.ne
    have hmeas_sum : AEStronglyMeasurable (fun ω =>
        if (t : ℝ≥0∞) < τ ω then
          (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * X t ω) / (1 - r ^ 2))
        else 0) P := by
      let evX : (ℚ≥0 → ℝ) → ℝ := fun f => f (⌈(t : ℝ)⌉₊ : ℚ≥0)
      let H : (ℚ≥0 → ℝ) → ℝ := hitSet1Dᶜ.indicator fun p =>
        (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * evX p) / (1 - r ^ 2))
      have hH_meas : Measurable H := by
        refine Measurable.indicator ?_ measurableSet_hitSet1D.compl
        exact measurable_const.mul (Real.continuous_arctan.measurable.comp
          (((measurable_const.mul (Real.continuous_cos.measurable.comp
            (measurable_const.mul (measurable_pi_apply _))))).div_const (1 - r ^ 2)))
      refine (hH_meas.comp_aemeasurable (aemeasurable_pastOne hX.toIsPreBrownianReal t)).aestronglyMeasurable.congr ?_
      filter_upwards [hE] with ω hω
      have hiff : (t : ℝ≥0∞) < τ ω ↔ pastOne X t ω ∈ hitSet1Dᶜ := by
        change {ω | (t : ℝ≥0∞) < τ ω} ω ↔ (pastOne X t ⁻¹' hitSet1Dᶜ) ω
        rw [hω]
      have hev : evX (pastOne X t ω) = X t ω := (congrFun (eval_at_eq_pastOne X t) ω).symm
      by_cases hc : (t : ℝ≥0∞) < τ ω
      · simp [H, hev, hc, Set.indicator_of_mem (hiff.mp hc)]
      · simp [H, hc, Set.indicator_of_notMem (fun hh => hc (hiff.mpr hh))]
    refine ⟨hmeas_sum, ?_⟩
    have hint := integral_tsum hg_meas hnorm_sum
    simp_rw [hpt] at hint
    rw [hint]
    have hterm : ∀ k : ℕ, ∫ ω, g k ω ∂P =
        (4 / Real.pi) * (r ^ (2 * k + 1) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2))) := by
      intro k
      simp only [g, integral_const_mul]
      rw [integral_ind_cos_hitting1D hX t k]
      ring
    simp_rw [hterm, tsum_mul_left]
  -- Take `r_n = 1 - 1 / (n + 2) → 1⁻` and apply DCT on both sides!
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_0 : ∀ n, 0 ≤ rn n := fun n => by
    simp only [rn]
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hrn_1 : ∀ n, rn n < 1 := fun n => by
    simp only [rn]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hrn_tend : Tendsto rn atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      convert h2 using 1
      ext n; simp only [Function.comp_apply]; push_cast; ring
    simpa [rn] using tendsto_const_nhds.sub hdiv
  have hLHS : Tendsto (fun n => ∫ ω, (if (t : ℝ≥0∞) < τ ω then
        (2 / Real.pi) * Real.arctan (2 * rn n * Real.cos (Real.pi / 2 * X t ω) / (1 - rn n ^ 2))
      else 0) ∂P) atTop
      (𝓝 (∫ ω, (if (t : ℝ≥0∞) < τ ω then (1 : ℝ) else 0) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (habel_int (rn n) (hrn_0 n) (hrn_1 n)).1) (integrable_const 1)
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 / Real.pi by positivity)]
          set arg := 2 * rn n * Real.cos (Real.pi / 2 * X t ω) / (1 - rn n ^ 2)
          have hat : |Real.arctan arg| ≤ Real.pi / 2 := by
            rw [abs_le]
            exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan _), le_of_lt (Real.arctan_lt_pi_div_two _)⟩
          calc (2 / Real.pi) * |Real.arctan arg| ≤ (2 / Real.pi) * (Real.pi / 2) := by gcongr
            _ = 1 := by field_simp
        · simp) ?_
    filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
    by_cases hgt : (t : ℝ≥0∞) < τ ω
    · simp only [hgt, ↓reduceIte]
      have habs : |X t ω| < 1 := pathHit_abs_lt_one_of_lt hc h0 hgt
      have hcos_pos : 0 < Real.cos (Real.pi / 2 * X t ω) := by
        apply Real.cos_pos_of_mem_Ioo
        rcases abs_lt.mp habs with ⟨h1, h2⟩
        constructor <;> nlinarith [Real.pi_pos]
      have harg_atTop : Tendsto (fun n => 2 * rn n * Real.cos (Real.pi / 2 * X t ω) / (1 - rn n ^ 2))
          atTop atTop := by
        have hnum : Tendsto (fun n => 2 * rn n * Real.cos (Real.pi / 2 * X t ω)) atTop
            (𝓝 (2 * 1 * Real.cos (Real.pi / 2 * X t ω))) :=
          ((tendsto_const_nhds.mul hrn_tend).mul tendsto_const_nhds)
        have hden0 : Tendsto (fun n => 1 - rn n ^ 2) atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n => ?_⟩
          · have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hrn_tend.pow 2)
            simpa using this
          · simp only [Set.mem_Ioi]; nlinarith [hrn_0 n, hrn_1 n]
        have hinv := tendsto_inv_nhdsGT_zero.comp hden0
        have hnum_pos : 0 < 2 * 1 * Real.cos (Real.pi / 2 * X t ω) := by positivity
        simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop hnum_pos hnum hinv
      have harctan : Tendsto (fun n => Real.arctan (2 * rn n * Real.cos (Real.pi / 2 * X t ω) / (1 - rn n ^ 2)))
          atTop (𝓝 (Real.pi / 2)) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg_atTop
      have hmul := harctan.const_mul (2 / Real.pi)
      have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp
      rwa [h1] at hmul
    · simp [hgt]
  have hRHS : Tendsto (fun n => (4 / Real.pi) * ∑' k : ℕ, rn n ^ (2 * k + 1) *
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2))) atTop
      (𝓝 ((4 / Real.pi) * ∑' k : ℕ, ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2)))) := by
    apply Tendsto.const_mul
    refine tendsto_tsum_of_dominated_convergence (summable_exp_odd_sq htR) (fun k => ?_) ?_
    · have hp : Tendsto (fun n => rn n ^ (2 * k + 1)) atTop (𝓝 (1 ^ (2 * k + 1))) :=
        hrn_tend.pow (2 * k + 1)
      simp only [one_pow] at hp
      simpa using (hp.mul tendsto_const_nhds).mul tendsto_const_nhds
    · refine Eventually.of_forall fun n k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (hrn_0 n),
        abs_of_pos (show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity),
        abs_of_pos (Real.exp_pos _)]
      have h1 : rn n ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (hrn_0 n) (hrn_1 n).le
      have h2 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc rn n ^ (2 * k + 1) * (1 / (2 * (k : ℝ) + 1)) *
            Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2))
          ≤ 1 * 1 * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2)) := by
            gcongr
        _ = Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2)) := by ring
  have heq_seq : (fun n => ∫ ω, (if (t : ℝ≥0∞) < τ ω then
        (2 / Real.pi) * Real.arctan (2 * rn n * Real.cos (Real.pi / 2 * X t ω) / (1 - rn n ^ 2))
      else 0) ∂P) =
      fun n => (4 / Real.pi) * ∑' k : ℕ, rn n ^ (2 * k + 1) *
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2)) :=
    funext fun n => (habel_int (rn n) (hrn_0 n) (hrn_1 n)).2
  rw [heq_seq] at hLHS
  have hprob : ∫ ω, (if (t : ℝ≥0∞) < τ ω then (1 : ℝ) else 0) ∂P = (P {ω | (t : ℝ≥0∞) < τ ω}).toReal := by
    have hE : {ω | (t : ℝ≥0∞) < τ ω} =ᵐ[P] pastOne X t ⁻¹' hitSet1Dᶜ := by
      filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
      change ((t : ℝ≥0∞) < τ ω) = (pastOne X t ω ∉ hitSet1D)
      rw [← not_le]
      exact propext (pathHit_le_iff_mem_hitSet1D hc h0 t).not
    have hfn : (fun ω => if (t : ℝ≥0∞) < τ ω then (1 : ℝ) else 0) =ᵐ[P]
        (fun ω => hitSet1Dᶜ.indicator (fun _ => (1 : ℝ)) (pastOne X t ω)) := by
      filter_upwards [hE] with ω hω
      have hiff : (t : ℝ≥0∞) < τ ω ↔ pastOne X t ω ∈ hitSet1Dᶜ := by
        change {ω | (t : ℝ≥0∞) < τ ω} ω ↔ (pastOne X t ⁻¹' hitSet1Dᶜ) ω
        rw [hω]
      by_cases hc : (t : ℝ≥0∞) < τ ω
      · rw [if_pos hc, Set.indicator_of_mem (hiff.mp hc)]
      · rw [if_neg hc, Set.indicator_of_notMem (fun hh => hc (hiff.mpr hh))]
    rw [integral_congr_ae hfn, measure_congr hE]
    have hmeas_ind : Measurable (hitSet1Dᶜ.indicator (fun _ : ℚ≥0 → ℝ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_hitSet1D.compl
    have hpast := aemeasurable_pastOne hX.toIsPreBrownianReal t
    rw [← integral_map hpast hmeas_ind.aestronglyMeasurable,
      integral_indicator_const _ measurableSet_hitSet1D.compl, smul_eq_mul, mul_one,
      Measure.real, Measure.map_apply_of_aemeasurable hpast measurableSet_hitSet1D.compl]
  rw [← hprob]
  exact tendsto_nhds_unique hLHS hRHS

/-! ## Section 3: Layer-cake and absolute Fubini for Clause 4 (`ρ = 0`) -/

lemma integrableOn_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi (0 : ℝ)) volume := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0

lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) = 1 / c := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t => -(Real.exp (-(c * t)) / c)) (Real.exp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -(c * t)) (-c) x := by
      have hlin : HasDerivAt (fun t => (-c) * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      have heq : (fun t => -(c * t)) = fun t => (-c) * t := by ext t; ring
      rwa [heq]
    have h2 := (h1.exp.div_const c).neg
    have hval : -(Real.exp (-(c * x)) * -c / c) = Real.exp (-(c * x)) := by
      field_simp [hc.ne']
    rwa [hval] at h2
  have hlimInf : Tendsto (fun t => -(Real.exp (-(c * t)) / c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -(c * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
    have h2 := (Real.tendsto_exp_atBot.comp h1).div_const c |>.neg
    simpa using h2
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul hc) hlimInf
  simpa using hint

lemma summable_inv_odd_sq :
    Summable (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) := by
  have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h1 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    have heq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) = (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) ∘ Nat.succ := by
      ext k; simp only [Function.comp_apply, Nat.cast_succ]
    rw [heq]; exact h1
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h2
  gcongr
  linarith

lemma independent_mean_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    (∫⁻ ω, OMA.S_mo_91179.hitting X Z 0 ω ∂P).toReal = OMA.S_mo_91179.independentMean := by
  set τ := OMA.S_mo_91179.hitting X Z 0
  have hbd := hitting_bounds_and_abs_one hX hZ hXZ (ρ := 0) (by norm_num)
  have hmean_lt_top : ∫⁻ ω, τ ω ∂P < ⊤ := lt_of_le_of_lt hbd.2.1 ENNReal.one_lt_top
  have hfin : ∀ᵐ ω ∂P, τ ω < ⊤ := ae_lt_top' (aemeasurable_hitting hX hZ 0) hmean_lt_top.ne
  -- Layer-cake: `∫⁻ τ = ∫⁻ t in Ioi 0, P {ω | t < (τ ω).toReal}`.
  let f : Ω → ℝ := fun ω => (τ ω).toReal
  have hf_meas : AEMeasurable f P := ENNReal.measurable_toReal.comp_aemeasurable (aemeasurable_hitting hX hZ 0)
  have hf_nn : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω => ENNReal.toReal_nonneg
  have hofReal : (fun ω => ENNReal.ofReal (f ω)) =ᵐ[P] τ := by
    filter_upwards [hfin] with ω hlt
    exact ENNReal.ofReal_toReal hlt.ne
  have hlayer : ∫⁻ ω, τ ω ∂P = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < f ω} := by
    rw [← lintegral_congr_ae hofReal]
    exact lintegral_eq_lintegral_meas_lt P hf_nn hf_meas
  have hmeas_eq : ∀ t : ℝ, 0 < t →
      P {ω | t < f ω} = P {ω | (t.toNNReal : ℝ≥0∞) < τ ω} := by
    intro t ht
    refine measure_congr ?_
    filter_upwards [hfin] with ω hlt
    change (t < (τ ω).toReal) = (ENNReal.ofReal t < τ ω)
    exact propext ⟨fun h => by rw [← ENNReal.ofReal_toReal hlt.ne]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht h)).mpr h,
      fun h => by
        rw [← ENNReal.ofReal_toReal hlt.ne] at h
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp h⟩
  have hprob_t : ∀ t : ℝ, 0 < t →
      (P {ω | t < f ω}).toReal =
        (16 / Real.pi ^ 2) * ∑' ij : ℕ × ℕ,
          let a := 2 * (ij.1 : ℝ) + 1
          let b := 2 * (ij.2 : ℝ) + 1
          ((-1 : ℝ) ^ (ij.1 + ij.2) / (a * b)) *
            Real.exp (-((a ^ 2 + b ^ 2) * Real.pi ^ 2 * t / 8)) := by
    intro t ht
    rw [hmeas_eq t ht, measure_hitting_zero_gt_eq_mul hX hZ hXZ t.toNNReal, ENNReal.toReal_mul]
    have ht_pos : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
    rw [prob_hitting1D_gt hX ht_pos, prob_hitting1D_gt hZ ht_pos, Real.coe_toNNReal t ht.le]
    let u : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
      Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2))
    have hu_norm : Summable (fun k => ‖u k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_exp_odd_sq ht)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity), abs_of_pos (Real.exp_pos _)]
      have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc 1 / (2 * (k : ℝ) + 1) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2))
          ≤ 1 * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2)) := by gcongr
        _ = Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2)) := one_mul _
    have hmul := tsum_mul_tsum_of_summable_norm hu_norm hu_norm
    rw [show (4 / Real.pi) * (∑' k, u k) * ((4 / Real.pi) * (∑' k, u k)) =
        (16 / Real.pi ^ 2) * ((∑' k, u k) * (∑' k, u k)) by ring, hmul]
    congr 1
    refine tsum_congr fun ij => ?_
    simp only [u]
    have hexp :
        -(((2 * (ij.1 : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2) +
          -(((2 * (ij.2 : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2) =
        -(((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2) * Real.pi ^ 2 * t / 8) := by ring
    calc (-1 : ℝ) ^ ij.1 / (2 * (ij.1 : ℝ) + 1) *
            Real.exp (-(((2 * (ij.1 : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2)) *
          ((-1 : ℝ) ^ ij.2 / (2 * (ij.2 : ℝ) + 1) *
            Real.exp (-(((2 * (ij.2 : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2)))
        = ((-1 : ℝ) ^ ij.1 * (-1 : ℝ) ^ ij.2 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1))) *
            (Real.exp (-(((2 * (ij.1 : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2)) *
              Real.exp (-(((2 * (ij.2 : ℝ) + 1) * Real.pi / 2) ^ 2 * t / 2))) := by
          have ha : (2 * (ij.1 : ℝ) + 1) ≠ 0 := by positivity
          have hb : (2 * (ij.2 : ℝ) + 1) ≠ 0 := by positivity
          field_simp [ha, hb]
      _ = ((-1 : ℝ) ^ (ij.1 + ij.2) / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1))) *
            Real.exp (-(((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2) * Real.pi ^ 2 * t / 8)) := by
          rw [← pow_add, ← Real.exp_add, hexp]
  -- Convert `lintegral` on `Ioi 0` to Bochner `integral` on `Ioi 0` and apply `integral_tsum`.
  have hP_le1 : ∀ t, P {ω | t < f ω} ≤ 1 := fun t => prob_le_one
  have hP_ne_top : ∀ t, P {ω | t < f ω} ≠ ⊤ := fun t => (lt_of_le_of_lt (hP_le1 t) ENNReal.one_lt_top).ne
  have hint_P : IntegrableOn (fun t : ℝ => (P {ω | t < f ω}).toReal) (Set.Ioi 0) volume := by
    have hanti : Antitone (fun t : ℝ => (P {ω | t < f ω}).toReal) := by
      intro a b hab
      refine ENNReal.toReal_mono (hP_ne_top a) (measure_mono fun ω hω => lt_of_le_of_lt hab hω)
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ t in Set.Ioi (0 : ℝ), ‖(P {ω | t < f ω}).toReal‖ₑ = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < f ω} := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hP_ne_top t)]
    rw [hle, ← hlayer]
    exact hmean_lt_top
  have hmean_eq_int : (∫⁻ ω, τ ω ∂P).toReal = ∫ t in Set.Ioi (0 : ℝ), (P {ω | t < f ω}).toReal := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_P (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    have h2 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (P {ω | t < f ω}).toReal =
        ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < f ω} :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ => ENNReal.ofReal_toReal (hP_ne_top t)
    rw [h2, ← hlayer] at h1
    have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), (P {ω | t < f ω}).toReal :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => ENNReal.toReal_nonneg
    rw [← h1, ENNReal.toReal_ofReal hnn]
  rw [hmean_eq_int]
  let term : ℕ × ℕ → ℝ → ℝ := fun ij t =>
    let a := 2 * (ij.1 : ℝ) + 1
    let b := 2 * (ij.2 : ℝ) + 1
    ((-1 : ℝ) ^ (ij.1 + ij.2) / (a * b)) * Real.exp (-((a ^ 2 + b ^ 2) * Real.pi ^ 2 * t / 8))
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (P {ω | t < f ω}).toReal =
      (16 / Real.pi ^ 2) * ∫ t in Set.Ioi (0 : ℝ), ∑' ij : ℕ × ℕ, term ij t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hprob_t t ht
  rw [hcongr]
  have hnorm_sum : ∑' ij : ℕ × ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term ij t‖ₑ ≠ ⊤ := by
    have hbd : ∀ ij : ℕ × ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term ij t‖ₑ ≤
        ENNReal.ofReal ((4 / Real.pi ^ 2) * (1 / (2 * (ij.1 : ℝ) + 1) ^ 2) * (1 / (2 * (ij.2 : ℝ) + 1) ^ 2)) := by
      intro ij
      set a : ℝ := 2 * (ij.1 : ℝ) + 1
      set b : ℝ := 2 * (ij.2 : ℝ) + 1
      set c : ℝ := (a ^ 2 + b ^ 2) * Real.pi ^ 2 / 8
      have ha : 0 < a := by positivity
      have hb : 0 < b := by positivity
      have hc : 0 < c := by positivity
      have heq_norm : ∀ t : ℝ, ‖term ij t‖ₑ = ENNReal.ofReal ((1 / (a * b)) * Real.exp (-(c * t))) := by
        intro t
        rw [← ofReal_norm, Real.norm_eq_abs]
        congr 1
        simp only [term, a, b, c, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (mul_pos ha hb), abs_of_pos (Real.exp_pos _)]
        congr 2; ring
      simp_rw [heq_norm]
      have hint_e : IntegrableOn (fun t : ℝ => (1 / (a * b)) * Real.exp (-(c * t))) (Set.Ioi 0) volume :=
        (integrableOn_exp_neg_mul hc).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_e (Eventually.of_forall fun _ => by positivity),
        integral_const_mul, integral_Ioi_exp_neg_mul hc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hamgm : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hstep : 1 / (a * b) * (1 / c) = (8 / Real.pi ^ 2) / (a * b * (a ^ 2 + b ^ 2)) := by
        simp only [c]; field_simp
      rw [hstep]
      have hden_le : 2 * a ^ 2 * b ^ 2 ≤ a * b * (a ^ 2 + b ^ 2) := by nlinarith [mul_pos ha hb]
      calc (8 / Real.pi ^ 2) / (a * b * (a ^ 2 + b ^ 2))
          ≤ (8 / Real.pi ^ 2) / (2 * a ^ 2 * b ^ 2) := by gcongr
        _ = (4 / Real.pi ^ 2) * (1 / a ^ 2) * (1 / b ^ 2) := by field_simp; ring
    have hsumm : Summable (fun ij : ℕ × ℕ =>
        (4 / Real.pi ^ 2) * (1 / (2 * (ij.1 : ℝ) + 1) ^ 2) * (1 / (2 * (ij.2 : ℝ) + 1) ^ 2)) := by
      have hprod := Summable.mul_of_nonneg summable_inv_odd_sq summable_inv_odd_sq
        (fun _ => by positivity) (fun _ => by positivity)
      have heq : (fun ij : ℕ × ℕ => (4 / Real.pi ^ 2) * (1 / (2 * (ij.1 : ℝ) + 1) ^ 2) *
          (1 / (2 * (ij.2 : ℝ) + 1) ^ 2)) =
          fun ij => (4 / Real.pi ^ 2) * ((1 / (2 * (ij.1 : ℝ) + 1) ^ 2) * (1 / (2 * (ij.2 : ℝ) + 1) ^ 2)) := by
        ext ij; ring
      rw [heq]
      exact hprod.mul_left _
    have hlt : ∑' ij : ℕ × ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term ij t‖ₑ < ⊤ :=
      calc ∑' ij : ℕ × ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term ij t‖ₑ
          ≤ ∑' ij : ℕ × ℕ, ENNReal.ofReal ((4 / Real.pi ^ 2) * (1 / (2 * (ij.1 : ℝ) + 1) ^ 2) *
              (1 / (2 * (ij.2 : ℝ) + 1) ^ 2)) := ENNReal.tsum_le_tsum hbd
        _ = ENNReal.ofReal (∑' ij : ℕ × ℕ, (4 / Real.pi ^ 2) * (1 / (2 * (ij.1 : ℝ) + 1) ^ 2) *
              (1 / (2 * (ij.2 : ℝ) + 1) ^ 2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlt.ne
  rw [integral_tsum (fun ij => (by fun_prop : Continuous (term ij)).aestronglyMeasurable) hnorm_sum]
  have hterm_val : ∀ ij : ℕ × ℕ, ∫ t in Set.Ioi (0 : ℝ), term ij t =
      (8 / Real.pi ^ 2) *
        ((-1 : ℝ) ^ (ij.1 + ij.2) /
          ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1) *
            ((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2))) := by
    intro ij
    set a : ℝ := 2 * (ij.1 : ℝ) + 1
    set b : ℝ := 2 * (ij.2 : ℝ) + 1
    set c : ℝ := (a ^ 2 + b ^ 2) * Real.pi ^ 2 / 8
    have hc : 0 < c := by positivity
    have heq : term ij = fun t => ((-1 : ℝ) ^ (ij.1 + ij.2) / (a * b)) * Real.exp (-(c * t)) := by
      ext t; simp only [term, a, b, c]; congr 2; ring
    rw [heq, integral_const_mul, integral_Ioi_exp_neg_mul hc]
    simp only [c]; field_simp
  simp_rw [hterm_val, tsum_mul_left]
  unfold OMA.S_mo_91179.independentMean
  rw [← mul_assoc]
  congr 1
  field_simp; ring

/-! # Part 4: Main Theorem Assembly -/

theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Z : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Z P →
      IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P →
      ∀ ρ : ℝ, |ρ| ≤ 1 →
        let mean := ∫⁻ ω, OMA.S_mo_91179.hitting X Z ρ ω ∂P
        (1 / 2 : ℝ≥0∞) ≤ mean ∧ mean ≤ 1 ∧
          (|ρ| = 1 → mean = 1) ∧ (ρ = 0 → mean.toReal = OMA.S_mo_91179.independentMean) := by
  intro Ω _ P _ X Z hX hZ hXZ ρ hρ
  have h123 := hitting_bounds_and_abs_one hX hZ hXZ hρ
  refine ⟨h123.1, h123.2.1, h123.2.2, ?_⟩
  rintro rfl
  exact independent_mean_eq hX hZ hXZ

end MO91179Proof

theorem OMA.solution : type_of% @OMA.S_mo_91179.main := MO91179Proof.main_proof
