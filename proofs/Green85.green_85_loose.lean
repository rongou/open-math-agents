import FormalConjectures.GreensOpenProblems.«85»

/-!
Cauchy–Schwarz / Fubini proof of Green's Open Problem 85 (loose bound):
if an open `A ⊆ [0, 1]^2` of measure `α` avoids rectangles of area `≥ M`,
then each vertical pair `(y₁, y₂)` has horizontal overlap `≤ min(1, 2M/|y₁ - y₂|)`,
whose double integral over `[0, 1]^2` is `≤ 4M (1 + log(1/(2M))) < α^2`.
-/

open Filter MeasureTheory MeasureTheory.Measure Set Topology

theorem OMA.solution : type_of% @Green85.green_85_loose := by
  refine ⟨1 / 20, by norm_num, eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-10))) fun α hα A hAopen hAsub _ hαeq => ?_⟩
  by_contra hno
  push Not at hno
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  set L : ℝ := Real.log (1 / α)
  have hL : 10 < L := by
    have hinv : Real.exp 10 < 1 / α := (lt_div_iff₀ hα0).mpr (by
      have := mul_lt_mul_of_pos_left hα.2 (Real.exp_pos 10)
      have he : Real.exp 10 * Real.exp (-10) = 1 := by rw [← Real.exp_add]; norm_num
      linarith)
    simpa [L, Real.log_exp] using Real.log_lt_log (Real.exp_pos 10) hinv
  have hL0 : 0 < L := by linarith
  set M : ℝ := (1 / 20) * α ^ 2 * L⁻¹
  set δ : ℝ := 2 * M
  have hM0 : 0 < M := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδeq : δ = α ^ 2 / (10 * L) := by dsimp [δ, M]; ring
  have hδ1 : δ < 1 := by rw [hδeq, div_lt_one (by positivity)]; nlinarith
  let I : Set ℝ := Icc (0 : ℝ) 1
  let μ : Measure ℝ := (volume : Measure ℝ).restrict I
  have : IsProbabilityMeasure μ := ⟨by simp [μ, I, Real.volume_Icc]⟩
  have int_unit {β : Type} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν] {h : β → ℝ}
      (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) : Integrable h ν :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have vol_Icc {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hS : S ⊆ Icc a b) : (volume S).toReal ≤ b - a := by
    have h := ENNReal.toReal_mono (b := volume (Icc a b)) (by simp [Real.volume_Icc]) (measure_mono hS)
    rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
  let χ : ℝ × ℝ → ℝ := A.indicator 1
  have hχm : Measurable χ := measurable_const.indicator hAopen.measurableSet
  have hχ0 (p) : 0 ≤ χ p := Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have hχ1 (p) : χ p ≤ 1 := by by_cases hp : p ∈ A <;> simp [χ, hp]
  have hχi : Integrable χ (μ.prod μ) := int_unit hχm hχ0 hχ1
  let f (x : ℝ) : ℝ := ∫ y : ℝ, χ (x, y) ∂μ
  have hfm : Measurable f := hχm.stronglyMeasurable.integral_prod_right'.measurable
  have hf0 (x) : 0 ≤ f x := integral_nonneg fun y => hχ0 (x, y)
  have hf1 (x) : f x ≤ 1 :=
    (integral_mono (int_unit (hχm.comp (measurable_const.prodMk measurable_id)) (fun y => hχ0 (x, y))
      (fun y => hχ1 (x, y))) (integrable_const 1) fun y => hχ1 (x, y)).trans_eq (by simp)
  have hfint : ∫ x : ℝ, f x ∂μ = α := by
    rw [← MeasureTheory.integral_prod χ hχi]
    dsimp [χ]
    rw [integral_indicator_one hAopen.measurableSet, measureReal_def, Measure.prod_restrict,
      Measure.restrict_apply hAopen.measurableSet, Set.inter_eq_left.mpr hAsub]
    exact hαeq.symm
  have hjensen : α ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 ∂μ := by
    rw [← hfint]
    exact (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Eventually.of_forall hf0) (int_unit hfm hf0 hf1)
      (int_unit (hfm.pow_const 2) (fun x => sq_nonneg _) fun x => pow_le_one₀ (hf0 x) (hf1 x))
  let Φ (x : ℝ) (p : ℝ × ℝ) : ℝ := χ (x, p.1) * χ (x, p.2)
  have hΦi : Integrable (Function.uncurry Φ) (μ.prod (μ.prod μ)) := int_unit
    ((hχm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hχm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    (fun _ => mul_nonneg (hχ0 _) (hχ0 _)) (fun _ => mul_le_one₀ (hχ1 _) (hχ0 _) (hχ1 _))
  let g (p : ℝ × ℝ) : ℝ := ∫ x : ℝ, Φ x p ∂μ
  have hsq : ∫ x : ℝ, (f x) ^ 2 ∂μ = ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) :=
    (integral_congr_ae (Eventually.of_forall fun x => by
      dsimp [f, Φ]; rw [sq, ← MeasureTheory.integral_prod_mul])).trans (MeasureTheory.integral_integral_swap hΦi)
  let ψ (t : ℝ) : ℝ := δ / max δ |t|
  have hψc : Continuous ψ := by
    have : ∀ t : ℝ, max δ |t| ≠ 0 := fun _ => (hδ0.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := assumption)
  have hψ2i : Integrable (fun p : ℝ × ℝ => ψ (p.1 - p.2)) (μ.prod μ) := int_unit
    (hψc.comp (continuous_fst.sub continuous_snd)).measurable
    (fun _ => div_nonneg hδ0.le (hδ0.le.trans (le_max_left _ _)))
    (fun _ => (div_le_one (hδ0.trans_le (le_max_left _ _))).mpr (le_max_left _ _))
  have hgle (p : ℝ × ℝ) : g p ≤ ψ (p.1 - p.2) := by
    let S : Set ℝ := {x : ℝ | (x, p.1) ∈ A ∧ (x, p.2) ∈ A}
    have hSo : IsOpen S := (hAopen.preimage (continuous_id.prodMk continuous_const)).inter
      (hAopen.preimage (continuous_id.prodMk continuous_const))
    have hSsub : S ⊆ I := fun x hx => (hAsub hx.1).1
    have hgv : g p = (volume S).toReal := by
      have hind (x) : Φ x p = S.indicator 1 x := by
        by_cases h1 : (x, p.1) ∈ A <;> by_cases h2 : (x, p.2) ∈ A <;> simp [Φ, χ, S, h1, h2]
      dsimp [g]; simp_rw [hind]
      rw [integral_indicator_one hSo.measurableSet, measureReal_def,
        Measure.restrict_apply hSo.measurableSet, Set.inter_eq_left.mpr hSsub]
    rw [hgv]; dsimp [ψ]
    by_cases hd : |p.1 - p.2| ≤ δ
    · rw [max_eq_left hd, div_self hδ0.ne']; exact (vol_Icc zero_le_one hSsub).trans_eq (by ring)
    · have hd' : δ < |p.1 - p.2| := lt_of_not_ge hd
      have hy0 : 0 < |p.1 - p.2| := hδ0.trans hd'
      rw [max_eq_right hd'.le]
      rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
      · simp [hSe]; positivity
      · let r := M / |p.1 - p.2|
        have hr : 0 < r := div_pos hM0 hy0
        have hSr : S ⊆ Icc (x₀ - r) (x₀ + r) := fun x hx => by
          have hrect : {(x, p.1), (x₀, p.1), (x₀, p.2), (x, p.2)} ⊆ A := by
            rintro q (rfl | rfl | rfl | rfl)
            exacts [hx.1, hx₀.1, hx₀.2, hx.2]
          have hxr : |x - x₀| < r := (lt_div_iff₀ hy0).mpr (hno x x₀ p.1 p.2 hrect)
          rw [abs_lt] at hxr; exact ⟨by linarith, by linarith⟩
        exact (vol_Icc (by linarith) hSr).trans_eq (by dsimp [r, δ]; ring)
  have hpsi_int (y₁ : ℝ) (hy₁ : y₁ ∈ I) : ∫ y₂ : ℝ, ψ (y₁ - y₂) ∂μ ≤ 2 * δ * (1 + Real.log (1 / δ)) := by
    have h1 : ∫ y₂ in I, ψ (y₁ - y₂) = ∫ t in Ioc (y₁ - 1) y₁, ψ t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left ψ y₁, sub_zero, intervalIntegral.integral_of_le (by linarith)]
    have h2 : ∫ t in Ioc (y₁ - 1) y₁, ψ t ≤ ∫ t in Ioc (-1 : ℝ) 1, ψ t :=
      setIntegral_mono_set (hψc.integrableOn_Ioc (μ := volume))
        (Eventually.of_forall fun _ => div_nonneg hδ0.le (hδ0.le.trans (le_max_left _ _)))
        (Eventually.of_forall fun _ ht => ⟨by linarith [hy₁.1, ht.1], by linarith [hy₁.2, ht.2]⟩)
    have h3 : ∫ t in Ioc (-1 : ℝ) 1, ψ t = 2 * ∫ t in (0 : ℝ)..1, ψ t := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hψc.intervalIntegrable (-1) 0) (hψc.intervalIntegrable 0 1)]
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := ψ)
      simp only [neg_zero, ψ, abs_neg] at hneg
      linarith
    have h4 : ∫ t in (0 : ℝ)..1, ψ t = δ * (1 + Real.log (1 / δ)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hψc.intervalIntegrable 0 δ) (hψc.intervalIntegrable δ 1)]
      have hl : ∫ t in (0 : ℝ)..δ, ψ t = δ := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
          rw [Set.uIcc_of_le hδ0.le] at ht; simp [ψ, abs_of_nonneg ht.1, max_eq_left ht.2, hδ0.ne']]
        simp
      have hr : ∫ t in δ..1, ψ t = δ * Real.log (1 / δ) := by
        rw [intervalIntegral.integral_congr (g := fun t => δ * t⁻¹) fun t ht => by
          rw [Set.uIcc_of_le hδ1.le] at ht
          simp [ψ, abs_of_nonneg (hδ0.le.trans ht.1), max_eq_right ht.1, div_eq_mul_inv],
          intervalIntegral.integral_const_mul, integral_inv_of_pos hδ0 zero_lt_one]
      rw [hl, hr]; ring
    linarith [h1, h2, h3, h4]
  have hupper : ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) ≤ 2 * δ * (1 + Real.log (1 / δ)) := calc
    _ ≤ ∫ p : ℝ × ℝ, ψ (p.1 - p.2) ∂(μ.prod μ) := integral_mono hΦi.integral_prod_right hψ2i hgle
    _ = ∫ y₁ : ℝ, (∫ y₂ : ℝ, ψ (y₁ - y₂) ∂μ) ∂μ := MeasureTheory.integral_prod _ hψ2i
    _ ≤ ∫ _ : ℝ, 2 * δ * (1 + Real.log (1 / δ)) ∂μ :=
        integral_mono_ae hψ2i.integral_prod_left (integrable_const _)
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y₁ hy₁; exact hpsi_int y₁ hy₁)
    _ = 2 * δ * (1 + Real.log (1 / δ)) := by simp
  have hlog : 1 + Real.log (1 / δ) < 5 * L := by
    have h1δ : 1 / δ = 10 * L * (1 / α) ^ 2 := by rw [hδeq]; field_simp
    have hlg : Real.log (1 / δ) = Real.log 10 + Real.log L + 2 * L := by
      rw [h1δ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hL0.ne', Real.log_pow]
      push_cast; ring
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), Real.log_le_sub_one_of_pos hL0]
  have hstrict : 2 * δ * (1 + Real.log (1 / δ)) < α ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < 2 * δ)
    have h2 : 2 * δ * (5 * L) = α ^ 2 := by rw [hδeq]; field_simp; ring
    linarith
  linarith
