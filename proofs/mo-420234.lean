import OMAStatements.S_mo_420234

open OMA.S_mo_420234
open Filter MeasureTheory
open scoped Topology

noncomputable def generatorSin (a : ℝ) : Tests :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.sin (a * x), Real.continuous_sin.comp (continuous_const.mul continuous_id)⟩
    2 (by
      intro x y
      change dist (Real.sin (a * x)) (Real.sin (a * y)) ≤ 2
      rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [Real.abs_sin_le_one (a * x), Real.abs_sin_le_one (a * y)])

noncomputable def generatorCos (a : ℝ) : Tests :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.cos (a * x), Real.continuous_cos.comp (continuous_const.mul continuous_id)⟩
    2 (by
      intro x y
      change dist (Real.cos (a * x)) (Real.cos (a * y)) ≤ 2
      rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one (a * x), Real.abs_cos_le_one (a * y)])

lemma generatorSin_hasValue (a : ℝ) :
    IsGeneratorValue translation (generatorSin a) (a • generatorCos a) := by
  have hs : HasDerivAt (fun t : ℝ => Real.sin (a * t)) a 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (a * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have hc : HasDerivAt (fun t : ℝ => Real.cos (a * t)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (a * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (by intro x hx; exact ne_of_gt hx)
  have hs' : Tendsto (fun t : ℝ => t⁻¹ * Real.sin (a * t)) (𝓝[>] 0) (𝓝 a) := by
    refine (hs.tendsto_slope.mono_left hsub).congr (fun t => ?_)
    rw [slope_def_field]
    simp [div_eq_mul_inv, mul_comm]
  have hc' : Tendsto (fun t : ℝ => t⁻¹ * (Real.cos (a * t) - 1)) (𝓝[>] 0) (𝓝 0) := by
    refine (hc.tendsto_slope.mono_left hsub).congr (fun t => ?_)
    rw [slope_def_field]
    simp [div_eq_mul_inv, mul_comm]
  have h := (hc'.smul (tendsto_const_nhds (x := generatorSin a))).add
    (hs'.smul (tendsto_const_nhds (x := generatorCos a)))
  rw [zero_smul, zero_add] at h
  refine h.congr (fun t => ?_)
  ext x
  change (t⁻¹ * (Real.cos (a * t) - 1)) * Real.sin (a * x) +
    (t⁻¹ * Real.sin (a * t)) * Real.cos (a * x) =
    t⁻¹ * (Real.sin (a * (x + t)) - Real.sin (a * x))
  rw [mul_add, Real.sin_add]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_420234.main := by
  constructor
  · intro E _ _ P D A h μ
    refine ⟨μ.toLinearMap.comp A, fun _ => rfl, ?_, ?_⟩
    · intro f
      have hf := μ.continuous.continuousAt.tendsto.comp (h f)
      simpa [Function.comp_def, map_smul, map_sub, smul_eq_mul, div_eq_mul_inv, mul_comm] using hf
    · intro f
      exact (μ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  constructor
  · intro f g h
    have hc : Continuous (fun k : Tests => k 0) := by
      apply LipschitzWith.continuous (K := 1)
      intro u v
      rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist 0)
    have ht := hc.continuousAt.tendsto.comp h
    simpa [Function.comp_def, integral_dirac, translation, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht
  · rintro ⟨νp, νm, hp, hm, h⟩
    let a : ℝ := νp.real Set.univ + νm.real Set.univ + 1
    have hb (ν : Measure ℝ) [IsFiniteMeasure ν] :
        ‖∫ x, generatorSin a x ∂ν‖ ≤ ν.real Set.univ := by
      have hbound : ∀ᵐ x ∂ν, ‖generatorSin a x‖ ≤ 1 := by
        filter_upwards with x
        change ‖Real.sin (a * x)‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      simpa only [one_mul] using norm_integral_le_of_norm_le_const hbound
    have hh := h _ _ (generatorSin_hasValue a)
    change a * Real.cos (a * 0) = _ at hh
    simp only [mul_zero, Real.cos_zero, mul_one] at hh
    have hn := (norm_sub_le (∫ x, generatorSin a x ∂νp) (∫ x, generatorSin a x ∂νm)).trans
      (add_le_add (hb νp) (hb νm))
    rw [← hh, Real.norm_eq_abs] at hn
    have ha := le_abs_self a
    dsimp [a] at ha hn
    linarith
