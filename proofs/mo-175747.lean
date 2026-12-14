import OMAStatements.S_mo_175747

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_175747.main := by
  intro μ w R hR hw hsupp horth z hz
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  let F : ℕ → ℂ → ℂ := fun n ζ => (-(z ^ (n + 1))⁻¹ * ζ ^ n) * w ζ
  have hpoint : ∀ ζ : ℂ, HasSum (fun n => F n ζ) ((ζ - z)⁻¹ * w ζ) := by
    intro ζ
    by_cases hζ : R < ‖ζ‖
    · simp [F, hsupp ζ hζ, hasSum_zero]
    · have hζ : ‖ζ‖ ≤ R := le_of_not_gt hζ
      have hnorm_lt : ‖ζ / z‖ < 1 := by
        rw [norm_div, div_lt_one hz_pos]
        exact lt_of_le_of_lt hζ hz
      have hgeom : HasSum (fun n : ℕ => (ζ / z) ^ n) (1 - ζ / z)⁻¹ :=
        hasSum_geometric_of_norm_lt_one hnorm_lt
      have hmul : HasSum (fun n : ℕ => (-z⁻¹) * (ζ / z) ^ n * w ζ)
          ((-z⁻¹) * (1 - ζ / z)⁻¹ * w ζ) :=
        (hgeom.mul_left (-z⁻¹)).mul_right (w ζ)
      have hterm : ∀ n : ℕ, (-z⁻¹) * (ζ / z) ^ n * w ζ = F n ζ := by
        intro n
        simp only [F, div_pow, pow_succ, mul_inv, neg_mul]
        ring
      have hval : (-z⁻¹) * (1 - ζ / z)⁻¹ * w ζ = (ζ - z)⁻¹ * w ζ := by
        congr 1
        have h1 : 1 - ζ / z = (z - ζ) / z := by
          field_simp [hz_ne]
        rw [h1, inv_div]
        have h2 : ζ - z = -(z - ζ) := by ring
        rw [h2, inv_neg]
        field_simp [hz_ne]
      rw [show (fun n : ℕ => (-z⁻¹) * (ζ / z) ^ n * w ζ) = fun n => F n ζ from funext hterm,
        hval] at hmul
      exact hmul
  have htsum_eq : (fun ζ => (ζ - z)⁻¹ * w ζ) = fun ζ => ∑' n, F n ζ := by
    ext ζ
    exact (hpoint ζ).tsum_eq.symm
  rw [htsum_eq]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := by
    intro n
    have hc : Continuous (fun ζ : ℂ => -(z ^ (n + 1))⁻¹ * ζ ^ n) :=
      continuous_const.mul (continuous_pow n)
    exact hc.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hbound : ∑' n : ℕ, ∫⁻ ζ, ‖F n ζ‖ₑ ∂μ ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ ζ, ‖F n ζ‖ₑ ∂μ ≤
        ENNReal.ofReal (‖z‖⁻¹ * (R / ‖z‖) ^ n) * ∫⁻ ζ, ‖w ζ‖ₑ ∂μ := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono (fun ζ => ?_)
      by_cases hζ : R < ‖ζ‖
      · simp [F, hsupp ζ hζ]
      · have hζ : ‖ζ‖ ≤ R := le_of_not_gt hζ
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (norm_nonneg z))
            (pow_nonneg (div_nonneg hR (norm_nonneg z)) n))]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [F, norm_mul, norm_neg, norm_inv, norm_pow]
        have h1 : (‖z‖ ^ (n + 1))⁻¹ * ‖ζ‖ ^ n ≤ ‖z‖⁻¹ * (R / ‖z‖) ^ n := by
          have heq : (‖z‖ ^ (n + 1))⁻¹ * ‖ζ‖ ^ n = ‖z‖⁻¹ * (‖ζ‖ / ‖z‖) ^ n := by
            rw [pow_succ', mul_inv, div_pow]
            ring
          rw [heq]
          gcongr
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (w ζ))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hw.2.ne
    have hsum_real : Summable (fun n : ℕ => ‖z‖⁻¹ * (R / ‖z‖) ^ n) := by
      refine Summable.mul_left ‖z‖⁻¹ ?_
      exact summable_geometric_of_lt_one (div_nonneg hR (norm_nonneg z))
        ((div_lt_one hz_pos).mpr hz)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (inv_nonneg.mpr (norm_nonneg z))
        (pow_nonneg (div_nonneg hR (norm_nonneg z)) n)) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hmeas hbound]
  have hzero : ∀ n : ℕ, ∫ ζ, F n ζ ∂μ = 0 := by
    intro n
    have hdiff : Differentiable ℂ (fun ζ : ℂ => -(z ^ (n + 1))⁻¹ * ζ ^ n) :=
      (differentiable_pow n).const_mul (-(z ^ (n + 1))⁻¹)
    exact horth _ hdiff
  simp [hzero]
