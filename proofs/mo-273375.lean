import OMAStatements.S_mo_273375

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_273375

theorem hasSum_binomial_moments {q : ℝ → ℝ} {w : ℝ}
    (hq : Measurable q) (hw : 0 < w)
    (hBounds : ∀ x ∈ Ioc (0 : ℝ) 1, w ≤ q x ∧ q x ≤ 1) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ)^j * k.choose j * (∫ x in (0 : ℝ)..1, q x ^ j))
      (∫ x in (0 : ℝ)..1, (q x)⁻¹) := by
  have hwOne : w ≤ 1 :=
    (hBounds 1 ⟨zero_lt_one, le_rfl⟩).1.trans (hBounds 1 ⟨zero_lt_one, le_rfl⟩).2
  have hGeometric := hasSum_geometric_of_lt_one (sub_nonneg.mpr hwOne) (sub_lt_self 1 hw)
  have hIntegrated : HasSum (fun k : ℕ ↦ ∫ x in (0 : ℝ)..1, (1 - q x) ^ k)
      (∫ x in (0 : ℝ)..1, (q x)⁻¹) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ (1 - w) ^ k)
      (fun k ↦ ((measurable_const.sub hq).pow_const k).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro k
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le zero_le_one] at hx
      obtain ⟨hLow, hHigh⟩ := hBounds x hx
      have hNonneg := sub_nonneg.mpr hHigh
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hNonneg k)]
      exact pow_le_pow_left₀ hNonneg (sub_le_sub_left hLow 1) k
    · exact Filter.Eventually.of_forall fun _ _ ↦ hGeometric.summable
    · rw [show (fun _ : ℝ ↦ ∑' k : ℕ, (1 - w) ^ k) =
          (fun _ ↦ (1 - (1 - w))⁻¹) from funext fun _ ↦ hGeometric.tsum_eq]
      exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le zero_le_one] at hx
      obtain ⟨hLow, hHigh⟩ := hBounds x hx
      simpa only [sub_sub_cancel] using
        hasSum_geometric_of_lt_one (sub_nonneg.mpr hHigh) (sub_lt_self 1 (hw.trans_le hLow))
  have hPowerIntegrable (j : ℕ) : IntervalIntegrable (fun x ↦ q x ^ j) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      (hq.pow_const j).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨hLow, hHigh⟩ := hBounds x hx
    have hNonneg := hw.le.trans hLow
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hNonneg j)]
    simpa only [one_pow] using pow_le_pow_left₀ hNonneg hHigh j
  have hBinomial (k : ℕ) :
      (∫ x in (0 : ℝ)..1, (1 - q x) ^ k) = ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ)^j * k.choose j * (∫ x in (0 : ℝ)..1, q x ^ j) := by
    calc
      _ = ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ)^j * k.choose j * q x ^ j := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [show (1 : ℝ) - q x = -q x + 1 by ring, add_pow]
        apply Finset.sum_congr rfl
        intro j _
        rw [one_pow, mul_one, neg_pow]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum]
        · simp only [intervalIntegral.integral_const_mul]
        · intro j _
          exact (hPowerIntegrable j).const_mul _
  simpa only [hBinomial] using hIntegrated

end OMA.S_mo_273375

open OMA.S_mo_273375

theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n w
  let base : ℝ → ℝ := fun x ↦ (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)
  let y : ℝ → ℝ := fun x ↦ (base x ^ (2 * n))⁻¹
  let v : ℝ → ℝ := fun x ↦ w / y x
  have hw : 0 < w := by
    dsimp [w]
    positivity
  have hy : Measurable y := by unfold y base; fun_prop
  have hv : Measurable v := measurable_const.div hy
  have hyBounds (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : w ≤ y x ∧ y x ≤ 1 := by
    let z := Real.pi * x / 2
    have hz : 0 < z := div_pos (mul_pos Real.pi_pos hx.1) (by norm_num)
    have hzUpper : z ≤ Real.pi / 2 := by
      simpa [z] using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
    have hLow : 2 / Real.pi ≤ Real.sin z / z :=
      (le_div_iff₀ hz).2 (Real.mul_le_sin hz.le hzUpper)
    have hHigh : Real.sin z / z ≤ 1 := (div_le_one hz).2 (Real.sin_le hz.le)
    have hNonneg : 0 ≤ 2 / Real.pi := by positivity
    change (2 / Real.pi) ^ (2 * n) ≤ ((z / Real.sin z) ^ (2 * n))⁻¹ ∧
      ((z / Real.sin z) ^ (2 * n))⁻¹ ≤ 1
    rw [← inv_pow, inv_div]
    exact ⟨pow_le_pow_left₀ hNonneg hLow _,
      by simpa only [one_pow] using pow_le_pow_left₀ (hNonneg.trans hLow) hHigh (2 * n)⟩
  have hvBounds (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : w ≤ v x ∧ v x ≤ 1 := by
    obtain ⟨hLow, hHigh⟩ := hyBounds x hx
    have hPos := hw.trans_le hLow
    exact ⟨(le_div_iff₀ hPos).2 (mul_le_of_le_one_right hw.le hHigh), (div_le_one hPos).2 hLow⟩
  have hPositive (x : ℝ) (j : ℕ) : ((y x)⁻¹)^j = base x ^ (2 * ((n : ℤ) * j)) := by
    have hExponent : (2 * ((n : ℤ) * j)) = ((2 * n * j : ℕ) : ℤ) := by
      push_cast
      ring
    dsimp [y]
    rw [inv_inv, ← pow_mul, hExponent, zpow_natCast]
  have hNegative (x : ℝ) (j : ℕ) : y x ^ j = base x ^ (2 * (-(n : ℤ) * j)) := by
    rw [neg_mul, mul_neg, zpow_neg, ← hPositive, ← inv_pow, inv_inv]
  have hfPositive (j : ℕ) : (∫ x in (0 : ℝ)..1, ((y x)⁻¹) ^ j) = f ((n : ℤ) * j) := by
    simp only [hPositive, f, base]
  have hfNegative (j : ℕ) : (∫ x in (0 : ℝ)..1, y x ^ j) = f (-(n : ℤ) * j) := by
    simp only [hNegative, f, base]
  have hLimitFirst : (∫ x in (0 : ℝ)..1, (y x)⁻¹) = f n := by
    simpa only [pow_one, Nat.cast_one, mul_one] using hfPositive 1
  have hMomentsSecond (j : ℕ) : (∫ x in (0 : ℝ)..1, v x ^ j) = w ^ j * f ((n : ℤ) * j) := by
    simp only [v, div_eq_mul_inv, mul_pow, intervalIntegral.integral_const_mul, hfPositive]
  have hLimitSecond : w * (∫ x in (0 : ℝ)..1, (v x)⁻¹) = f (-(n : ℤ)) := by
    have hLimit : (∫ x in (0 : ℝ)..1, y x) = f (-(n : ℤ)) := by
      simpa only [pow_one, Nat.cast_one, mul_one] using hfNegative 1
    rw [← intervalIntegral.integral_const_mul, ← hLimit]
    apply intervalIntegral.integral_congr
    intro x _
    change w * (w / y x)⁻¹ = y x
    rw [inv_div, mul_comm, div_mul_cancel₀ _ hw.ne']
  refine ⟨?_, ?_⟩
  · simpa only [hfNegative, hLimitFirst] using hasSum_binomial_moments hy hw hyBounds
  · simpa only [hMomentsSecond, ← mul_assoc, hLimitSecond] using
      (hasSum_binomial_moments hv hw hvBounds).mul_left w
