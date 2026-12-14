import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R2

/-! Round a sublinear power of the argument down to an integer moment. -/

-- Credit: @sashaMSU

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R2.H2 := by
  intro B b hB hb
  have hb0 : 0 < b := by linarith
  let r : ℝ := b⁻¹
  have hr : 0 < r := inv_pos.mpr hb0
  let D : ℝ := max 2 (4 * B * (2 : ℝ) ^ b)
  have hDtwo : 2 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := by linarith
  have hDcost : 4 * B * (2 : ℝ) ^ b ≤ D := le_max_right _ _
  let K := B + D ^ b * D / 4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨exp K, 1 / 4, r + 1, by norm_num, by linarith, ?_⟩
  intro x hx
  let u := x ^ r
  have hu : 0 ≤ u := rpow_nonneg hx _
  have huPow : u ^ b = x := by
    rw [show u = x ^ r from rfl, ← rpow_mul hx, show r * b = 1 by
      dsimp [r]; exact inv_mul_cancel₀ hb0.ne', rpow_one]
  have hxPow : x ^ (r + 1) = u * x := by
    rw [rpow_add_of_nonneg hx hr.le zero_le_one, rpow_one]
  suffices h : ∃ m : ℕ, B * ((m : ℝ) + 1) ^ b ≤ K - u * x / 4 + (m : ℝ) * x by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [← exp_add, ← exp_add, exp_le_exp, hxPow]
    linarith only [hm]
  by_cases hlarge : D ≤ u
  · let m := ⌊u⌋₊
    have htwo : 2 ≤ u := hDtwo.trans hlarge
    have hflo : (m : ℝ) ≤ u := Nat.floor_le hu
    have hfhi : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    have hcap : (m : ℝ) + 1 ≤ 2 * u := by linarith
    have hhalf : u / 2 ≤ (m : ℝ) := by linarith
    have hp : ((m : ℝ) + 1) ^ b ≤ (2 : ℝ) ^ b * x := by
      simpa only [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu, huPow] using
        (rpow_le_rpow (by positivity : 0 ≤ (m : ℝ) + 1) hcap hb0.le)
    refine ⟨m, ?_⟩
    calc
      B * ((m : ℝ) + 1) ^ b ≤ B * ((2 : ℝ) ^ b * x) := mul_le_mul_of_nonneg_left hp hB.le
      _ ≤ u * x / 4 := by
        nlinarith only [mul_le_mul_of_nonneg_right (hDcost.trans hlarge) hx]
      _ ≤ K - u * x / 4 + (m : ℝ) * x := by
        nlinarith only [hK, mul_le_mul_of_nonneg_right hhalf hx]
  · have huD : u ≤ D := le_of_not_ge hlarge
    have hxD : x ≤ D ^ b := huPow ▸ rpow_le_rpow hu huD hb0.le
    have hprod : u * x ≤ D * D ^ b := mul_le_mul huD hxD hx hD0
    refine ⟨0, ?_⟩
    simp only [Nat.cast_zero, zero_add, one_rpow, mul_one, zero_mul, add_zero]
    dsimp [K]
    nlinarith only [hprod]
