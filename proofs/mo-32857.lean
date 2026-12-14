import OMAStatements.S_mo_32857
import Mathlib

open OMA.S_mo_32857 in
theorem OMA.solution : type_of% @OMA.S_mo_32857.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: HasDerivAt cuspGraph (cuspDeriv x) x
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : cuspGraph =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        simp [cuspGraph, not_lt.mpr (le_of_lt (Set.mem_Iio.mp ht))]
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
      simpa [cuspDeriv, not_lt.mpr (le_of_lt hx)] using h0.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [cuspGraph, cuspDeriv, lt_irrefl, ↓reduceIte, sub_zero, zero_add, smul_eq_mul]
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε ^ 2 by positivity))] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [dist_zero_right, Real.norm_eq_abs]
      split_ifs with hpos
      · have hsimp : t⁻¹ * (t * Real.sqrt t) = Real.sqrt t := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
        rw [hsimp, abs_of_nonneg (Real.sqrt_nonneg t)]
        have ht_lt : t < ε ^ 2 := by linarith [abs_of_pos hpos]
        calc Real.sqrt t < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hpos) ht_lt
          _ = ε := Real.sqrt_sq (le_of_lt hε)
      · simpa using hε
    · have hev : cuspGraph =ᶠ[nhds x] fun t => t * Real.sqrt t := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        simp [cuspGraph, Set.mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.sqrt t)
          (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt (ne_of_gt hx))
      have hd2 : 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)) = (3 / 2 : ℝ) * Real.sqrt x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
        have hpos : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
        field_simp [hpos]
        nlinarith [hsq]
      rw [hd2] at hd1
      simpa [cuspDeriv, hx] using hd1.congr_of_eventuallyEq hev
  · -- Part 2: Continuous cuspDeriv
    have heq : cuspDeriv = fun x => (3 / 2 : ℝ) * Real.sqrt (max x 0) := by
      ext x
      by_cases hx : 0 < x
      · simp [cuspDeriv, hx, max_eq_left (le_of_lt hx)]
      · simp [cuspDeriv, hx, max_eq_right (not_lt.mp hx)]
    rw [heq]
    fun_prop
  · -- Part 3: No Lipschitz unit tangent frame
    intro v hnorm htan ⟨L, hLip⟩
    set M : ℝ := max L 0
    have hM_nonneg : 0 ≤ M := le_max_right L 0
    set x : ℝ := min 1 (1 / (4 * M + 1) ^ 2)
    have hx_pos : 0 < x := by
      apply lt_min zero_lt_one
      positivity
    have hx_le_one : x ≤ 1 := min_le_left _ _
    have hx_le_bound : x ≤ 1 / (4 * M + 1) ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt x ≤ 1 / (4 * M + 1) := by
      calc Real.sqrt x ≤ Real.sqrt (1 / (4 * M + 1) ^ 2) := Real.sqrt_le_sqrt hx_le_bound
        _ = 1 / (4 * M + 1) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    rcases htan 0 with ⟨c₀, hc₀⟩
    rcases htan x with ⟨cx, hcx⟩
    have hv0_2 : (v 0).2 = 0 := by simp [hc₀, cuspDeriv]
    have hvx_norm : cx ^ 2 * (1 + (9 / 4 : ℝ) * x) = 1 := by
      have h1 := hnorm x
      rw [hcx, euclidNorm, Real.sqrt_eq_one] at h1
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx_pos)
      simp only [cuspDeriv, hx_pos, ↓reduceIte] at h1
      nlinarith [hsq]
    have hcx_sq_ge : 1 / 4 ≤ cx ^ 2 := by
      have hfac : 1 + (9 / 4 : ℝ) * x ≤ 4 := by linarith
      nlinarith
    have hdiff_ge : (3 / 4 : ℝ) * Real.sqrt x ≤ euclidNorm (v x - v 0) := by
      have h2 : (v x - v 0).2 = cx * ((3 / 2 : ℝ) * Real.sqrt x) := by
        simp [hcx, hv0_2, cuspDeriv, hx_pos]
      have hsq : ((3 / 4 : ℝ) * Real.sqrt x) ^ 2 ≤ (v x - v 0).1 ^ 2 + (v x - v 0).2 ^ 2 := by
        rw [h2]
        have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx_pos)
        nlinarith [sq_nonneg (v x - v 0).1, hcx_sq_ge, hsqx]
      calc (3 / 4 : ℝ) * Real.sqrt x
          = Real.sqrt (((3 / 4 : ℝ) * Real.sqrt x) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((v x - v 0).1 ^ 2 + (v x - v 0).2 ^ 2) := Real.sqrt_le_sqrt hsq
    have hgam_le : euclidNorm (gamma x - gamma 0) ≤ 2 * x := by
      have hdiff : gamma x - gamma 0 = (x, x * Real.sqrt x) := by
        ext <;> simp [gamma, cuspGraph, hx_pos]
      rw [hdiff, euclidNorm]
      have hsq : x ^ 2 + (x * Real.sqrt x) ^ 2 ≤ (2 * x) ^ 2 := by
        have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx_pos)
        nlinarith [sq_nonneg x, hsqx]
      calc Real.sqrt (x ^ 2 + (x * Real.sqrt x) ^ 2)
          ≤ Real.sqrt ((2 * x) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * x := Real.sqrt_sq (by positivity)
    have hL_le : L * euclidNorm (gamma x - gamma 0) ≤ 2 * M * x := by
      have hnonneg : 0 ≤ euclidNorm (gamma x - gamma 0) := Real.sqrt_nonneg _
      calc L * euclidNorm (gamma x - gamma 0)
          ≤ M * euclidNorm (gamma x - gamma 0) :=
            mul_le_mul_of_nonneg_right (le_max_left L 0) hnonneg
        _ ≤ M * (2 * x) := mul_le_mul_of_nonneg_left hgam_le hM_nonneg
        _ = 2 * M * x := by ring
    have hmain : (3 / 4 : ℝ) * Real.sqrt x ≤ 2 * M * x := by
      linarith [hLip x 0, hdiff_ge, hL_le]
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hcancel : (3 / 4 : ℝ) ≤ 2 * M * Real.sqrt x := by
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
      nlinarith
    have hupper : 2 * M * Real.sqrt x < 1 / 2 := by
      have h1 : 2 * M * Real.sqrt x ≤ 2 * M * (1 / (4 * M + 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have h2 : 2 * M * (1 / (4 * M + 1)) < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    linarith
