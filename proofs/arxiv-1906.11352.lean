import OMAStatements.S_arxiv_1906_11352
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_11352.main := by
  intro m hm h F v g hh hF hv hg
  have hm2 : (0 : ℝ) < 2 * m := by linarith
  -- pointwise algebra
  have alg : ∀ r, 2 * m < r →
      v r = (2 * m / r) ^ 2 ∧ h r * F r ^ 2 = 1 / ((r / (2 * m)) ^ 4 - 1) ∧
      g r = ((h r) ^ 2)⁻¹ *
        (h r + 1 / ((r / (2 * m)) ^ 2 * (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2))) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hhr : h r = (r - 2 * m) / r := by rw [hh]; field_simp
    have hhpos : 0 < h r := by rw [hhr]; exact div_pos (by linarith) hr0
    have hQ : 0 < (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2) := by positivity
    have hFpos : 0 < F r := by rw [hF]; positivity
    have hF2 : F r ^ 2 = ((h r) ^ 2)⁻¹ /
        ((r / (2 * m)) ^ 2 * ((1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2))) := by
      rw [hF, div_pow, mul_pow, Real.sq_sqrt hQ.le, inv_pow]
    have hX : 1 < (r / (2 * m)) ^ 4 := by
      have : 1 < r / (2 * m) := by rw [lt_div_iff₀ hm2]; linarith
      nlinarith [pow_lt_pow_left₀ this zero_le_one (by norm_num : (4 : ℕ) ≠ 0)]
    have hX1 : (r / (2 * m)) ^ 4 - 1 ≠ 0 := by linarith
    have hK : h r * F r ^ 2 = 1 / ((r / (2 * m)) ^ 4 - 1) := by
      rw [hF2, eq_div_iff hX1, hhr]
      have : r - 2 * m ≠ 0 := by linarith
      field_simp
      ring
    refine ⟨?_, hK, ?_⟩
    · have hs : Real.sqrt (h r) * F r = Real.sqrt (h r * F r ^ 2) := by
        rw [Real.sqrt_mul hhpos.le, Real.sqrt_sq hFpos.le]
      rw [hv, hs, ← Real.sqrt_div (mul_nonneg hhpos.le (sq_nonneg _)), hK]
      set X := (r / (2 * m)) ^ 4 with hXdef
      have hX0 : X ≠ 0 := by linarith
      have e1 : 1 / (X - 1) / (1 + 1 / (X - 1)) = 1 / X := by
        rw [one_add_div hX1, sub_add_cancel, div_div_div_cancel_right₀ hX1]
      have e2 : 1 / X = ((2 * m / r) ^ 2) ^ 2 := by
        rw [hXdef]
        field_simp
      rw [e1, e2, Real.sqrt_sq (by positivity)]
    · rw [hg, hF2]
      have : h r ≠ 0 := hhpos.ne'
      field_simp
  have hmain : ∀ r, 2 * m < r →
      v r = (2 * m / r) ^ 2 ∧ HasDerivAt v (-(2 / r) * v r) r ∧
      h r * F r ^ 2 = 1 / ((r / (2 * m)) ^ 4 - 1) ∧
      g r = ((h r) ^ 2)⁻¹ *
        (h r + 1 / ((r / (2 * m)) ^ 2 * (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2))) := by
    intro r hr
    obtain ⟨a1, a2, a3⟩ := alg r hr
    refine ⟨a1, ?_, a2, a3⟩
    have hr0 : 0 < r := by linarith
    have k := ((hasDerivAt_id' r).inv hr0.ne').const_mul (2 * m)
    have hd := k.mul k
    have hev : v =ᶠ[𝓝 r] fun y : ℝ => 2 * m * y⁻¹ * (2 * m * y⁻¹) := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      rw [(alg y hy).1, div_eq_mul_inv]
      ring
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [a1]
    simp only [Pi.inv_apply]
    field_simp
    ring
  refine ⟨hmain, ?_⟩
  have hcont : ContinuousAt (fun r : ℝ => (1 - 2 * m / r) +
      1 / ((r / (2 * m)) ^ 2 * (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2))) (2 * m) := by
    have h1 : 2 * m ≠ 0 := hm2.ne'
    have h2 : (2 * m / (2 * m)) ^ 2 * (1 + 2 * m / (2 * m)) * (1 + (2 * m / (2 * m)) ^ 2) ≠ 0 := by
      rw [div_self h1]; norm_num
    fun_prop (disch := assumption)
  have hval : (1 - 2 * m / (2 * m)) +
      1 / ((2 * m / (2 * m)) ^ 2 * (1 + 2 * m / (2 * m)) * (1 + (2 * m / (2 * m)) ^ 2)) =
      (1 : ℝ) / 4 := by
    rw [div_self hm2.ne']; norm_num
  have ht := hcont.tendsto
  rw [hval] at ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 2 * m < r := hr
  have hr0 : 0 < r := by linarith
  have hne : h r ≠ 0 := by
    rw [hh]; have : 2 * m / r < 1 := by rw [div_lt_one hr0]; exact hr'
    linarith
  rw [(hmain r hr').2.2.2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_mul, hh]
