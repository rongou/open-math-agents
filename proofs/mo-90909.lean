import OMAStatements.S_mo_90909
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Convex.Basic

open OMA.S_mo_90909

theorem OMA.solution : type_of% @OMA.S_mo_90909.main := by
  intro H _ _ S hS δ hδ0 hδ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc ‖a • x + b • y‖
          ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 1 := by linarith
    · intro u hu
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc |a * @inner ℝ _ _ x u + b * @inner ℝ _ _ y u|
          ≤ |a * @inner ℝ _ _ x u| + |b * @inner ℝ _ _ y u| := abs_add_le _ _
        _ = a * |@inner ℝ _ _ x u| + b * |@inner ℝ _ _ y u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 - δ) + b * (1 - δ) := add_le_add
            (mul_le_mul_of_nonneg_left (hx.2 u hu) ha)
            (mul_le_mul_of_nonneg_left (hy.2 u hu) hb)
        _ = 1 - δ := by rw [← add_mul, hab, one_mul]
  · intro x hx
    refine ⟨by simpa using hx.1, fun a ha => ?_⟩
    rw [inner_neg_left, abs_neg]
    exact hx.2 a ha
  · have heq : truncBall S δ =
        {x : H | ‖x‖ ≤ 1} ∩ ⋂ a ∈ S, {x : H | |@inner ℝ _ _ x a| ≤ 1 - δ} := by
      ext x
      simp [truncBall]
    rw [heq]
    refine (isClosed_le continuous_norm continuous_const).inter ?_
    refine isClosed_biInter fun a _ => ?_
    exact isClosed_le (continuous_id.inner continuous_const).abs continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨by linarith, fun a ha => ?_⟩
    calc |@inner ℝ _ _ x a|
        ≤ ‖x‖ * ‖a‖ := abs_real_inner_le_norm x a
      _ = ‖x‖ := by rw [hS a ha, mul_one]
      _ ≤ 1 - δ := hx
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1
