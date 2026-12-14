import OMAStatements.S_mo_430216
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  intro E _ _ _ R k r hS hk hB U V Vpp hU hV hVpp
  obtain ⟨h1, h2, h3, _⟩ := hS
  refine ⟨by rw [hVpp, norm_neg], ?_⟩
  have symm : ∀ X Z : E, ⟪R X U U, Z⟫_ℝ = ⟪R Z U U, X⟫_ℝ := by
    intro X Z
    rw [h3 X U U Z, h1 U Z X, inner_neg_left, h2 Z U X U]
    ring
  set c := k * ‖U‖ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have up : ∀ X : E, ⟪R X U U, X⟫_ℝ ≤ c * ‖X‖ ^ 2 := by
    intro X
    have := (hB X U).2
    nlinarith [sq_nonneg ⟪X, U⟫_ℝ]
  set W := R V U U with hW
  have quad : ∀ t : ℝ, 0 ≤ ⟪R W U U, W⟫_ℝ * (t * t) + (2 * ⟪R V U U, W⟫_ℝ) * t + ⟪R V U U, V⟫_ℝ := by
    intro t
    have := (hB (V + t • W) U).1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right] at this
    rw [symm W V] at this
    nlinarith
  have hd := discrim_le_zero quad
  unfold discrim at hd
  have hWW : ⟪R V U U, W⟫_ℝ = ‖W‖ ^ 2 := by rw [← hW, real_inner_self_eq_norm_sq]
  rw [hWW] at hd
  have a1 := up W
  have a2 := up V
  have p1 := (hB W U).1
  have p2 := (hB V U).1
  have key : ‖W‖ ≤ c * ‖V‖ := by
    have hw0 := norm_nonneg W
    have hv0 := norm_nonneg V
    have h4 : (‖W‖ ^ 2) ^ 2 ≤ (c * ‖W‖ * ‖V‖) ^ 2 := by
      nlinarith [mul_le_mul a1 a2 p2 (by positivity)]
    have h5 : ‖W‖ ^ 2 ≤ c * ‖W‖ * ‖V‖ := (sq_le_sq₀ (by positivity) (by positivity)).1 h4
    rcases eq_or_lt_of_le hw0 with h | h
    · rw [← h]; positivity
    · nlinarith
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg U) hU
  have hU2 : ‖U‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg U) hU.le 2
  calc ‖W‖ ≤ c * ‖V‖ := key
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hV.le hc0
    _ = k * ‖U‖ ^ 2 := by simp [hc]
    _ ≤ k * r ^ 2 := mul_le_mul_of_nonneg_left hU2 hk

