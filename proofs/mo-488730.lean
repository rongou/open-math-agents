import OMAStatements.S_mo_488730
import Mathlib

open OMA.S_mo_488730

theorem OMA.solution : type_of% @OMA.S_mo_488730.main := by
  intro H t w hH ht ht1 hw hn hi hc hfull
  have hv (a : ℝ) (ha : 0 < a) (s : ℝ) :
      volume (a * H) (fun u => a⁻¹ * w u) s = volume H w s := by
    unfold volume
    rw [intervalIntegral.integral_const_mul]
    field_simp
  have hm (a : ℝ) (ha : 0 < a) (s : ℝ) :
      centroid (a * H) (fun u => a⁻¹ * w u) s = a * centroid H w s := by
    unfold centroid
    simp_rw [show (fun u => u * (a⁻¹ * w u)) = fun u => a⁻¹ * (u * w u) by ext u; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_div_mul_left _ _ (inv_ne_zero ha.ne')]
    ring
  have valid (a : ℝ) (ha : 0 < a) : 0 < a * H ∧ Continuous (fun u => a⁻¹ * w u) ∧
      (∀ u, 0 ≤ a⁻¹ * w u) ∧ volume (a * H) (fun u => a⁻¹ * w u) 1 = volume H w 1 ∧
      volume (a * H) (fun u => a⁻¹ * w u) t = volume H w t :=
    ⟨mul_pos ha hH, continuous_const.mul hw, fun u => mul_nonneg (inv_nonneg.mpr ha.le) (hn u), hv _ ha _, hv _ ha _⟩
  refine ⟨2 * H, (1/2) * H, fun u => (2 : ℝ)⁻¹ * w u, fun u => (1/2 : ℝ)⁻¹ * w u, ?_, ?_⟩
  · rintro K v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact valid _ (by simp)
  · rw [hm _ (by simp) t, hm _ (by simp) t, hm _ (by simp) 1, hm _ (by simp) 1]
    norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

