import OMAStatements.S_mo_270449
import Mathlib

/-!
Square Cauchy-Schwarz on each projection. The product area is one,
so cancellation gives the curvature identities and the bracket controls strictness.
-/

open OMA.S_mo_270449 in
theorem OMA.solution : type_of% @OMA.S_mo_270449.main := by
  intro P F V _ _ _ _ _ _ R S X Y v hx hy hxy
  have ha : prodAreaSq X Y = 1 := by simp [prodAreaSq, hx, hy, hxy]
  have hv : 0 ≤ (3 / 4 : ℝ) * ‖v‖ ^ 2 := by positivity
  unfold assocSecCurv secCurv
  rw [ha, div_one]
  unfold prodInner at hx hy hxy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hx hy
    unfold areaSq
    simp only [real_inner_self_eq_norm_sq]
    have bound (a b c : ℝ) (h : |c| ≤ a * b)
        (u : a ^ 2 ≤ 1) (w : b ^ 2 ≤ 1) :
        0 ≤ a ^ 2 * b ^ 2 - c ^ 2 ∧ a ^ 2 * b ^ 2 - c ^ 2 ≤ 1 := by
      have l := pow_le_pow_left₀ (abs_nonneg c) h 2
      rw [sq_abs, mul_pow] at l
      exact ⟨sub_nonneg.mpr l, (sub_le_self _ (sq_nonneg c)).trans
        ((mul_le_mul u w (sq_nonneg b) zero_le_one).trans (by norm_num))⟩
    have h := bound _ _ _ (abs_real_inner_le_norm X.1 Y.1)
      (by nlinarith [sq_nonneg ‖X.2‖]) (by nlinarith [sq_nonneg ‖Y.2‖])
    exact ⟨h.1, h.2, bound _ _ _
      (abs_real_inner_le_norm X.2 Y.2) (by nlinarith [sq_nonneg ‖X.1‖])
      (by nlinarith [sq_nonneg ‖Y.1‖])⟩
  · intro hp hf
    rw [mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hf]
  · intro hz hp
    rw [hz, add_zero, mul_div_cancel₀ _ hp]
    exact ⟨rfl, le_add_of_nonneg_right hv⟩
  · intro x y z
    have h : areaSq X.1 Y.1 = 1 := by
      simpa only [prodAreaSq, prodInner, x, y, inner_zero_right, add_zero, areaSq] using ha
    rw [x, y, z, add_zero, h, div_one]
    refine ⟨rfl, rfl, le_add_of_nonneg_right hv, ?_⟩
    constructor
    · intro lt eq
      simp [eq] at lt
    · intro ne
      exact lt_add_of_pos_right _ (by positivity)
