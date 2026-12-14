import OMAStatements.S_mo_109471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb v
  have hb2 : ‖b‖ ^ 2 ≠ 0 := by positivity
  have hv : inner ℝ b v = c := by
    simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨hv, fun hx => ?_⟩
  have h0 : inner ℝ v (x - v) = (0:ℝ) := by
    simp only [v, inner_smul_left, inner_sub_right]
    simp only [v] at hv
    rw [hx, hv]; simp
  have := norm_add_sq_real v (x - v)
  rw [add_sub_cancel] at this
  rw [this, h0]; ring
