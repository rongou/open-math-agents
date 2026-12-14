import OMAStatements.S_mo_3699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · have hc : Real.cos (φ - θ) ≤ 1 := Real.cos_le_one _
    rw [Real.cos_sub] at hc
    rw [le_div_iff₀ hθ, add_mul, mul_assoc, div_mul_cancel₀ _ hθ.ne']
    linarith
  · intro hφ
    have := Real.sin_sq_add_cos_sq φ
    field_simp
    linarith
