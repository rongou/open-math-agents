import OMAStatements.S_mo_208158
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_208158.main := by
  intro a b x₀ y₀ z₀ hb hba hne h
  have ha : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hz : z₀ ≠ 0 := by
    intro hz
    rw [hz] at h
    have hx : x₀ = 0 := by
      by_contra hx
      have : 0 < x₀ ^ 2 := by positivity
      nlinarith [sq_nonneg y₀, mul_pos ha this, mul_nonneg hb0.le (sq_nonneg y₀)]
    have hy : y₀ = 0 := by
      by_contra hy
      have : 0 < y₀ ^ 2 := by positivity
      nlinarith [sq_nonneg x₀, mul_pos hb0 this, mul_nonneg ha.le (sq_nonneg x₀)]
    exact hne ⟨hx, hy, hz⟩
  have hab : a * b ≠ 0 := (mul_pos ha hb0).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact neg_ne_zero.mpr (mul_ne_zero hab (pow_ne_zero 2 hz))
  · rw [det_fin_three]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_two, empty_val', cons_val_fin_one, head_cons,
      tail_cons, head_fin_const]
    have key : -(a * b) * (a * x₀) * (a * b * x₀) * z₀ - -(a * b) * (a * x₀) * 0 * (b * y₀)
        - -(a * b) * (b * y₀) * -(a * b * y₀) * z₀ + -(a * b) * (b * y₀) * 0 * (a * x₀)
        + a * b * z₀ * -(a * b * y₀) * (b * y₀) - a * b * z₀ * (a * b * x₀) * (a * x₀)
        = -2 * (a * b) ^ 2 * z₀ ^ 3 := by
      rw [show z₀ ^ 3 = z₀ * (a * x₀ ^ 2 + b * y₀ ^ 2) by rw [h]; ring]; ring
    rw [key]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hab)) (pow_ne_zero 3 hz)
  · intro x y z
    simp [OMA.S_mo_208158.f₀, mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (a * b * (a * x ^ 2 + b * y ^ 2)) * h
