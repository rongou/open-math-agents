import OMAStatements.S_mo_243756
import Mathlib

open OMA.S_mo_243756 in
-- Explicit 2x2 example: A and B are symmetric positive definite but A^2 + AB + BA is not.
theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro x y hxy
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with h | h
      · have := sq_pos_of_ne_zero h; positivity
      · have := sq_pos_of_ne_zero h; positivity
    constructor
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases hxy with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg y]
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg x]
    · simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  · simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply]
    norm_num
