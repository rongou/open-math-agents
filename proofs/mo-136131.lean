import OMAStatements.S_mo_136131
import Mathlib

open MvPolynomial OMA.S_mo_136131

theorem OMA.solution : type_of% @OMA.S_mo_136131.main := by
  intro q hq
  let X₀ : MvPolynomial (Fin 3) (ZMod q) := X 0
  let S := X₀ ^ 2 - X₀
  let P := C (3 : ZMod q) * X₀ ^ 2 - C (2 : ZMod q) * X₀ ^ 3
  refine ⟨S, P, ?_, ?_, ?_, ?_⟩
  · rw [show S = X₀ ^ 2 + -X₀ by simp [S, sub_eq_add_neg]]
    rw [totalDegree_add_eq_left_of_totalDegree_lt]
    · simp [X₀, totalDegree_X_pow]
    · simp [X₀, totalDegree_X_pow]
  · rw [show P = C (3 : ZMod q) * X₀ ^ 2 + -(C (2 : ZMod q) * X₀ ^ 3) by
      simp [P, sub_eq_add_neg]]
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simp [X₀, totalDegree_X_pow])
    · rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by simp [X₀, totalDegree_X_pow])
  · intro x v hx _
    have hx' : x 0 * (x 0 - 1) = 0 := by
      simp [S, X₀] at hx
      linear_combination hx
    have hx0 : x 0 = 0 ∨ x 0 = 1 := by
      simpa [sub_eq_zero] using mul_eq_zero.mp hx'
    unfold differential
    apply Finset.sum_eq_zero
    intro i _
    have hi : eval x (pderiv i P) = 0 := by
      simp [P, pderiv_C_mul, pderiv_pow, X₀]
      rcases hx0 with h | h <;> simp [h] <;> ring
    rw [hi, zero_mul]
  · refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
    · simp [S, X₀]
    · simp [S, X₀]
    · simp [P, X₀]
      norm_num
