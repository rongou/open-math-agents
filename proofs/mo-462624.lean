import OMAStatements.S_mo_462624
import Mathlib

open OMA.S_mo_462624 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  simp only [M, Ω, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, transpose_one,
    transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    Matrix.mul_neg]
  constructor
  · rintro ⟨-, -, h3, -, -, -, h4⟩
    refine ⟨?_, ?_⟩
    · funext i
      have := congrFun (congrFun h3 (Sum.inr i)) ()
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this
    · rw [← sub_eq_add_neg, sub_eq_zero] at h4
      exact h4.symm
  · rintro ⟨rfl, hB⟩
    have hC : (of fun i (_ : Unit) => ((0 : Fin n → ℝ) ⊕ᵥ (0 : Fin n → ℝ)) i) = 0 := by
      ext i j; cases i <;> rfl
    rw [hC, hB]
    simp
