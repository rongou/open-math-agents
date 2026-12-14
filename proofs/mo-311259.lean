import OMAStatements.S_mo_311259
import Mathlib

open OMA.S_mo_311259 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311259.main) := by
  intro h
  let M := blockMatrix 1 2 1
  obtain ⟨P, Q, e, hPQ, hQP, hM⟩ := h 1 one_pos 2 two_pos 1
  have sq0 : (M + 1) * (M + 1) = 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M, blockMatrix, endpointMatrix, Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
  let D : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := diagonal fun i => e i + 1
  have hD : P * D * Q = M + 1 := by
    dsimp [M]; rw [hM, show D = diagonal e + 1 by ext i j; by_cases hi : i = j <;> simp [D, hi],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPQ]
  have hD2 : D * D = 0 := by
    have key : Q * ((P * D * Q) * (P * D * Q)) * P = D * D := by
      simp only [Matrix.mul_assoc]; simp only [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, Matrix.mul_one]
    rw [← key, hD, sq0, Matrix.mul_zero, Matrix.zero_mul]
  have hD0 : D = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; have hi := congrFun (congrFun hD2 i) i
      simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.zero_apply] at hi ⊢
      exact mul_self_eq_zero.1 hi
    · simp [D, hij]
  have h01 := congrFun (congrFun hD (.inl 0)) (.inr 0)
  simp [hD0, M, blockMatrix] at h01
