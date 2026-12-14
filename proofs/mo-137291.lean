import OMAStatements.S_mo_137291
import Mathlib
-- Credit: @pankajarm
open scoped Kronecker
open Matrix

theorem kp_eq_x2 {R : Type} [CommRing R] {m k : ℕ}
    (P : Matrix (Fin m) (Fin m) R) (L : Matrix (Fin k) (Fin k) R) :
    OMA.S_mo_137291.kTheoryProd P L = P ⊗ₖ L + (1 - P) ⊗ₖ (1 : Matrix (Fin k) (Fin k) R) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_137291.main := by
  intro R _ m k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P L₁ L₂ hP
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hPQ, sub_zero]
    constructor
    · simp only [kp_eq_x2]
      rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
    · simp only [kp_eq_x2, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        hP, hPQ, hQP, hQQ, mul_one, Matrix.zero_kronecker, add_zero, zero_add]
  · intro P L Li hP h1 h2
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hPQ, sub_zero]
    constructor
    · simp only [kp_eq_x2, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        hP, hPQ, hQP, hQQ, mul_one, Matrix.zero_kronecker, add_zero, zero_add, h1]
      rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
    · simp only [kp_eq_x2, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        hP, hPQ, hQP, hQQ, mul_one, Matrix.zero_kronecker, add_zero, zero_add, h2]
      rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  · intro P₁ P₂ L h1 h2 h12 h21
    constructor
    · simp only [kp_eq_x2, Matrix.zero_kronecker, zero_add, sub_zero,
        Matrix.one_kronecker_one]
    · have a1 : P₁ * (1 - P₂) = P₁ := by rw [mul_sub, mul_one, h12, sub_zero]
      have a2 : (1 - P₁) * P₂ = P₂ := by rw [sub_mul, one_mul, h12, sub_zero]
      have a3 : (1 - P₁) * (1 - P₂) = 1 - (P₁ + P₂) := by
        rw [sub_mul, one_mul, a1]; abel
      simp only [kp_eq_x2, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        h12, a1, a2, a3, mul_one, one_mul, Matrix.zero_kronecker, add_zero, zero_add, Matrix.add_kronecker]
      abel
  · intro P U Ui L V Vi hU hV
    have e : U * (1 - P) * Ui = 1 - U * P * Ui := by
      rw [mul_sub, sub_mul, mul_one, hU]
    simp only [kp_eq_x2, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        mul_one, hV, e]
