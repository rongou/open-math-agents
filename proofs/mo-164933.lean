import OMAStatements.S_mo_164933
import Mathlib

open OMA.S_mo_164933
open scoped Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y _hX hS
  have h1inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hW : (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [stackedCov, Matrix.inv_kronecker, h1inv]
  have hXt : (stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [stackedDesign, Matrix.one_apply, eq_comm]
  have hM : (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X =
      S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hXt, hW, stackedDesign]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have hMinv : ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ =
      S ⊗ₖ (Xᵀ * X)⁻¹ := by
    rw [hM, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv S hS]
  constructor
  · intro k j
    simp only [glsEstimate, olsEstimate]
    rw [hMinv, hXt, hW]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.mul_nonsing_inv S hS]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Ne.symm hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro k j₁ j₂
    simp only [glsCov]
    rw [hMinv, Matrix.kronecker_apply]
