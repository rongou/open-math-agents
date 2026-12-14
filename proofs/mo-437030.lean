import OMAStatements.S_mo_437030
import Mathlib

-- Disproof: H1 and H2 are conjugate in SO(6). For the integer matrix N below, g = (sqrt 2 / 4) N has
-- g gᵀ = 1 and det g = det N / 512 = 1, and N a = b N for matching elements a of H1, b of H2.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_437030
open OMA.S_mo_437030

/-- `2 sqrt 2` times the conjugating rotation `g`. -/
def N : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, -1, -1, 1, 2, 0; -1, 1, 1, -1, 2, 0; 1, -1, 1, -1, 0, 2;
     -1, 1, -1, 1, 0, 2; 2, 2, 0, 0, 0, 0; 0, 0, 2, 2, 0, 0]

lemma N_mul_transpose : N * N.transpose = (8 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

lemma det_N : N.det = 512 := by
  simp [N, Matrix.det_succ_row_zero (n := 5), Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three, Fin.sum_univ_succ]
  norm_num

/-- The rotation `g = (sqrt 2 / 4) N`. -/
noncomputable def g : Matrix (Fin 6) (Fin 6) ℝ := (Real.sqrt 2 / 4) • N

lemma c_sq : Real.sqrt 2 / 4 * (Real.sqrt 2 / 4 * 8) = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [h]

lemma g_mul_transpose : g * g.transpose = 1 := by
  simp only [g, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    N_mul_transpose, c_sq, one_smul]

lemma det_g : g.det = 1 := by
  rw [g, Matrix.det_smul, det_N, Fintype.card_fin]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : (Real.sqrt 2 / 4) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 / 4 ^ 6 := by ring
  rw [this, h]
  norm_num

lemma g_mem : g ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr g_mul_transpose, det_g⟩

lemma g_inv : g⁻¹ = g.transpose := Matrix.inv_eq_right_inv g_mul_transpose

lemma key (A B : Matrix (Fin 6) (Fin 6) ℝ) (h : N * A = B * N) : g * A * g⁻¹ = B := by
  rw [g_inv]
  simp only [g, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h, Matrix.mul_assoc, N_mul_transpose, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_assoc,
    c_sq, one_smul]

/-- (12)(34). -/
def a₁ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
/-- (13)(24). -/
def a₂ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
/-- (14)(23). -/
def a₃ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
/-- (12)(56). -/
def b₂ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0]
/-- (34)(56). -/
def b₃ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0]

lemma H₁_eq : H₁ = {1, a₁, a₂, a₃} := rfl
lemma H₂_eq : H₂ = {1, a₁, b₂, b₃} := rfl

lemma h₁ : N * a₁ = a₁ * N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, a₁, Matrix.mul_apply, Fin.sum_univ_succ]
lemma h₂ : N * a₂ = b₂ * N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, a₂, b₂, Matrix.mul_apply, Fin.sum_univ_succ]
lemma h₃ : N * a₃ = b₃ * N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, a₃, b₃, Matrix.mul_apply, Fin.sum_univ_succ]

lemma conj_eq : (fun h => g * h * g⁻¹) '' H₁ = H₂ := by
  rw [H₁_eq, H₂_eq]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [key 1 1 (by rw [Matrix.mul_one, Matrix.one_mul]), key a₁ a₁ h₁, key a₂ b₂ h₂, key a₃ b₃ h₃]

end OMA.P_mo_437030

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437030.main) :=
  fun h => h.2 ⟨OMA.P_mo_437030.g, OMA.P_mo_437030.g_mem, OMA.P_mo_437030.conj_eq⟩
