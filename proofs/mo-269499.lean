import OMAStatements.S_mo_269499
import Mathlib

open Matrix

namespace OMA.S_mo_269499

noncomputable def P0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1/2, 1/2; 0, 1/2, 1/2]
noncomputable def Y0 : Matrix (Fin 2) (Fin 3) ℝ := !![-1, 1, 1; 1, -1/2, -1/2]
def x0 : Fin 3 → ℝ := ![2, 1, 1]

theorem aux : ¬ (type_of% @OMA.S_mo_269499.main) := by
  intro h
  have hx : ∀ i, 0 < x0 i := by
    intro i; fin_cases i <;> simp [x0]
  have h1 : P0ᵀ = P0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0]
  have h2 : P0 * P0 = P0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P0, mul_apply, Fin.sum_univ_succ]
  have h3 : P0 * designMatrix x0 = designMatrix x0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P0, designMatrix, x0, mul_apply, Fin.sum_univ_succ]
  have h4 : ∃ Y : Matrix (Fin 2) (Fin 3) ℝ, P0 = designMatrix x0 * Y := by
    refine ⟨Y0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P0, Y0, designMatrix, x0, mul_apply, Fin.sum_univ_succ]
  have key := h 3 x0 hx P0 h1 h2 h3 h4 ![1,1,2] ![1,1,1] ![1,1,2]
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp) 0
  norm_num [P0, designMatrix, x0, mul_apply, Fin.sum_univ_succ, diagonal_apply, transpose_apply] at key

end OMA.S_mo_269499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269499.main) := OMA.S_mo_269499.aux

