import OMAStatements.S_mo_311744
import Mathlib

open Matrix OMA.S_mo_311744

-- A has eigenvalues 1, 2, 3. The quadratic form evaluated at (-1, 12, 0)
-- equals -12 * d 0 - 24 * d 1 for every admissible diagonal scaling.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311744.main) := by
  intro h
  let A : Matrix _ _ ℝ := !![6,1,2; 1,0,-1; -6,0,0]
  let P : Matrix _ _ ℝ := !![1,2,3; 7,4,3; -6,-6,-6]
  let eig : _ → ℝ := ![1,2,3]
  obtain ⟨δ, d, hδ, heq, hle, hpos⟩ := h 3 1 (by decide) (by decide) A
    (by
      refine ⟨P, eig, ?_, ?_, ?_⟩
      · norm_num [P, det_fin_three, cons_val_two]
      · intro i
        fin_cases i <;> norm_num [eig]
      · ext i j
        rw [Matrix.mul_diagonal]
        fin_cases i <;> fin_cases j <;>
          norm_num [mul_apply, Fin.sum_univ_succ, A, P, eig, cons_val_two])
    (by
      refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
      all_goals (first | intro j; fin_cases j | skip) <;> norm_num [A, cons_val_two])
  let v : Fin 3 → ℝ := ![-1,12,0]
  have hquad := hpos.dotProduct_mulVec_nonneg v
  norm_num [dotProduct, mulVec, vecMul_diagonal, v, A, Fin.sum_univ_succ, cons_val_two] at hquad
  linarith [heq 0 (by decide), hle 1 (by decide)]
