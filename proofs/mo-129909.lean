import OMAStatements.S_mo_129909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  refine ⟨?_, ?_⟩
  · have h : OMA.S_mo_129909.detVec v j = ∑ r : Fin (k + 1),
        ((-1) ^ (r : ℕ) * Matrix.det (Matrix.of fun (a b : Fin k) => v (r.succAbove a) (j b))) • v r := by
      funext i
      simp only [OMA.S_mo_129909.detVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.of_apply, Fin.cons_zero, Matrix.submatrix, Fin.cons_succ]
      ring
    rw [h]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro l
    apply Matrix.det_zero_of_column_eq (i := 0) (j := l.succ) (Fin.succ_ne_zero l).symm
    intro r
    simp
