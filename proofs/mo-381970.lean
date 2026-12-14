import OMAStatements.S_mo_381970

open OMA.S_mo_381970 Equiv Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381970.main) := fun h => by
  let A (σ) := cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) σ
  have hd (σ) (B : Matrix _ _ ℝ) (he : A σ = B.submatrix finProdFinEquiv finProdFinEquiv) : (A σ).det = B.det := by
    rw [he, det_submatrix_equiv_self]
  have d1 : (A 1).det = 400 := by
    rw [hd 1 !![3,0,1,0,1,0; 0,3,0,1,0,1; 1,0,3,0,1,0; 0,1,0,3,0,1; 1,0,1,0,3,0; 0,1,0,1,0,3] (by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [A, cyclicBlockMatrix, submatrix, finProdFinEquiv])]
    eval_det
  have d2 : (A (swap 0 1)).det = 320 := by
    rw [hd _ !![3,0,1,0,0,1; 0,3,0,1,1,0; 1,0,3,0,1,0; 0,1,0,3,0,1; 0,1,1,0,3,0; 1,0,0,1,0,3] (by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        norm_num [A, cyclicBlockMatrix, submatrix, finProdFinEquiv, Equiv.swap_apply_def])]
    eval_det
  have ha := h 3 2 (by simp) (by simp) (by simp) (fun _ => 3) (fun _ => 1)
  rw [averageDeterminant, show (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} by decide,
    Finset.sum_pair (by decide), d1, d2, show Fintype.card (Perm (Fin 2)) = 2 by decide] at ha
  norm_num at ha
