import OMAStatements.S_mo_109569

open OMA.S_mo_109569 Matrix Polynomial
open scoped BigOperators

private theorem degree_det_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ 1) : M.det.natDegree ≤ n := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g hg
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
  · rw [hs, one_smul]
    exact (natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h (g i) i))
  · rw [hs, Units.neg_smul, one_smul, natDegree_neg]
    exact (natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h (g i) i))

private theorem eval_matrix_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (z : ℂ) :
    M.det.eval z = (M.map (Polynomial.eval z)).det := by
  exact (Polynomial.evalRingHom z).map_det M

theorem OMA.solution : type_of% @OMA.S_mo_109569.main := by
  classical
  intro n A x hdet _ _
  let b := A *ᵥ x
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.of fun i j => C (A i j) + (if i = j then X else 0)
  have hM : ∀ i j, (M i j).natDegree ≤ 1 := by
    intro i j
    dsimp [M]
    split_ifs <;> compute_degree <;> omega
  let N := fun i : Fin n => M.updateCol i (fun j => C (b j))
  have hN : ∀ i j l, ((N i) j l).natDegree ≤ 1 := by
    intro i j l
    dsimp only [N]
    rw [Matrix.updateCol_apply]
    split_ifs <;> simp [hM]
  refine ⟨∑ i : Fin n, C (x i) * (N i).det, M.det, ?_, degree_det_bound M hM, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (degree_det_bound _ (hN i))
  intro k hk
  have he : M.map (Polynomial.eval (k : ℂ)) = shifted A k := by
    ext i j
    by_cases hij : i = j <;> simp [M, shifted, Matrix.one_apply, hij]
  have heN (i : Fin n) : (N i).map (Polynomial.eval (k : ℂ)) =
      (shifted A k).updateCol i b := by
    simp [N, Matrix.map_updateCol, he, Function.comp_def]
  rw [eval_matrix_det, he]
  refine ⟨hdet k hk, ?_⟩
  apply (eq_div_iff (hdet k hk)).2
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_matrix_det, heN, ← Matrix.cramer_apply]
  have hc := Matrix.det_smul_inv_mulVec_eq_cramer (shifted A k) b
    (isUnit_iff_ne_zero.mpr (hdet k hk))
  change value A x k * (shifted A k).det = x ⬝ᵥ (Matrix.cramer (shifted A k) b)
  rw [← hc, dotProduct_smul]
  simp [value, b, smul_eq_mul, mul_comm]
