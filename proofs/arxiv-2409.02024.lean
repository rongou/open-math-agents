import OMAStatements.S_arxiv_2409_02024

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := by
  intro R _ n x
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j : Fin (n + 1) => x j ^ (i : ℕ)
  let P : R[X] := ∏ k : Fin (n + 1), (X - C (x k))
  have hP_deg : P.natDegree = n + 1 := by
    simp [P, natDegree_finsetProd_X_sub_C_eq_card]
  have hP_monic : P.Monic := monic_prod_X_sub_C x Finset.univ
  have hP_lead : P.coeff (n + 1) = 1 := by
    rw [← hP_deg]
    exact hP_monic.leadingCoeff
  have hP_next : P.coeff n = -∑ k, x k := by
    simpa [P] using prod_X_sub_C_coeff_card_pred Finset.univ x (by simp)
  let c : Fin (n + 1) → R := fun k =>
    if k = Fin.last n then ∑ m, x m else -P.coeff (k : ℕ)
  have h_row : (∑ k, (c k) • V k) = fun j => x j ^ (n + 1) := by
    ext j
    have heval : P.eval (x j) = 0 := by
      simp [P, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
    rw [eval_eq_sum_range, hP_deg, Finset.sum_range_succ, hP_lead, one_mul,
      Finset.sum_range_succ, hP_next] at heval
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, of_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [c, ↓reduceIte, Fin.castSucc_ne_last, Fin.val_castSucc,
      Fin.val_last, neg_mul, Finset.sum_neg_distrib]
    rw [← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * x j ^ k) n] at heval
    linear_combination -heval
  have h_mat : (Matrix.of fun i j : Fin (n + 1) =>
        x j ^ (if i = Fin.last n then n + 1 else (i : ℕ))) =
      V.updateRow (Fin.last n) (∑ k, (c k) • V k) := by
    ext i j
    rw [h_row]
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · simp [hi, V]
  rw [h_mat, det_updateRow_sum]
  simp [c, V]
