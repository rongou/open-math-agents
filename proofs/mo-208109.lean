import OMAStatements.S_mo_208109

-- Credit: @Aranduil
open Matrix Unitary OMA.S_mo_208109

private theorem secondMoment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    (∑ i, (h.eigenvalues i)^2) = ∑ i, ∑ j, (A i j)^2 := by
  classical
  have ht : (A * A).trace = ∑ i, (h.eigenvalues i)^2 := by
    conv_lhs =>
      congr
      rw [h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
        conjStarAlgAut_apply]
    rw [trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
    simp [sq]
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, A i j * A j i) = _
  apply Finset.sum_congr rfl
  intro j _
  have hs : A j i = A i j := by simpa using h.apply i j
  rw [hs, sq]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  classical
  intro n d x
  have hD : (D x).IsHermitian := by ext i j; simp [D, dist_comm]
  have hH : (H x).IsHermitian := by ext i j; simp [H, dist_comm]
  refine ⟨hD, hH, ?_⟩
  dsimp only
  rw [secondMoment hD, secondMoment hH]
  let a : Fin n × Fin n → ℝ := fun p => dist (x p.1) (x p.2)^2
  have ha (p : Fin n × Fin n) : 0 ≤ a p := sq_nonneg _
  have hlow := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun p _ => ha p)
  have hupp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n × Fin n => (1 : ℝ)) a
  refine ⟨rfl, ?_, ?_⟩
  · simpa [Fintype.sum_prod_type, a, H, D] using hlow
  · simpa [Fintype.sum_prod_type, a, H, D, sq] using hupp
