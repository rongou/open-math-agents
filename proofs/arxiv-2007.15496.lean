import OMAStatements.S_arxiv_2007_15496

open OMA.S_arxiv_2007_15496

theorem OMA.term_eq {d : ℕ} (μ x y : Point d) (O : Point d ≃ₗᵢ[ℝ] Point d) :
    dist (μ + O x) (O y) ^ 2 =
      (‖μ‖ ^ 2 + 2 * inner ℝ μ (O x)) - 2 * inner ℝ μ (O y) + dist x y ^ 2 := by
  simp_rw [dist_eq_norm]
  have h1 : μ + O x - O y = μ + O (x - y) := by rw [map_sub]; abel
  rw [h1, norm_add_sq_real, LinearIsometryEquiv.norm_map, map_sub, inner_sub_right]
  ring

theorem OMA.sum_eq {n d : ℕ} (z grid : Fin n → Point d) (μ : Point d)
    (O : Point d ≃ₗᵢ[ℝ] Point d) (q : Equiv.Perm (Fin n)) :
    (∑ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2) =
      ((∑ i, (‖μ‖ ^ 2 + 2 * inner ℝ μ (O (z i)))) - 2 * ∑ i, inner ℝ μ (O (grid i)))
        + ∑ i, dist (z i) (grid (q i)) ^ 2 := by
  simp_rw [OMA.term_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Equiv.sum_comp q (fun i => inner ℝ μ (O (grid i)))]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496.main := by
  intro n d nR z grid μ O p
  refine ⟨?_, ?_, ?_⟩
  · unfold IsAssignment
    simp only [OMA.sum_eq z grid μ O]
    exact forall_congr' fun q => add_le_add_iff_left _
  · intro i
    simp [rank]
  · intro i j
    simp [direction, real_inner_smul_left, real_inner_smul_right]
