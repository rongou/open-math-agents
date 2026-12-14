import OMAStatements.S_arxiv_2609_06821

open OMA.S_arxiv_2609_06821

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06821.main := by
  intro V _ T _ hT
  intro leaves internal
  have hE := hT.card_edgeFinset
  have hS := T.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib]
    have h2 : (∑ v, (T.degree v : ℤ)) = 2 * (T.edgeFinset.card : ℤ) := by exact_mod_cast hS
    have h3 : (T.edgeFinset.card : ℤ) + 1 = (Fintype.card V : ℤ) := by exact_mod_cast hE
    rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => T.degree v = 1) (fun v => ((T.degree v : ℤ) - 2))
  have hleaf : ∑ v ∈ leaves, ((T.degree v : ℤ) - 2) = -(leaves.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp
    · intro v hv
      simp only [leaves, Finset.mem_filter] at hv
      rw [hv.2]
      norm_num
  have h1 : (leaves.card : ℤ) = 2 + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) := by
    have h4 : ∑ v ∈ leaves, ((T.degree v : ℤ) - 2)
        + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) = -2 := by
      rw [← hsum]
      exact hsplit
    linarith
  refine ⟨h1, fun h3 => ?_⟩
  have h5 : ∑ v ∈ internal, ((T.degree v : ℤ) - 2) = (internal.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro v hv
      rw [h3 v hv]
      norm_num
  linarith
