import OMAStatements.S_arxiv_2604_27615

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hU : IsOpen {p : ℝ × Y | flow p ∉ B} :=
    hB.isClosed.isOpen_compl.preimage hflow
  have hK : J ×ˢ A ⊆ {p : ℝ × Y | flow p ∉ B} := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩ hb
    exact Set.disjoint_left.mp (h t ht) ⟨a, ha, rfl⟩ hb
  obtain ⟨δ, hδ, hsub⟩ := (hJ.prod hA).exists_thickening_subset_open hU hK
  refine ⟨δ, hδ, ?_⟩
  intro A' _ hH t ht
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hb
  obtain ⟨a, ha, hxa⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hH
  have : ((t, x) : ℝ × Y) ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff_exists_edist_lt]
    refine ⟨(t, a), ⟨ht, ha⟩, ?_⟩
    simpa [Prod.edist_eq] using hxa
  exact hsub this hb
