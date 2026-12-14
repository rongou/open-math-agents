import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2
-- Credit: @dogaozden

/-- ω ≤ Δ + 1: a vertex of a maximum clique is adjacent to the other clique vertices. -/
private theorem clique_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.cliqueNum ≤ G.maxDegree + 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_cases h : s.Nonempty
  · obtain ⟨v, hv⟩ := h
    have sub : s.erase v ⊆ G.neighborFinset v := fun w hw =>
      (G.mem_neighborFinset _ _).2 (hs.isClique hv (Finset.mem_erase.1 hw).2 (Finset.mem_erase.1 hw).1.symm)
    have := (Finset.card_le_card sub).trans_eq (G.card_neighborFinset_eq_degree v)
    rw [Finset.card_erase_of_mem hv, hs.card_eq] at this
    have := G.degree_le_maxDegree v
    omega
  · have hc := hs.card_eq
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hc
    omega

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2.H1 := by
  intro V _ _ G _ h
  calc 2 * G.chromaticNumber ≤ 2 * (G.cliqueNum : ℕ∞) := by gcongr
       _ ≤ _ := by exact_mod_cast (show 2 * G.cliqueNum ≤ G.cliqueNum + G.maxDegree + 2 by
                      have := clique_bound G
                      omega)
