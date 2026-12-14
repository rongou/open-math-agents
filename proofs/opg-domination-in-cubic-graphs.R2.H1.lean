import OMAReductions.R_opg_domination_in_cubic_graphs_R2
open Finset

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R2.H1 := by
  intro V _ _ G _ hreg hk hn
  have h3 := hk.1
  have h4 : Fintype.card V = 4 := by omega
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨{v}, fun w => ?_, by rw [card_singleton, h4]; norm_num⟩
  by_cases hw : w = v
  · left; simp [hw]
  · right
    refine ⟨v, mem_singleton_self v, ?_⟩
    have hsub : G.neighborFinset w ⊆ univ.erase w := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact mem_erase.mpr ⟨fun h => by subst h; exact G.irrefl hu, mem_univ u⟩
    have hcard : (univ.erase w).card ≤ (G.neighborFinset w).card := by
      rw [card_erase_of_mem (mem_univ w), card_univ, h4,
        SimpleGraph.card_neighborFinset_eq_degree, hreg w]
    have heq := eq_of_subset_of_card_le hsub hcard
    have hv : v ∈ G.neighborFinset w := by
      rw [heq]; exact mem_erase.mpr ⟨fun h => hw h.symm, mem_univ v⟩
    exact (SimpleGraph.mem_neighborFinset G w v).mp hv
