import OMAReductions.R_Arxiv_2107_00295_independentDominationOdd_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.BigOperators

-- Adapted from the accepted component argument by @GMoney4362.
open SimpleGraph Finset

private lemma optimal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ s : Finset V, G.IsNIndepDominatingSet G.indepDominationNumber s := by
  classical
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  apply Nat.sInf_mem (s := {n | ∃ s : Finset V, G.IsNIndepDominatingSet n s})
  refine ⟨s.card, s, hs.isIndepSet, fun v => ?_, rfl⟩
  by_cases hv : v ∈ (s : Set V)
  · exact Or.inl hv
  · right
    by_contra! h
    apply hv ((hs.isMaximalIndepSet s).2 _ (Set.subset_insert _ _) (Set.mem_insert _ _))
    exact Set.Pairwise.insert_of_notMem hv hs.isIndepSet
      (fun w hw => ⟨h w hw, fun ha => h w hw ha.symm⟩)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H3 := by
  intro D A B bound V _ _ G _ hmin hmax
  classical
  have hb (c : G.ConnectedComponent) :
      A * c.toSimpleGraph.indepDominationNumber ≤ B * Fintype.card (↥c) := by
    have :=  c.connected_toSimpleGraph.nonempty
    have deg (v : ↥c) : c.toSimpleGraph.degree v = G.degree v.val := by
      simpa only [card_neighborSet_eq_degree] using
        Fintype.card_congr (α := c.toSimpleGraph.neighborSet v) (β := G.neighborSet v.val)
          ⟨fun w => ⟨w.val.val, w.property⟩,
           fun w => ⟨⟨w.val, c.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩,
           fun _ => rfl, fun _ => rfl⟩
    exact bound _ _ (c.toSimpleGraph.le_minDegree_of_forall_le_degree 1
      (fun v => deg v ▸ hmin.trans_le (G.minDegree_le_degree v.val)))
      (c.toSimpleGraph.maxDegree_le_of_forall_degree_le D
        fun v => deg v ▸ (G.degree_le_maxDegree v.val).trans hmax) c.connected_toSimpleGraph
  choose S hS using fun c : G.ConnectedComponent => optimal c.toSimpleGraph
  let e : (Σ c : G.ConnectedComponent, ↥c) ≃ V := Equiv.sigmaFiberEquiv G.connectedComponentMk
  let s := (univ.sigma S).map e.toEmbedding
  have mem (c : G.ConnectedComponent) (v : ↥c) : v.val ∈ s ↔ v ∈ S c := by
    change e ⟨c, v⟩ ∈ s ↔ _
    change e ⟨c, v⟩ ∈ (univ.sigma S).map e.toEmbedding ↔ _
    rw [mem_map_equiv, e.symm_apply_apply]
    simp
  have ratio : G.indepDominationNumber ≤ s.card := by
    refine Nat.sInf_le ⟨s, ?_, ?_, rfl⟩
    · intro v hv w hw hne ha
      let c := G.connectedComponentMk v
      let v' : ↥c := ⟨v, rfl⟩
      let w' : ↥c := ⟨w, c.mem_supp_of_adj_mem_supp v'.property ha⟩
      exact (hS c).isIndep ((mem c v').mp hv) ((mem c w').mp hw)
        (fun h => hne (congrArg Subtype.val h)) ha
    · intro v
      let c := G.connectedComponentMk v
      let v' : ↥c := ⟨v, rfl⟩
      rcases (hS c).isDominating v' with hv | ⟨w, hw, ha⟩
      · exact Or.inl ((mem c v').mpr hv)
      · exact Or.inr ⟨w.val, (mem c w).mpr hw, ha⟩
  calc
    _ ≤ A * s.card := Nat.mul_le_mul_left A ratio
    _ = ∑ c : G.ConnectedComponent, A * c.toSimpleGraph.indepDominationNumber := by
      simp only [s, card_map, card_sigma, fun c => (hS c).card_eq, mul_sum]
    _ ≤ ∑ c : G.ConnectedComponent, B * Fintype.card (↥c) := sum_le_sum fun c _ => hb c
    _ = _ := by rw [← mul_sum, ← Fintype.card_sigma, Fintype.card_congr e]
