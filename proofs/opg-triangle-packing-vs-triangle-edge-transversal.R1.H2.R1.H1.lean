import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1

-- Original proof by @Value-DD. Choose one edge from each member of the
-- clique finset, which is itself an edge-disjoint packing.
open Finset SimpleGraph

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1 := by
  classical
  intro V _ _ G k _ pack disj
  let T := G.cliqueFinset 3
  have hT (t : T) : G.IsNClique 3 t.val := mem_cliqueFinset_iff.mp t.property
  have hc := pack T (fun t ht => hT ⟨t, ht⟩) fun t ht s hs h =>
    disj t s (hT ⟨t, ht⟩) (hT ⟨s, hs⟩) h
  have pair (t : T) : ∃ a ∈ t.val, ∃ b ∈ t.val, a ≠ b := by
    have := (hT t).card_eq
    exact one_lt_card.mp (by omega)
  choose a ha b hb ne using pair
  let e (t : T) := s(a t, b t)
  refine ⟨T.attach.image e, (card_image_le.trans_eq card_attach).trans (by omega), ?_⟩
  intro t ht
  let u : T := ⟨t, mem_cliqueFinset_iff.mpr (ht.mono (deleteEdges_le _))⟩
  exact (deleteEdges_adj.mp (ht.1 (ha u) (hb u) (ne u))).2
    (mem_image_of_mem e (mem_attach T u))
