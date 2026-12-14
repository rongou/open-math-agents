import OMAReductions.R_opg_jones_conjecture_R1

-- Adapted from LD's proof in PR #76648.

open SimpleGraph OMA.S_opg_jones_conjecture in
theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H2 := by
  intro V _ G e _ hb
  have avoids {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
      ∀ d ∈ p.edges, d ∉ ({e} : Set (Sym2 V)) := by
    rintro d hd rfl
    exact hb.notMem_edges_of_isCycle hp hd
  constructor
  · unfold feedbackVertexNumber
    congr 1
    ext k
    refine exists_congr fun X => and_congr_right fun _ => ⟨fun h => h.anti (fun _ _ ha =>
      G.deleteEdges_le {e} ha), ?_⟩
    intro h v p hp
    let f := Embedding.induce (G := G) ((X : Set V)ᶜ)
    have ha := avoids (hp.map (f := f.toHom) f.injective)
    rw [Walk.edges_map] at ha
    have edge : ∀ d ∈ p.edges, d ∈ ((G.deleteEdges {e}).induce ((X : Set V)ᶜ)).edgeSet := by
      intro d hd
      induction d using Sym2.inductionOn with
      | _ a b =>
        show (G.deleteEdges {e}).Adj a.val b.val
        rw [deleteEdges_adj]
        exact ⟨p.edges_subset_edgeSet hd, ha _ (List.mem_map_of_mem hd)⟩
    exact h (p.transfer _ edge) (hp.transfer _)
  · unfold cyclePackingNumber
    congr 1
    ext k
    constructor
    · rintro ⟨c,hc,hd⟩
      exact ⟨fun i => ⟨(c i).1, (c i).2.mapLe (G.deleteEdges_le _)⟩, fun i => (hc i).mapLe _,
        by simpa only [Walk.support_mapLe_eq_support] using hd⟩
    · rintro ⟨c,hc,hd⟩
      exact ⟨fun i => ⟨(c i).1, (c i).2.toDeleteEdges _ (avoids (hc i))⟩,
        fun i => Walk.IsCycle.toDeleteEdges G {e} (hc i) (avoids (hc i)), by simpa only [Walk.support_transfer] using hd⟩
