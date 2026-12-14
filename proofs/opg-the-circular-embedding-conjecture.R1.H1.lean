import OMAReductions.R_opg_the_circular_embedding_conjecture_R1

/-! Adapted from @AlfredMelson’s proof of the cycle case in @marcusbuffett’s reduction (PR #20318). -/

open OMA.S_opg_the_circular_embedding_conjecture SimpleGraph in
theorem OMA.solution : OMA.R_opg_the_circular_embedding_conjecture_R1.H1 := by
  classical
  rintro V _ G ⟨hcard, hconn, _⟩ hg
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let v : V := Classical.arbitrary V
  obtain ⟨p, hp, hverts⟩ := hg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (v := v) rfl (hconn.preconnected.exists_adj_of_nontrivial v)
  have hall : ∀ e ∈ G.edgeSet, e ∈ p.edges := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      exact Walk.adj_toSubgraph_iff_mem_edges.mp
        ((hp.adj_toSubgraph_iff_of_isCycles hg
          (hverts.symm ▸ ConnectedComponent.sound (hconn.preconnected a v)) b).mpr h)
  refine ⟨2, fun _ => ⟨v,p⟩, fun _ => hp, ?_, ?_⟩
  · intro e he
    simp [hall e he]
  · intro w e he f hf hwe hwf
    rcases eq_or_ne e f with rfl | h
    · exact .refl
    · exact .single ⟨0, h, hwe, hwf, hall e he, hall f hf⟩
