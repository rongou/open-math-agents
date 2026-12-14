import OMAStatements.S_mo_354165

-- Problem: countable graphs with 4-colourable initial segments (MathOverflow 354165)
-- Credit: @yhay81
-- Compactness (de Bruijn-Erdos, `nonempty_hom_of_forall_finite_subgraph_hom`): every finite
-- subgraph lies in an initial segment `{v | v < n + 1}`, whose 4-colouring restricts to it.

namespace OMA.P354165

theorem col : ∀ G : SimpleGraph ℕ,
    (∀ n : ℕ, (G.induce {v : ℕ | v < n}).Colorable 4) → G.Colorable 4 := by
  intro G h
  refine SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom (F := ⊤) ?_
  intro G' hfin
  have hb := hfin.bddAbove
  have hn : ∀ v ∈ G'.verts, v ≤ hb.choose := hb.choose_spec
  have C := (h (hb.choose + 1)).some
  refine
    { toFun := fun v => C ⟨v.1, Nat.lt_succ_of_le (hn v.1 v.2)⟩
      map_rel' := ?_ }
  intro a b hab
  have hG : G.Adj a.1 b.1 := G'.adj_sub hab
  exact C.valid (by simpa using hG)

end OMA.P354165

theorem OMA.solution : type_of% @OMA.S_mo_354165.main := OMA.P354165.col
