import OMAStatements.S_opg_oriented_trees_in_n_chromatic_digraphs

/-!
# Oriented trees in n-chromatic digraphs: reduction R2

Credit: @bigdegenenergy (reduction); statement credit @LAPRAI.

Burr's conjecture is split by the order `k` of the tree:

* H1 (small trees, provable now): `k ∈ {2, 3}`. For `k = 2` the tree is a single arc and a
  2-chromatic digraph has an arc. For `k = 3` the trees are the directed 2-path, the out-star and
  the in-star; a 4-chromatic digraph contains each of them (without out-stars all outdegrees are
  `≤ 1`, so the underlying graph is 2-degenerate, hence 3-colourable; symmetrically for in-stars;
  without a directed 2-path every vertex is a source or a sink, so the underlying graph is bipartite).
* H2 (open remainder): every `k ≥ 4`.

The combination is a case split on `k`.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2

/-- Small trees: orders 2 and 3. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → k ≤ 3 → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.IsOrientedTree T →
      OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.ContainsSubdigraph D T

/-- Open remainder: trees of order at least 4. -/
def H2 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.IsOrientedTree T →
      OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.ContainsSubdigraph D T

theorem main : H1 → H2 → type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  intro h1 h2 k hk V _ D hD T hT
  by_cases h : k ≤ 3
  · exact h1 k hk h V D hD T hT
  · exact h2 k (by omega) V D hD T hT

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2
