import OMAStatements.S_opg_subgraph_of_large_average_degree_and_large_average_degree

/-!
# Reduction R2: Thomassen's conjecture, split by girth bound

Credit: @bigdegenenergy

* H1 (provable now): the case `g ≤ 3`, i.e. triangle-free subgraphs. Proof sketch: by the
  max-cut argument every graph has a bipartite spanning subgraph with at least half of its
  edges; a bipartite graph has no odd cycles, so its girth is at least 4 > 3, and its average
  degree is at least half that of the host graph. Taking `d = 2k` works.
* H2 (open remainder): the case `g ≥ 4` (Kühn–Osthus settled `g = 4`; `g ≥ 5` is open).

Combination: given `g, k`, case split on `g ≤ 3`.
-/

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

def H1 : Prop :=
  ∀ g k : ℕ, 0 < g → g ≤ 3 → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

def H2 : Prop :=
  ∀ g k : ℕ, 3 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

theorem main : H1 → H2 → type_of% @OMA.S_opg_subgraph_of_large_average_degree_and_large_average_degree.main := by
  intro h1 h2 g k hg hk
  by_cases hg3 : g ≤ 3
  · exact h1 g k hg hg3 hk
  · exact h2 g k (by omega) hk

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2
