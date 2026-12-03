import Mathlib

open Function
namespace OMA.S_mo_330466

/-- The distance-two clique collections of MathOverflow 330466 induce a
cluster graph: for pairwise disjoint cliques, absence of edges between
blocks is equivalent to adjacency of distinct selected vertices exactly
when they lie in the same block. If all blocks have size `k`, these are the
question's distance-two `K_k` collections. The literature and complexity
questions are not addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (V I : Type*) (G : SimpleGraph V) (C : I → Set V),
    Pairwise (Disjoint on C) → (∀ i, (C i).Pairwise G.Adj) →
    ((∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) ↔
      (∀ i j u v, u ∈ C i → v ∈ C j → u ≠ v → (G.Adj u v ↔ i = j))) := by
  sorry

end OMA.S_mo_330466