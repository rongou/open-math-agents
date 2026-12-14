import OMAReductions.R_mo_153208_R1
import Mathlib

/-! Reduction mo-153208.R1.H2.R1 of step mo-153208.R1.H2
Credit: @msw0696

Step R1.H2: a rank-preserving automorphism `φ` of the subgraph poset on `n ≥ 5` vertices is trivial.
Induct on the number of edges. Once `φ` fixes every graph with fewer edges than `G`, the graphs `G`
and `φ G` have the same edge count and the same set of isomorphism classes of edge-deleted subgraphs
(the elements one rank below them), so the set edge reconstruction property identifies them.

Set edge reconstruction fails for 2 and 3 edges (two disjoint edges and a path with two edges have the
same edge-deleted subgraphs; so do the star with three edges and the triangle), so the graphs with at
most 3 edges are a separate base case, which has to use the graphs above them in the poset as well.

Computation (Hasse diagrams of the posets of all 34, 156, 1044 and 12346 isomorphism classes for
n = 5, 6, 7, 8): sets of lower covers coincide only at ranks 2 and 3, and colour refinement started
from the rank separates every class, so both hypotheses hold for n from 5 to 8. For n at least 8 the
poset truncated at 4 edges is the same 20-element poset for every n, and colour refinement separates
it, so H1 holds for every n at least 5.

  H1: base case, a rank-preserving automorphism fixes the graphs with at most 3 edges (true, finite).
  H2: set edge reconstruction for graphs on n ≥ 5 vertices with at least 4 edges, stated with `Sub`:
      a graph `F` with one edge fewer than `G` satisfies `Sub F G` exactly when `F` is isomorphic to
      `G` minus one edge. The set version of the edge reconstruction conjecture: open. -/

namespace OMA.R_mo_153208_R1_H2_R1

open OMA.S_mo_153208

/-- Base case: a rank-preserving automorphism of the subgraph poset fixes the graphs with at most
3 edges. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ φ : SimpleGraph (Fin n) → SimpleGraph (Fin n),
    (∀ G H : SimpleGraph (Fin n), Sub G H ↔ Sub (φ G) (φ H)) →
    (∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H)) →
    (∀ G : SimpleGraph (Fin n), (φ G).edgeSet.ncard = G.edgeSet.ncard) →
    ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ 3 → Nonempty (φ G ≃g G)

/-- Set edge reconstruction for at least 4 edges: two graphs on `n ≥ 5` vertices with the same
number `m ≥ 4` of edges and the same subgraphs with `m - 1` edges are isomorphic. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ G G' : SimpleGraph (Fin n),
    4 ≤ G.edgeSet.ncard → G'.edgeSet.ncard = G.edgeSet.ncard →
    (∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard → (Sub F G ↔ Sub F G')) →
    Nonempty (G ≃g G')

/-- `Sub` only depends on the isomorphism class of its first argument. -/
lemma sub_of_iso_left {n : ℕ} {A B X : SimpleGraph (Fin n)} (i : A ≃g B) (h : Sub A X) :
    Sub B X := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.comp i.symm.toRelEmbedding.toRelHom, fun x y hxy => i.symm.injective (hf hxy)⟩

theorem main : H1 → H2 → OMA.R_mo_153208_R1.H2 := by
  intro h1 h2 n hn φ hφ hs hrank
  have key : ∀ m, ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m → Nonempty (φ G ≃g G) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro G hG
      by_cases hm : m ≤ 3
      · exact h1 n hn φ hφ hs hrank G (by omega)
      · have hsame : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard →
            (Sub F G ↔ Sub F (φ G)) := by
          intro F hF
          obtain ⟨i⟩ := ih F.edgeSet.ncard (by omega) F rfl
          rw [hφ F G]
          exact ⟨fun h => sub_of_iso_left i h, fun h => sub_of_iso_left i.symm h⟩
        obtain ⟨e⟩ := h2 n hn G (φ G) (by omega) (hrank G) hsame
        exact ⟨e.symm⟩
  intro G
  exact key _ G rfl

end OMA.R_mo_153208_R1_H2_R1
