import Mathlib

/-!
# Graham–Häggkvist conjecture

Source: R. Häggkvist, *Decompositions of complete bipartite graphs*, in Surveys in
Combinatorics 1989, London Math. Soc. Lecture Note Ser. 141, Cambridge Univ. Press (1989),
115–147, where the conjecture of Graham and Häggkvist is stated. Known: when the girth of the
graph exceeds the diameter of the tree (Häggkvist), for paths under girth conditions (Kouider
and Lonc), for paths of length 4 in 8-regular graphs (arXiv:1607.01456), and for
`G = K_{2m+1}` with `m` large (Ringel's conjecture: Montgomery, Pokrovskiy and Sudakov; Keevash
and Staden). Still open in general (described as wide open in arXiv:2409.01981, 2024).

Statement: if `T` is a tree with `m` edges and `G` is a finite `2m`-regular graph, then the edge
set of `G` can be partitioned into subgraphs isomorphic to `T`.

Modelling choices:
* `T` is a tree on the vertex set `Fin (m + 1)` (so it has `m` edges); `G` is a simple graph on
  a finite type `V` in which every vertex has exactly `2m` neighbours.
* A copy of `T` in `G` is an injective graph homomorphism `T →g G` (not necessarily induced).
  A `T`-decomposition is a finite family of copies `φ i` such that every edge of `G` is the
  image of exactly one pair `(i, e)` with `e` an edge of `T`; in particular the copies are
  edge-disjoint and cover `E(G)`.
-/

namespace OMA.S_graham_haggkvist_conjecture

/-- `G` has a decomposition into edge-disjoint copies of `T` covering all its edges. -/
def HasTDecomposition {m : ℕ} {V : Type} (T : SimpleGraph (Fin (m + 1))) (G : SimpleGraph V) :
    Prop :=
  ∃ (k : ℕ) (φ : Fin k → (T →g G)), (∀ i, Function.Injective ⇑(φ i)) ∧
    ∀ e ∈ G.edgeSet, ∃! p : Fin k × Sym2 (Fin (m + 1)), p.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φ p.1) p.2 = e

/-- Graham–Häggkvist: every `2m`-regular finite graph decomposes into copies of any tree with
`m` edges. -/
theorem main : ∀ (m : ℕ) (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).ncard = 2 * m) →
      HasTDecomposition T G := by
  sorry

end OMA.S_graham_haggkvist_conjecture
