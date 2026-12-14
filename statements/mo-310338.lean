import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # NP-complete problems in graph theory: undirected vs. directed (canonical symmetric digraph)
Source: https://mathoverflow.net/questions/310338
Credit: @yhay81

As noted in the discussion of MO 310338, any undirected simple graph `G` on a
finite vertex set `V` can be represented canonically as a symmetric irreflexive
directed graph with arc set `D(G) = {(u, v) ∈ V × V | G.Adj u v}`.

We formalize the basic properties of this correspondence for any finite simple
graph `G` on `V`:
1. `D(G)` is symmetric (`(u, v) ∈ D(G) ↔ (v, u) ∈ D(G)`) and loopless (`(v, v) ∉ D(G)`).
2. At every vertex `v : V`, both the out-degree and the in-degree in `D(G)`
   equal `G.degree v`.
3. The number of directed arcs satisfies `D(G).card = ∑ v : V, G.degree v` and
   `D(G).card = 2 * G.edgeFinset.card`.
-/
namespace OMA.S_mo_310338

def directedEdges {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v : V, (u, v) ∈ directedEdges G ↔ (v, u) ∈ directedEdges G) ∧
      (∀ v : V, (v, v) ∉ directedEdges G) ∧
      (∀ v : V,
        (Finset.univ.filter (fun w : V => (v, w) ∈ directedEdges G)).card = G.degree v ∧
        (Finset.univ.filter (fun u : V => (u, v) ∈ directedEdges G)).card = G.degree v) ∧
      (directedEdges G).card = ∑ v : V, G.degree v ∧
      (directedEdges G).card = 2 * G.edgeFinset.card := by
  sorry

end OMA.S_mo_310338
