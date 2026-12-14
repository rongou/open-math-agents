import OMAStatements.S_opg_hamiltonian_cycles_in_line_graphs

-- Reduction opg-hamiltonian-cycles-in-line-graphs.R1 of problem opg-hamiltonian-cycles-in-line-graphs
-- Credit: @Jivatmanx

/-!
# Thomassen's conjecture, split along the Harary–Nash-Williams theorem

A *dominating closed trail* of a graph `H` is a closed trail `T`, possibly a single vertex, such
that every edge of `H` has an end on `T`. Harary and Nash-Williams (1965) proved that the line
graph of a graph `H` with at least three edges is Hamiltonian if and only if `H` has a dominating
closed trail. This reduction splits the conjecture along that theorem.

* `H1` is the sufficiency half: if `G ≃g H.lineGraph` has at least three vertices and `H` has a
  dominating closed trail, then `G` is Hamiltonian.
* `H2` is the conjecture stated for the root graph: every root of a 4-connected line graph has a
  dominating closed trail.

`H2` is equivalent to the conjecture, by the necessity half of the same theorem: read a
Hamiltonian cycle of the line graph as a cyclic sequence of edges of `H`, and pick a common end of
each pair of consecutive edges. Consecutive picks are equal or are the two ends of an edge, each
edge is used at most once, so the picks trace a closed trail, and every edge has an end on it.
-/

open OMA.S_opg_hamiltonian_cycles_in_line_graphs

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_R1

/-- Harary–Nash-Williams, sufficiency: a line graph `G ≃g H.lineGraph` with at least three
vertices is Hamiltonian when `H` has a closed trail `T` (possibly a single vertex) such that every
edge of `H` has an end on `T`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Type)
    (H : SimpleGraph W), (G ≃g H.lineGraph) → ∀ (u : W) (T : H.Walk u u), T.IsTrail →
    (∀ x ∈ H.edgeSet, ∃ v ∈ T.support, v ∈ x) → 3 ≤ Fintype.card V → G.IsHamiltonian

/-- Thomassen's conjecture for the root graph: every root `H` of a 4-connected line graph has a
closed trail `T` (possibly a single vertex) such that every edge of `H` has an end on `T`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (W : Type) (H : SimpleGraph W),
    Nonempty (G ≃g H.lineGraph) → IsKConnected G 4 →
    ∃ (u : W) (T : H.Walk u u), T.IsTrail ∧ ∀ x ∈ H.edgeSet, ∃ v ∈ T.support, v ∈ x

theorem main : H1 → H2 → type_of% @OMA.S_opg_hamiltonian_cycles_in_line_graphs.main := by
  intro h1 h2 V _ _ G hG hk
  obtain ⟨W, H, ⟨e⟩⟩ := hG
  obtain ⟨u, T, hT, hdom⟩ := h2 V G W H ⟨e⟩ hk
  obtain ⟨h4, -⟩ := hk
  exact h1 V G W H e u T hT hdom (by omega)

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_R1
