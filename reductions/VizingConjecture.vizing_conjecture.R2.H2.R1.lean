import OMAReductions.R_VizingConjecture_vizing_conjecture_R2

-- Credit: @Oceanswave

/-!
# Vizing's Conjecture: Connected-Component Decomposition and Universal-Vertex (`γ ≤ 1`) Discharge

`VizingConjecture.vizing_conjecture.R2.H2` asks that for all finite simple graphs `G` and `H`
each having at least one edge, `G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber`.

This reduction decomposes arbitrary finite simple graphs into their connected components and
discharges all components of domination number `≤ 1`:
1. **Projection lower bound (`γ ≤ 1`)**: for any nonempty finite graphs `G, H`, projecting a
   dominating set of `G □ H` onto either factor yields a dominating set of that factor, so
   `G.dominationNumber ≤ (G □ H).dominationNumber` and
   `H.dominationNumber ≤ (G □ H).dominationNumber`.
2. **Connected-component subadditivity**: assembling minimum dominating sets on each connected
   component gives `G.dominationNumber ≤ ∑ C : G.ConnectedComponent, C.toSimpleGraph.dominationNumber`.
3. **Cartesian product component superadditivity**: restricting a minimum dominating set of `G □ H`
   to the disjoint component products `C.toSimpleGraph □ K.toSimpleGraph` yields
   `∑ C, ∑ K, (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber ≤ (G □ H).dominationNumber`.

Combining these reduces Vizing's conjecture to **connected** finite simple graphs `G, H` with
`2 ≤ G.dominationNumber` and `2 ≤ H.dominationNumber`.

* `H1`: Bridge proving that Vizing's inequality on all connected pairs `(G, H)` with
  `2 ≤ G.dominationNumber` and `2 ≤ H.dominationNumber` implies Vizing's inequality for all
  finite simple graphs.
* `H2`: Vizing's conjecture restricted to connected finite simple graphs `G, H` with
  `2 ≤ G.dominationNumber` and `2 ≤ H.dominationNumber`.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R1

open SimpleGraph

/-- Bridge: Vizing's inequality for all connected pairs `(G, H)` with `2 ≤ γ(G)` and `2 ≤ γ(H)`
implies Vizing's inequality for all finite simple graphs via connected-component decomposition and
Cartesian-product projection. -/
def H1 : Prop :=
  (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.Connected → H.Connected →
    2 ≤ G.dominationNumber → 2 ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber) →
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Vizing's conjecture restricted to connected finite simple graphs `G, H` with domination numbers
at least `2`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.Connected → H.Connected →
    2 ≤ G.dominationNumber → 2 ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R2.H2 := by
  intro h1 h2 α β _ _ _ _ G H _ _
  exact h1 h2 G H

end OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R1
