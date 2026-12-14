import Mathlib

namespace OMA.S_mo_513893

/-- A directed graph `(V, edge)` is leafless if every vertex has an outgoing edge. -/
def IsLeafless {V : Type} (edge : V → V → Prop) : Prop :=
  ∀ v : V, ∃ w : V, edge v w

/-- The ordinal rank of a vertex in a well-founded directed acyclic graph:
`ρ(v) = sup { ρ(u) + 1 | u → v }`. -/
noncomputable def vertexRank {V : Type} {edge : V → V → Prop}
    (hwf : WellFounded edge) (v : V) : Ordinal.{0} :=
  WellFounded.fix (C := fun _ => Ordinal.{0}) hwf
    (fun x r => ⨆ u : {u // edge u x}, r u.1 u.2 + 1) v

/-- The ordinal rank of a well-founded directed acyclic graph:
`ρ(G) = sup { ρ(v) + 1 | v ∈ V }`. -/
noncomputable def graphRank {V : Type} {edge : V → V → Prop}
    (hwf : WellFounded edge) : Ordinal.{0} :=
  ⨆ v : V, vertexRank hwf v + 1

/-- Every leafless, well-founded DAG of rank `ω^2` has a leafless subgraph of rank `ω`. -/
theorem main :
    ∀ (V : Type) (edge : V → V → Prop) (hwf : WellFounded edge),
      IsLeafless edge →
      graphRank hwf = Ordinal.omega0 ^ (2 : Ordinal) →
      ∃ (S : Set V) (edgeH : S → S → Prop) (hwfH : WellFounded edgeH),
        (∀ u v : S, edgeH u v → edge u.1 v.1) ∧
        IsLeafless edgeH ∧
        graphRank hwfH = Ordinal.omega0 := by
  sorry

end OMA.S_mo_513893
