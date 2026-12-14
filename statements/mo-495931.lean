import Mathlib.Topology.Algebra.Group.Basic

/-!
# Connected component of the identity in a topological group is closed, normal, and characteristic

Source: https://mathoverflow.net/questions/495931 (comment by Joshua Grochow on the question).

In discussing automorphisms of a not-necessarily-connected group, the comment notes that the
connected component of the identity is a characteristic subgroup. We state for any topological
group `G` (`[Group G] [TopologicalSpace G] [IsTopologicalGroup G]`) that the identity component
`Subgroup.connectedComponentOfOne G` is a closed normal subgroup and is preserved by every
topological group automorphism (`φ : G ≃* G` with `Continuous φ` and `Continuous φ.symm`):
`φ '' connectedComponent (1 : G) = connectedComponent (1 : G)`.

Credit: @yhay81

Not stated here: representability and separatedness of the automorphism group scheme `Aut(G)`
for a disconnected reductive group scheme `G` over a field `k`, or the Wells exact sequence.
-/

namespace OMA.S_mo_495931

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      (Subgroup.connectedComponentOfOne G).Normal ∧
      IsClosed (connectedComponent (1 : G)) ∧
      (∀ (φ : G ≃* G), Continuous φ → Continuous φ.symm →
        φ '' connectedComponent (1 : G) = connectedComponent (1 : G)) := by
  sorry

end OMA.S_mo_495931
