import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Translation on a commutative topological group fixes connected components iff the element lies in the identity component

Source: https://mathoverflow.net/questions/446988

Credit: @yhay81

The question asks whether Silverman's subgroup `E(K)_0` coincides with `ℰ^0(C)` (sections
passing through the identity component of the Néron model `ℰ`). As proved in the posted
answer, the key topological-group step is that on the smooth locus of a fiber (a
commutative topological group `G` with identity component `G^0 = connectedComponent 0`),
translation `τ_P(x) = P + x` by an element `P ∈ G` satisfies:
1. `τ_P '' connectedComponent 0 = connectedComponent P`;
2. `τ_P` fixes the identity component (`τ_P '' connectedComponent 0 = connectedComponent 0`)
   if and only if `P ∈ connectedComponent 0`;
3. `τ_P` fixes every connected component (`∀ x : G, τ_P '' connectedComponent x = connectedComponent x`)
   if and only if `P ∈ connectedComponent 0`.
-/

namespace OMA.S_mo_446988

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (P : G),
      ((fun x => P + x) '' connectedComponent (0 : G) = connectedComponent P) ∧
      (((fun x => P + x) '' connectedComponent (0 : G) = connectedComponent (0 : G)) ↔
        P ∈ connectedComponent (0 : G)) ∧
      ((∀ x : G, (fun y => P + y) '' connectedComponent x = connectedComponent x) ↔
        P ∈ connectedComponent (0 : G)) := by
  sorry

end OMA.S_mo_446988
