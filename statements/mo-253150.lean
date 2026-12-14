import Mathlib

namespace OMA.S_mo_253150

/-- In any T1 topological group, the topological closure of a connected solvable subgroup is
again a connected solvable subgroup; hence any maximal connected solvable subgroup is closed. -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
      (H : Subgroup G),
      IsConnected (H : Set G) →
      Group.IsSolvable H →
      (IsConnected (H.topologicalClosure : Set G) ∧ Group.IsSolvable H.topologicalClosure) ∧
      ((∀ K : Subgroup G, H ≤ K → IsConnected (K : Set G) → Group.IsSolvable K → K = H) →
        IsClosed (H : Set G)) := by
  sorry

end OMA.S_mo_253150
