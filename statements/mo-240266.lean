import Mathlib

namespace OMA.S_mo_240266

/-- In a topological space, a nonempty finite union of nonempty connected cells
(such as the cells of a cylindrical algebraic decomposition of a semialgebraic set)
is connected if and only if the cell adjacency graph, where two cells are adjacent
when one meets the closure of the other, is connected. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X]
      {ι : Type} [Fintype ι] [Nonempty ι]
      (C : ι → Set X),
      (∀ i, IsConnected (C i)) →
      (IsConnected (⋃ i, C i) ↔
        ∀ i j : ι, Relation.ReflTransGen
          (fun a b => (closure (C a) ∩ C b).Nonempty ∨ (C a ∩ closure (C b)).Nonempty) i j) := by
  sorry

end OMA.S_mo_240266
