import Mathlib

namespace OMA.S_mo_370763

/-- If a path-connected space `X` is homotopy equivalent to its loop space `Path x₀ x₀`,
then its fundamental group at `x₀` is trivial (a subsingleton). -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X),
      ContinuousMap.HomotopyEquiv X (Path x₀ x₀) →
        Subsingleton (FundamentalGroup X x₀) := by
  sorry

end OMA.S_mo_370763
