import Mathlib

/-! Source: https://mathoverflow.net/questions/295369 -/

namespace OMA.S_mo_295369

open scoped ContinuousMap

/-- For a locally compact, sigma-compact domain, the space of continuous
maps to a discrete two-point space with the compact-open topology is Baire. -/
theorem main : ∀ (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X],
    BaireSpace C(X, Bool) := by sorry

end OMA.S_mo_295369
