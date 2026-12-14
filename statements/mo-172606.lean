import Mathlib

namespace OMA.S_mo_172606

/-- Properness of a continuous map from a relatively compact domain `G ⊆ ℂ` to the open unit disc
that extends continuously to `closure G` and sends `frontier G` to the unit circle. -/
theorem main :
    ∀ (G : Set ℂ) (φ : ℂ → ℂ),
      IsOpen G →
      IsCompact (closure G) →
      ContinuousOn φ (closure G) →
      Set.MapsTo φ G (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ frontier G, ‖φ z‖ = 1) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        IsCompact (G ∩ φ ⁻¹' K) := by
  sorry

end OMA.S_mo_172606
