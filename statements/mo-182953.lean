import Mathlib

/-! # Non invertibility of certain integral arising from group action
Source: https://mathoverflow.net/questions/182953

The first question, concerning the averaged matrix on the two-sphere.
-/

open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_182953

abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [MulAction G SphereTwo] [ContinuousSMul G SphereTwo]
      (μ : Measure G), μ.IsHaarMeasure →
    ∀ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ),
      0 < n → Continuous ρ →
      (∀ g, ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ W : Submodule ℂ (Fin n → ℂ),
        (∀ g v, v ∈ W → (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ f : C(SphereTwo, Matrix (Fin n) (Fin n) ℂ),
      ∃ x : SphereTwo, ¬ IsUnit (∫ g, ρ g * f (g⁻¹ • x) ∂μ) := by
  sorry

end OMA.S_mo_182953
