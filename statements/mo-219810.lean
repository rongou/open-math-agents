import Mathlib

/-! # Is there an elementary proof of the polar factorization theorem for vector-valued function?
Source: https://mathoverflow.net/questions/219810
-/
namespace OMA.S_mo_219810
open MeasureTheory

/-- The proposed factorization from an arbitrary probability space, even when the
bounded domain is convex and the vector field is integrable. The transport is
written in ambient coordinates, with values in the domain. -/
theorem main : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (Ω : Set E), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
    volume Ω = 1 → ∀ u : X → E, Integrable u μ →
    ∃ (s : X → E) (φ : E → ℝ), (∀ x, s x ∈ Ω) ∧
      MeasurePreserving s μ (volume.restrict Ω) ∧ ConvexOn ℝ Ω φ ∧
      ∀ᵐ x ∂μ, HasGradientAt φ (u x) (s x) := by sorry

end OMA.S_mo_219810
