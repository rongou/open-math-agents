import Mathlib

namespace OMA.S_mo_461433

/-- Relation between the two definitions of harmonic measure (MO 461433):
on a compact metric boundary `X` (modeling `∂_∞ G`) with a closed subset `A ⊆ X`
(modeling `∂G ∩ K`) and a probability measure `μ` representing the Perron solution
`û(a) = ∫ f dμ` for `f ∈ C(X, ℝ)`, the harmonic measure `μ(A)` equals the infimum of
`∫ f dμ` over all continuous functions `f : C(X, ℝ)` with `0 ≤ f ≤ 1` and `f = 1` on `A`. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (A : Set X) (_hA : IsClosed A)
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ],
      (μ A).toReal =
        sInf {r : ℝ | ∃ f : C(X, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ A, f x = 1) ∧
          r = ∫ x, f x ∂μ} := by
  sorry

end OMA.S_mo_461433
