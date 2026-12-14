import Mathlib

namespace OMA.S_mo_392705

/-- Characterization of planar domains onto which the open unit disk can be mapped
by a C² map whose differential has constant equal singular values σ > 0:
they are precisely the open disks of radius σ. -/
theorem main : ∀ (σ : ℝ), 0 < σ → ∀ (E : Set (EuclideanSpace ℝ (Fin 2))),
    (∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 2 f (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ u v : EuclideanSpace ℝ (Fin 2),
          inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = σ ^ 2 * inner ℝ u v) ∧
      f '' Metric.ball 0 1 = E) ↔
    (∃ c : EuclideanSpace ℝ (Fin 2), E = Metric.ball c σ) := by
  sorry

end OMA.S_mo_392705
