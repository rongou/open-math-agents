import Mathlib

/-!
# Exterior maximum principle for the spectral fractional Laplacian

Source: https://mathoverflow.net/questions/364269
Credit: @romechenko

The Dirichlet spectral operator is specified by its eigenbasis on
`L²(Ω)`. Outside the support of the nonnegative source, `u` is
classically subharmonic. In distribution form, this follows by
applying the power `1-s` to the source and using positivity of the
Dirichlet heat semigroup in its integral representation. The usual
maximum principle then uses the zero outer boundary values and the
given bound on the sphere.
-/

namespace OMA.S_mo_364269

open MeasureTheory

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main :
    ∀ (d : ℕ) (Ω : Set (Point d)) (c : Point d), 0 < d →
      IsOpen Ω → Bornology.IsBounded Ω → Metric.closedBall c 1 ⊆ Ω →
      let μ := volume.restrict Ω
      ∀ (φ : ℕ → Point d → ℝ) (eigenvalue : ℕ → ℝ)
        (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (hφ : ∀ j, MemLp (φ j) 2 μ),
        (∀ j, (hφ j).toLp (φ j) = b j) →
        (∀ j, 0 < eigenvalue j ∧ ContinuousOn (φ j) (closure Ω) ∧ ContDiffOn ℝ 2 (φ j) Ω ∧
          (∀ x ∈ frontier Ω, φ j x = 0) ∧
          ∀ x ∈ Ω, -InnerProductSpace.laplacianWithin (φ j) Ω x = eigenvalue j * φ j x) →
        ∀ (s a : ℝ) (u g : Point d → ℝ), 0 < s → s < 1 → 0 < a →
          ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) →
          MemLp u 2 μ → MemLp g 2 μ →
          (∀ x ∈ Ω, 0 ≤ u x) → (∀ x ∈ frontier Ω, u x = 0) →
          (∀ x ∈ Ω, 0 ≤ g x) → (∀ x ∈ Ω \ Metric.ball c 1, g x = 0) →
          (∀ j, (∫ x, g x * φ j x ∂μ) =
            Real.rpow (eigenvalue j) s * (∫ x, u x * φ j x ∂μ)) →
          (∀ x ∈ Metric.sphere c 1, u x ≤ a) →
          ∀ x ∈ Ω \ Metric.ball c 1, u x ≤ a := by
  sorry

end OMA.S_mo_364269
