import Mathlib

/-!
# Two-point covariance of a band-limited spherical field

Anna Paola Todino, *No smooth Phase Transition for the Nodal Length of
Band-limited Spherical Random Fields*, Section 2.1, covariance formula (2.2).
https://arxiv.org/abs/2302.01156

The individual spherical multipoles have Legendre covariance as in Section 1.2,
and their cross-degree second moments vanish. The normalized sum over the band
has covariance equal to the corresponding weighted sum of Legendre kernels.
Mathlib's shifted polynomial is evaluated at half of one minus the cosine.
-/

namespace OMA.S_arxiv_2302_01156

open MeasureTheory
open scoped BigOperators

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable def kernel (l : ℕ) (x y : Sphere) : ℝ :=
  (2 * (l : ℝ) + 1) / (4 * Real.pi) *
    (Polynomial.shiftedLegendre l).eval₂ (Int.castRingHom ℝ)
      ((1 - inner ℝ x.val y.val) / 2)

noncomputable def normalization (a n : ℕ) : ℝ :=
  Real.sqrt (4 * Real.pi / (((n : ℝ) + 1) ^ 2 - (a : ℝ) ^ 2))

noncomputable def bandField {Ω : Type*} (T : ℕ → Sphere → Ω → ℝ)
    (a n : ℕ) (x : Sphere) (ω : Ω) : ℝ :=
  normalization a n * ∑ l ∈ Finset.Icc a n, T l x ω

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : ℕ → Sphere → Ω → ℝ) (a n : ℕ), a ≤ n →
    (∀ i j x y, Integrable (fun ω => T i x ω * T j y ω) μ) →
    (∀ i j x y, (∫ ω, T i x ω * T j y ω ∂μ) = if j = i then kernel i x y else 0) →
    ∀ x y, (∫ ω, bandField T a n x ω * bandField T a n y ω ∂μ) =
      (normalization a n) ^ 2 * ∑ l ∈ Finset.Icc a n, kernel l x y := by
  sorry

end OMA.S_arxiv_2302_01156
