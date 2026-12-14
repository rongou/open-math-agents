import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Free Laplacian resolvent multiplier bound on homogeneous Sobolev space

Source: https://mathoverflow.net/questions/266553 (question body).

In establishing that the free Laplacian resolvent `R₀(λ) = (-Δ - λ²)⁻¹` acts as a bounded
operator on the homogeneous Sobolev space `Ḣ¹(ℝⁿ)`, the question bounds the Fourier multiplier
`(|ξ|² - λ²)⁻¹` uniformly in `ξ ∈ ℝⁿ` and deduces the `Ḣ¹` norm estimate
`∫ |ξ|² |f(ξ) / (|ξ|² - z)|² dξ ≤ C(z) ∫ |ξ|² |f(ξ)|² dξ` for `z = λ²` with `Im(z) ≠ 0`.
We state the pointwise multiplier bound `‖(‖ξ‖² - z)⁻¹‖ ≤ |z.im|⁻¹` and the resulting
weighted `L²` integral bound for any measure `μ` on `EuclideanSpace ℝ (Fin n)` and any
`AEStronglyMeasurable` function `f : EuclideanSpace ℝ (Fin n) → ℂ` with finite `Ḣ¹` energy.

Credit: @yhay81

Not stated here: the open question about the meromorphic continuation of the cutoff resolvent
`χ R₀(λ) χ` across the real axis, or the density extension from Schwartz space `𝓢(ℝⁿ)` to
`Ḣ¹(ℝⁿ)`.
-/

namespace OMA.S_mo_266553

open MeasureTheory

theorem main :
    ∀ (n : ℕ) (z : ℂ), z.im ≠ 0 →
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹) ∧
      (∀ [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
        [BorelSpace (EuclideanSpace ℝ (Fin n))]
        (μ : Measure (EuclideanSpace ℝ (Fin n)))
        (f : EuclideanSpace ℝ (Fin n) → ℂ),
        AEStronglyMeasurable f μ →
        Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) μ →
        ∫ ξ, ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2 ∂μ ≤
          (|z.im|⁻¹) ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_266553
