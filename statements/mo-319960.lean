import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hilbert-Schmidt L²-boundedness of integral operators

Source: https://mathoverflow.net/questions/319960 (question body: "the
Rollnik-condition ensures that `v G_0 v` is Hilbert-Schmidt", i.e. a kernel
with square-integrable Hilbert-Schmidt norm defines a bounded operator on `L²`).

For a measure space `(X, μ)`, a kernel `K : X → X → ℝ`, and `f : X → ℝ` with
`K x` and `f` `AEStronglyMeasurable` and square-integrable, and
`x ↦ ∫ y, (K x y) ^ 2 ∂μ` integrable, the integral operator
`T f x := ∫ y, K x y * f y ∂μ` satisfies the Hilbert-Schmidt `L²` bound
`∫ x, (T f x) ^ 2 ∂μ ≤ (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) * (∫ y, (f y) ^ 2 ∂μ)`
(provided `T f` is `AEStronglyMeasurable`).

Credit: @yhay81

Not stated: the specific Rollnik potential `v(x) v(y) / (4π |x - y|)` on `ℝ³`,
the Fourier representation of `(-Δ)⁻¹`, or `δ`-potential approximations.
-/

open MeasureTheory

namespace OMA.S_mo_319960

/-- Hilbert-Schmidt `L²`-boundedness: an integral operator with square-integrable
kernel `K` satisfies `‖T f‖₂² ≤ ‖K‖_{HS}² ‖f‖₂²`. -/
theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (K : X → X → ℝ) (f : X → ℝ),
      (∀ x, AEStronglyMeasurable (K x) μ) →
      AEStronglyMeasurable f μ →
      (∀ x, Integrable (fun y => (K x y) ^ 2) μ) →
      Integrable (fun y => (f y) ^ 2) μ →
      Integrable (fun x => ∫ y, (K x y) ^ 2 ∂μ) μ →
      AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂μ) μ →
      Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ ∧
      ∫ x, (∫ y, K x y * f y ∂μ) ^ 2 ∂μ ≤
        (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) * (∫ y, (f y) ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_319960
