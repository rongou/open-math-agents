import Mathlib.MeasureTheory.Measure.GiryMonad

namespace OMA.S_mo_48971

/-!
MO 48971: Invariant measures of a one-dimensional jump-diffusion on [0, 1] with
absorbing endpoints.

Question: Consider a Markov process (such as a 1D jump-diffusion) on [0, 1]
with absorbing endpoints 0 and 1. How is its invariant measure determined?

As pointed out in the answer comments, when the endpoints a ≠ b are absorbing
(i.e. the transition kernel P satisfies P(a) = δ_a and P(b) = δ_b), there is
no unique invariant probability measure: every convex combination
  μ_p = p • δ_a + (1 - p) • δ_b   (p ∈ [0, 1])
supported on the absorbing boundary {a, b} is a P-invariant probability measure
(μ_p.bind P = μ_p), and distinct parameters p ≠ q in [0, 1] yield distinct
invariant probability measures μ_p ≠ μ_q.

Credit: @yhay81
-/

/-- Convex combination `p • δ_a + (1 - p) • δ_b` of Dirac measures at two
absorbing endpoints `a, b`. -/
noncomputable def boundaryMix {X : Type} [MeasurableSpace X] (a b : X) (p : ℝ) :
    MeasureTheory.Measure X :=
  ENNReal.ofReal p • MeasureTheory.Measure.dirac a +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac b

/-- For any measurable Markov transition kernel `P : X → Measure X` with two
distinct absorbing endpoints `a ≠ b` (`P a = δ_a`, `P b = δ_b`), every boundary
convex combination `μ_p = p • δ_a + (1 - p) • δ_b` (`0 ≤ p ≤ 1`) is a
`P`-invariant probability measure, and `p ↦ μ_p` is injective on `[0, 1]`. -/
theorem main :
    ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X]
      (P : X → MeasureTheory.Measure X) (a b : X),
      a ≠ b →
      Measurable P →
      P a = MeasureTheory.Measure.dirac a →
      P b = MeasureTheory.Measure.dirac b →
      (∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
        MeasureTheory.IsProbabilityMeasure (boundaryMix a b p) ∧
        (boundaryMix a b p).bind P = boundaryMix a b p) ∧
      (∀ (p q : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
        boundaryMix a b p = boundaryMix a b q → p = q) := by
  sorry

end OMA.S_mo_48971
