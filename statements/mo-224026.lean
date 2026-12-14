import Mathlib
/-! # The distribution of the elements of an eigenvector of random matrices
Source: https://mathoverflow.net/questions/224026

The coordinate law is not specified without a choice of eigenvector scaling.
For any random matrix (in particular Gaussian entries of nonzero mean), any
measurable choice of eigenvector and any coordinate nonzero with positive
probability, two measurable choices for exactly the same eigenvalue have
different coordinate laws. Thus restricting the eigenvalue to either patch
does not remove the ambiguity. No normalization is imposed in the question.
-/
namespace OMA.S_mo_224026
open MeasureTheory
 theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℂ) (ev : Ω → ℂ)
    (v : Ω → Fin n → ℂ) (i : Fin n),
    Measurable v → (∀ ω, v ω ≠ 0 ∧ (A ω).mulVec (v ω) = ev ω • v ω) →
    μ {ω | v ω i ≠ 0} ≠ 0 →
    ∃ u w : Ω → Fin n → ℂ, Measurable u ∧ Measurable w ∧
      (∀ ω, u ω ≠ 0 ∧ (A ω).mulVec (u ω) = ev ω • u ω) ∧
      (∀ ω, w ω ≠ 0 ∧ (A ω).mulVec (w ω) = ev ω • w ω) ∧
      Measure.map (fun ω => u ω i) μ ≠ Measure.map (fun ω => w ω i) μ := by sorry
end OMA.S_mo_224026
