import Mathlib
/-! # An inverse to functional calculus
https://mathoverflow.net/questions/409392

Spectral-law formulation: `μ x v` and `ν y v` are the scalar spectral measures of input and output in unit vector `v`. Equality of all such measures is equality of spectral resolutions. A probe need only have eigenvalue `r` in its test vector, not be the scalar identity (e.g. a finite-trace corner). Assume the output remains sharp on probes and that each output half-line event corresponds uniformly to some Borel input event. No compatibility or nesting of the chosen events is assumed.
-/
namespace OMA.S_mo_409392
open MeasureTheory Set
theorem main : ∀ {X Y V : Type*} (F : X → Y) (μ : X → V → Measure ℝ) (ν : Y → V → Measure ℝ),
 (∀ y v, IsProbabilityMeasure (ν y v)) → ∀ (probe : ℝ → X) (u : ℝ → V),
 (∀ r, μ (probe r) (u r) = Measure.dirac r) →
 (∀ r, ∃ s, ν (F (probe r)) (u r) = Measure.dirac s) →
 (∀ t : ℝ, ∃ A : Set ℝ, MeasurableSet A ∧ ∀ x v, ν (F x) v (Iic t) = μ x v A) →
 let f := fun r => ∫ s, s ∂(ν (F (probe r)) (u r))
 Measurable f ∧ (∀ x v, ν (F x) v = (μ x v).map f) ∧
 (∀ g : ℝ → WithTop ℝ, Measurable g → (∀ x v (t : ℝ), ν (F x) v (Iic t) = μ x v {r | g r ≤ (t : WithTop ℝ)}) → ∀ r, g r = (f r : WithTop ℝ)) := by sorry
end OMA.S_mo_409392
