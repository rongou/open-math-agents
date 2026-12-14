import Mathlib
/-! # Proof of the Lévy–Itō decomposition in this paper
https://mathoverflow.net/questions/419421 -/
namespace OMA.S_mo_419421
open MeasureTheory Set
open scoped NNReal ENNReal
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
def ann {d : ℕ} (r : ℝ) : Set (V d) := {x | r < ‖x‖ ∧ ‖x‖ ≤ 1}
/-- The intensity measure of a compound Poisson law is its rate times its jump law. -/
def CPIntensity {d : ℕ} (μ : Measure (V d)) := ∃ (c : ℝ≥0) (Q : Measure (V d)), IsProbabilityMeasure Q ∧ μ = c • Q
/-- Apply the stated compound Poisson intensity description away from zero and
(3) at time one, with a fixed positive characteristic-function modulus. -/
theorem main : ∀ (d : ℕ) (_ : 0 < d) (μ : Measure (V d)) (φ : V d → ℂ),
    (∀ B : Set (V d), MeasurableSet B → (∃ r > (0:ℝ), ∀ x ∈ B, r ≤ ‖x‖) → CPIntensity (μ.restrict B)) →
    (∀ y, ‖y‖ ≤ 1 → 0 < ‖φ y‖ ∧ ∀ r > 0, ‖φ y‖ ≤ Real.exp (-(∫ x in ann r, (inner ℝ x y)^2 ∂μ) / 4)) →
    μ (Metric.ball 0 1)ᶜ < ⊤ ∧ (∫⁻ x in {x : V d | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖^2) ∂μ) < ⊤ := by sorry
end OMA.S_mo_419421
