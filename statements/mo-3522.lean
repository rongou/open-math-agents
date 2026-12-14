import Mathlib

/-!
# L^p idempotent multipliers in the plane: the set of exponents is symmetric under duality
Source: https://mathoverflow.net/questions/3522
The asker wants to know what can be said about the set of exponents p for which the indicator
function of a measurable set E in the plane is an L^p Fourier multiplier. Here E is an L^p
multiplier when the operator f maps to the inverse Fourier transform of (indicator of E times the
Fourier transform of f), defined on the Schwartz class, satisfies an L^p bound
with a constant independent of f.
The claim below is the classical duality statement: for 1 < p < infinity with Holder conjugate
exponent q, E is an L^p multiplier if and only if E is an L^q multiplier. Hence the set of
admissible exponents is symmetric under p to p/(p-1), for every measurable set E in the plane.
-/

open MeasureTheory ENNReal NNReal
open scoped FourierTransform

namespace OMA.S_mo_3522

/-- `E` is an `L^p` Fourier multiplier: the operator `f ↦ 𝓕⁻ (1_E · 𝓕 f)` on Schwartz functions
on the plane has an `L^p` bound. -/
def IsLpMultiplier (p : ℝ≥0∞) (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ C : ℝ≥0, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ,
    eLpNorm (𝓕⁻ (E.indicator (𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ)))) p volume
      ≤ C * eLpNorm f p volume

theorem main : ∀ (E : Set (EuclideanSpace ℝ (Fin 2))), MeasurableSet E →
    ∀ p q : ℝ≥0∞, 1 < p → p < ∞ → p.HolderConjugate q →
      (IsLpMultiplier p E ↔ IsLpMultiplier q E) := by
  sorry

end OMA.S_mo_3522
