import Mathlib

/-!
# Almost-everywhere second partial derivative of an absolute value

Source: https://mathoverflow.net/questions/330682
Credit: @marcusbuffett
-/

namespace OMA.S_mo_330682

open MeasureTheory
open scoped MeasureTheory

/-- Separate the first coordinate from the other coordinates. The exceptional set
is Borel and Lebesgue-null. Each section of the absolute value has a first derivative
at the remaining points, and that derivative is differentiable there, including
relative to its domain of definition. -/
theorem main :
    ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ 3 f →
      (∀ t, 0 < f t) → (∫ t, f t) = 1 →
      (∃ K : NNReal, LipschitzWith K (deriv (fun t => Real.log (f t)))) →
      ∀ (x : ℝ) (a : Fin n → ℝ) (c : ℝ), 0 < c →
      let h (y : Fin n → ℝ) (z : ℝ) :=
        |Real.exp (Real.log (f (x + c * z)) - Real.log (f x) +
          ∑ i, (Real.log (f (y i)) - Real.log (f (a i)))) - 1|
      ∃ N : Set (ℝ × (Fin n → ℝ)), MeasurableSet N ∧
        (volume.prod volume) N = 0 ∧
        ∀ p : ℝ × (Fin n → ℝ), p ∉ N →
          DifferentiableAt ℝ (h p.2) p.1 ∧
          DifferentiableAt ℝ (deriv (h p.2)) p.1 := by
  sorry

end OMA.S_mo_330682
