import Mathlib

/-!
# When does a measure-valued map admit a continuously parametrized density function?

Source: https://mathoverflow.net/questions/356761
Credit: @marcusbuffett

A uniform Lipschitz bound in essential supremum on the real Radon–Nikodym
derivatives gives a jointly measurable version that is Lipschitz in the parameter
at every point of the sample space.
-/

open MeasureTheory
open scoped NNReal

namespace OMA.S_mo_356761

theorem main : ∀ {X Y : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : X → Measure Y)
    (hg : ∀ x, IsProbabilityMeasure (g x)) (hAC : ∀ x, g x ≪ μ) (L : ℝ≥0)
    (hL : ∀ x x', ∀ᵐ y ∂μ,
      dist ((g x).rnDeriv μ y).toReal ((g x').rnDeriv μ y).toReal ≤ L * dist x x'),
    ∃ h : X × Y → ℝ, Measurable h ∧
      (∀ y, LipschitzWith L (fun x ↦ h (x, y))) ∧
      ∀ x, (fun y ↦ h (x, y)) =ᵐ[μ] fun y ↦ ((g x).rnDeriv μ y).toReal := by
  sorry

end OMA.S_mo_356761
