import Mathlib
/-! # Categorical measure theory and infinite measures
Source: https://mathoverflow.net/questions/485300

The all-measures Giry construction, in Kleisli form. All measures carry the evaluation sigma-algebra, and no finite-mass restriction is imposed. -/
namespace OMA.S_mo_485300
open MeasureTheory

theorem main : ∀ (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z],
    Measurable (Measure.dirac : X → Measure X) ∧
    Measurable (Measure.join : Measure (Measure X) → Measure X) ∧
    (∀ (M : Measure (Measure X)) (s : Set X), MeasurableSet s → M.join s = ∫⁻ μ, μ s ∂M) ∧
    (∀ (f : X → Measure Y), Measurable f → Measurable (fun μ : Measure X => μ.bind f)) ∧
    (∀ (f : X → Measure Y), Measurable f → ∀ x, (Measure.dirac x).bind f = f x) ∧
    (∀ μ : Measure X, μ.bind Measure.dirac = μ) ∧
    (∀ (μ : Measure X) (f : X → Measure Y) (g : Y → Measure Z), Measurable f → Measurable g →
      (μ.bind f).bind g = μ.bind (fun x => (f x).bind g)) := by sorry
end OMA.S_mo_485300
