import Mathlib

/-!
# Relative convergence of probability measures

Source: https://mathoverflow.net/questions/58245

The first subquestion asks for a convergence of probability measures in which
a two-point law varies continuously at an interior mass parameter, while
strictly positive masses tending to zero cannot converge to the zero-mass law.

Formalization notes:
* The construction supplies a topology on probability measures over every
  measurable space. Each event is observed by its real mass and its discrete
  zero-mass status. At an event of positive limiting mass, ordinary convergence
  of its mass is equivalent to convergence of its ratio to that mass.
* The source two-element space is Bool. The mass parameter is in the unit
  interval, and the mass of true is that parameter.
* The terminal condition tests strictly positive perturbations that tend to
  zero in the usual real topology. A disproof would rule out any family of
  topologies with these features.
-/

namespace OMA.S_mo_58245

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable def binaryMeasure (p : unitInterval) : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure true false p, inferInstance⟩

noncomputable def eventReading {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (s : Set X) : ℝ × Bool := by
  classical
  exact ((μ : Measure X).real s, decide ((μ : Measure X).real s = 0))

theorem main : ∃ τ : ∀ (X : Type) [MeasurableSpace X], TopologicalSpace (ProbabilityMeasure X),
    (∀ (X : Type) [MeasurableSpace X] (s : Set X), MeasurableSet s →
      @Continuous _ _ (τ X) inferInstance (fun μ => eventReading μ s)) ∧
    (∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 →
      @ContinuousAt _ _ inferInstance (τ Bool) binaryMeasure a) ∧
    ∀ p : ℕ → unitInterval, Tendsto p atTop (𝓝 0) → (∀ n, 0 < (p n : ℝ)) →
      ¬ Tendsto (fun n => binaryMeasure (p n)) atTop (@nhds _ (τ Bool) (binaryMeasure 0)) := by
  sorry

end OMA.S_mo_58245
