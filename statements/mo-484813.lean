import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Pushforward of an invariant or ergodic probability measure under a factor map

Source: https://mathoverflow.net/questions/484813 (question body)

The question considers a factor map `π : X → Y` between dynamical systems `(X, T)` and
`(Y, S)` satisfying `π ∘ T = S ∘ π`, and forms the pushforward probability measure
`μ ∘ π⁻¹` (`Measure.map π μ`) on `Y` for a `T`-invariant probability measure `μ` on `X`.

We formalize the foundational measure-theoretic facts for any measurable factor map
`π : X → Y` between measurable spaces satisfying `π ∘ T = S ∘ π`:
1. If `μ` is a `T`-invariant probability measure on `X`, then `μ.map π` is an
   `S`-invariant probability measure on `Y`.
2. If in addition `T` is ergodic with respect to `μ`, then `S` is ergodic with respect
   to `μ.map π`.

Conventions: `MeasureTheory.MeasurePreserving`, `MeasureTheory.IsProbabilityMeasure`,
`MeasureTheory.Measure.map`, and `Ergodic` from Mathlib.

Credit: @yhay81

Not stated: compact metric space hypotheses, surjectivity of `π`, measure-theoretic
entropy `h_μ(T)`, relative entropy `h_μ(T | S)`, and Pinsker's entropy formula.
-/

open MeasureTheory

namespace OMA.S_mo_484813

theorem main :
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X → X) (S : Y → Y) (π : X → Y),
      Measurable S → Measurable π → π ∘ T = S ∘ π →
      (MeasurePreserving T μ μ →
        IsProbabilityMeasure (μ.map π) ∧ MeasurePreserving S (μ.map π) (μ.map π)) ∧
      (Ergodic T μ → Ergodic S (μ.map π)) := by
  sorry

end OMA.S_mo_484813
