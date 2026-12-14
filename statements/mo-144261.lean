import Mathlib

/-! # Bunimovich stadium bouncing ball
Source: https://mathoverflow.net/questions/144261

The normalization-to-probability correspondence (Born density): for any
configuration space with reference measure μ, a normalized complex L²
wavefunction determines a unique probability measure assigning to a measurable
region s the integral of |ψ|² over s. In particular μ may be area measure on
the stadium and ψ a normalized eigenfunction. The eigenvalue equation is not
needed for this correspondence. This describes position probabilities, not a
classical trajectory or a probability density equal to ψ itself.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_144261

theorem main :
    ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
      (ψ : Lp ℂ 2 μ), ‖ψ‖ = 1 →
      ∃! ν : Measure X, IsProbabilityMeasure ν ∧
        ∀ s, MeasurableSet s →
          ν s = ∫⁻ x in s, ENNReal.ofReal (‖ψ x‖ ^ 2) ∂μ := by
  sorry

end OMA.S_mo_144261
