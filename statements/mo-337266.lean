import Mathlib.MeasureTheory.Measure.Dirac

/-! # Dirac measures are extreme points of the space of probability measures
Source: https://mathoverflow.net/questions/337266 (first comment on the question)

On any measurable space `X` in which singletons are measurable
(`MeasurableSingletonClass X`), every Dirac measure `Measure.dirac x` is an extreme
point of the convex set of probability measures: if `μ` and `ν` are probability
measures and `Measure.dirac x = t • μ + (1 - t) • ν` for some `t : ENNReal` with
`0 < t` and `t < 1`, then `μ = Measure.dirac x` and `ν = Measure.dirac x`.

Credit: @yhay81

This formalizes the observation in the first comment that all Dirac masses are
extremal points of the convex set of probability measures `𝒫(H)`; it does not address
the question's main problem of equipping `𝒫(H)` with a smooth manifold structure.
-/

namespace OMA.S_mo_337266

open MeasureTheory

theorem main :
    ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] (x : X)
      (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (t : ENNReal),
      0 < t → t < 1 →
      Measure.dirac x = t • μ + (1 - t) • ν →
      μ = Measure.dirac x ∧ ν = Measure.dirac x := by
  sorry

end OMA.S_mo_337266
