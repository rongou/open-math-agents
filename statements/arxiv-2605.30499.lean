import Mathlib

/-!
# Logarithmic moment at an interior Cramér exponent

Platon Promyslov, *Exact asymptotics of the ruin probability in the Sparre
Andersen model for non-life insurance with investments in a Lévy process*,
Lemma 5(ii).
https://arxiv.org/abs/2605.30499

Let V denote the log-price increment sampled at the first renewal time and
M = exp(-V) the multiplicative coefficient. At an interior point of the
finite cumulant domain, the moment of M raised to that exponent times the
absolute logarithm of M is finite.
-/

namespace OMA.S_arxiv_2605_30499

open MeasureTheory ProbabilityTheory Set

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → ℝ) (β : ℝ),
    β ∈ interior (integrableExpSet (fun ω => -V ω) μ) →
    Integrable (fun ω => Real.exp (-V ω) ^ β * |Real.log (Real.exp (-V ω))|) μ := by
  sorry

end OMA.S_arxiv_2605_30499
