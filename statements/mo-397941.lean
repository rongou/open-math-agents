import Mathlib

namespace OMA.S_mo_397941

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Unnormalized joint density of the increasingly ordered GUE eigenvalues. -/
noncomputable def orderedGUEDensity (N : ℕ) (x : Fin N → ℝ) : ENNReal :=
  {y : Fin N → ℝ | Monotone y}.indicator
    (fun y => ENNReal.ofReal
      (Real.exp (-∑ i, (y i)^2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (y j - y i)^2)) x

noncomputable def orderedGUELaw (N : ℕ) : Measure (Fin N → ℝ) :=
  let μ := volume.withDensity (orderedGUEDensity N)
  (μ univ)⁻¹ • μ

/-- The index n represents matrix size n + 1, and the last coordinate is the largest. -/
noncomputable def scaledLargestEigenvalueLaw (n : ℕ) : Measure ℝ :=
  let N : ℝ := ↑(n + 1 : ℕ)
  (orderedGUELaw (n + 1)).map
    (fun x => N ^ (1 / 6 : ℝ) * (x (Fin.last n) - Real.sqrt (2 * N)))

/-- The leading Airy Ai asymptotic as x tends to positive infinity. -/
noncomputable def airyAiLeadingTerm (x : ℝ) : ℝ :=
  Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) /
    (2 * Real.sqrt Real.pi * x ^ (1 / 4 : ℝ))

def IsHastingsMcLeod (q : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 q ∧ (∀ x, deriv (deriv q) x = x * q x + 2 * (q x)^3) ∧
    Tendsto (fun x => q x / airyAiLeadingTerm x) atTop (𝓝 1)

noncomputable def tracyWidom₂CDF (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(∫ x in Ioi s, (x - s) * (q x)^2))

def IsTracyWidomGUELimitLaw (μ : Measure ℝ) : Prop :=
  ∃ q, IsHastingsMcLeod q ∧
    ∀ s, μ.real (Iic s) = tracyWidom₂CDF q (Real.sqrt 2 * s)

def HasGUEWeakLimit (μ : Measure ℝ) : Prop :=
  ∀ s, Tendsto (fun n => (scaledLargestEigenvalueLaw n).real (Iic s))
    atTop (𝓝 (μ.real (Iic s)))

/-- In total variation, the error tends to zero uniformly over Borel sets. -/
def ConvergesInTotalVariation (μn : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A →
    |(μn n).real A - μ.real A| < ε

/--
Rob Podolski, [Convergence towards the Tracy-Widom distribution](https://mathoverflow.net/questions/397941).

Does the law of the centered and scaled largest GUE eigenvalue converge to the
same Tracy-Widom limit in total variation?

The first sentence specifies an n by n GUE matrix and centers its largest eigenvalue
at √(2n). This uses the GUE with matrix density proportional to exp(-tr(X²)).
Its ordered eigenvalue law has a Gaussian factor and a squared Vandermonde
factor on the increasing chamber. Positive matrix sizes are indexed by n + 1.

The first sentence scales the centered eigenvalue by n^(1/6). With that exact
scaling the limit CDF is F₂(√2 s), where F₂ is in the standard Airy normalization.
The factor √2 in the CDF follows from the scale parameter 2^(-1/2)n^(-1/6)
in Johnstone and Ma, Theorem 1. [Johnstone and Ma](https://arxiv.org/abs/1110.0108)
The definition uses the Painlevé II formula for F₂ and the leading Airy
asymptotic at positive infinity.
[Tracy and Widom](https://arxiv.org/abs/hep-th/9211141),
[DLMF 9.7.5](https://dlmf.nist.gov/9.7.E5)

The first sentence grants the Tracy–Widom weak limit theorem. The hypothesis
HasGUEWeakLimit uses its CDF formulation because this limit law is continuous.
The last sentence asks for total variation, expressed as uniform error over
Borel events.

For sizes 1 and 2, the scaled CDF at -2, -1, and 0 from integrating the
ordered density agreed within 0.0011 with the empirical CDF from 250000
independent Gaussian Hermitian matrix draws per size.
-/
theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      IsTracyWidomGUELimitLaw μ → HasGUEWeakLimit μ →
        ConvergesInTotalVariation scaledLargestEigenvalueLaw μ := by
  sorry

end OMA.S_mo_397941
