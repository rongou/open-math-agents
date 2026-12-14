import Mathlib

/-!
# regularity of zero point

In Discussion 1, kenneth asserts that when `M ≡ 0`, the infimum of the
strictly positive times at which `b * t + J t` is strictly negative is zero
almost surely, for every real `b` and every `1 ≤ α < 2`.
https://mathoverflow.net/questions/221196#question

The phrase `symmetric α-stable process with its Lévy symbol η(u) = -|u|^α`
specifies a Lévy process started at zero, with measurable coordinates,
independent increments and almost surely càdlàg paths. The increment
characteristic function specifies stationarity and the stated symbol.
The following sentence gives the density as `1/|y|^(1+α)`. With the stated
symbol its density has the factor `Γ(1+α) sin(πα/2) / π`, so the definition
uses the symbol to fix the scale. A positive rescaling of `J` can be
absorbed by a corresponding rescaling of the arbitrary drift `b`.
https://iopscience.iop.org/article/10.1088/1751-8121/ac7d1f/pdf#page=3

The displayed infimum defining `τ` uses `ℝ≥0∞`, with `τ = ⊤` when the set
of strictly positive times with a strictly negative value is empty.

Numerical controls compared integrated scale-`t` Cauchy probabilities of
`b * t + J t < 0` against `1/2 - arctan(b)/π` for `b = -1, 0, 1` and
`t = 1, 0.001`. For `α = 1, 1.5` and `t = 0.5, 0.001`, substituting
`t^(1/α) * u` in the unit-time characteristic function at `u = -2`
agreed with the characteristic function specified at time `t`.

Not stated here: the general continuous-martingale question, including
the correlated stochastic-integral case with `σ(0) = 0`, is unresolved
on the page. The other special cases and the liminf estimates belong to
the surrounding discussion. Discussion 1 gives the argument for the case
stated here.
-/

namespace OMA.S_mo_221196

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

structure IsSymmetricStableLevy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (J : ℝ≥0 → Ω → ℝ) : Prop where
  measurable_at : ∀ t, Measurable (J t)
  starts_at_zero : ∀ᵐ ω ∂P, J 0 ω = 0
  independent_increments : HasIndepIncrements J P
  ae_cadlag : ∀ᵐ ω ∂P,
    (∀ t, ContinuousWithinAt (fun s ↦ J s ω) (Set.Ici t) t) ∧
    (∀ t > 0, ∃ l : ℝ, Tendsto (fun s ↦ J s ω) (𝓝[<] t) (𝓝 l))
  increment_charFun : ∀ (s t : ℝ≥0), s ≤ t → ∀ u : ℝ,
    charFun (P.map (fun ω ↦ J t ω - J s ω)) u =
      Complex.exp (Complex.ofReal (-((t : ℝ) - (s : ℝ)) * |u| ^ α))

noncomputable def firstNegativeTime {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | 0 < t ∧ X t ω < 0})

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (b α : ℝ), 1 ≤ α → α < 2 → ∀ (J : ℝ≥0 → Ω → ℝ),
      IsSymmetricStableLevy P α J →
        ∀ᵐ ω ∂P, firstNegativeTime (fun t ω ↦ b * (t : ℝ) + J t ω) ω = 0 := by
  sorry

end OMA.S_mo_221196

