import Mathlib

namespace OMA.S_mo_450361

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

abbrev Path := ContinuousMap ℝ≥0 ℝ

instance : MeasurableSpace Path := borel Path

instance : BorelSpace Path := ⟨rfl⟩

def belowBarrierUntil (r ν : ℝ) (T : ℝ≥0) : Set Path :=
  {ω | ∀ t : ℝ≥0, t ≤ T → ω t < r + ν * (t : ℝ)}

def initialSegment (S : ℝ≥0) (ω : Path) :
    ContinuousMap (Set.Icc (0 : ℝ≥0) S) ℝ :=
  ⟨fun t => ω t, ω.continuous.comp continuous_subtype_val⟩

def isConditionedBelow (P Q : Measure Path) (r ν : ℝ) : Prop :=
  ∀ (S : ℝ≥0) (f : BoundedContinuousFunction
      (ContinuousMap (Set.Icc (0 : ℝ≥0) S) ℝ) ℝ),
    Tendsto
      (fun T : ℝ≥0 =>
        (∫ ω, f (initialSegment S ω) ∂(P.restrict (belowBarrierUntil r ν T))) /
          (P (belowBarrierUntil r ν T)).toReal)
      atTop (𝓝 (∫ ω, f (initialSegment S ω) ∂Q))

noncomputable def firstExitTime (ω : Path) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : 0 < t) (_ : ω t ≤ 0), (t : ℝ≥0∞)

/--
https://mathoverflow.net/questions/450361, asked by user1598.

For Brownian motion started at x > 0 with drift μ, conditioned to stay below the
moving barrier, is the expected first exit time from (0, ∞) finite?

The opening sentence gives a fixed starting value, the bounds 0 < ν < μ, and
the linear barrier r + νt via its initial value and differential. The phrase
conditioned to be less than a barrier uses a strict inequality also at time
zero, so x < r. The path space consists of continuous paths on nonnegative
time with the Borel sigma-algebra for the compact-open topology. Subtracting
x + μt gives standard Brownian motion under P.
The title and the asker's comment specify conditioning on never hitting the
barrier. The law Q is the weak limit on each fixed initial time interval
of conditioning on staying below the barrier up to T as T tends to infinity,
as in the finite-horizon construction in https://mathoverflow.net/a/450491
and Section 2 of https://arxiv.org/abs/1911.03693 for the gap process.
The displayed formula gives
the infimum over strictly positive exit times, with value ∞ for an empty
set, and expectation in the nonnegative extended reals.

For a numerical control, at x = 3, r = 4, ν = 1, μ = 2 the gap starts at 1,
and exit corresponds to reaching 4 + t. Using the answer's Bessel-3
representation, a sufficient event for no exit is that each of the three
Brownian coordinates of the displacement has absolute value below
(3 + t) / √3 for every t. The union bound from the drifted Brownian crossing
formula gives the lower bound 1 - 6 exp(-2) ≈ 0.187988 for this event's
probability, which is strictly greater than zero.
-/
theorem main :
    ∀ (x r μ ν : ℝ), 0 < x → x < r → 0 < ν → ν < μ →
    ∀ (P Q : Measure Path), IsProbabilityMeasure P → IsProbabilityMeasure Q →
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) => ω t - x - μ * (t : ℝ)) P →
    isConditionedBelow P Q r ν → (∫⁻ ω, firstExitTime ω ∂Q) < ∞ := by
  sorry

end OMA.S_mo_450361
