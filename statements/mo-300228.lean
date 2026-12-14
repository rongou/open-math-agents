import Mathlib

/-!
# Kolmogorov continuity on an infinite-dimensional parameter space

Source: https://mathoverflow.net/questions/300228. Does a moment bound
for increments imply a Hölder modification for processes indexed by a
Banach or Hilbert space? The finite-dimensional time parameter matters.

Use the real Hilbert space L² of the uniform probability measure on the
unit interval. For each index t take a measurable representative and
observe its value at a single uniform random point. This process is
continuous in probability. Its exact second moment of an increment is
the squared Hilbert distance. Nevertheless all its modifications are
almost surely discontinuous at the origin. The witnesses are countably
many shrinking intervals with rational left endpoints. Each sample
point belongs to such intervals of arbitrarily small length. Their
indicators converge to zero in L² while the observed values stay at one.
Disjoint intervals also give infinitely many independent Hilbert vectors.

For a stochastically continuous real-valued process on any separable
metric parameter space, fix a countable dense subset D and a positive
Hölder exponent r. There exists a measurable modification with globally
r-Hölder sample paths if and only if, almost surely, all the pairwise
Hölder quotients on D have a common finite bound. The bound can depend
on the sample point. A sufficient condition is that at some threshold
the sum of the exceedance probabilities over pairs in D is finite.
One can apply the same test on bounded regions when local regularity
is the question.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace OMA.S_mo_300228

section
def law : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure law where
  measure_univ := by simp [law]

abbrev Index := Lp ℝ 2 law

def observation (t : Index) (ω : ℝ) := t ω
end

section
variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω}

def good (D : Set T) (r : ℝ≥0) (X : T → Ω → ℝ) : Set Ω :=
  {ω | ∃ K : ℕ, HolderWith (K:ℝ≥0) r (fun t : D => X t ω)}
end

section
variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω}

def quotientIncrement (X : T → Ω → ℝ) (r : ℝ≥0) (a b : T) (ω : Ω) : ℝ :=
  dist (X a ω) (X b ω) / dist a b ^ (r : ℝ)
end

section
def StochContinuous {T Ω : Type*} [MetricSpace T] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : T → Ω → ℝ) : Prop :=
  ∀ (t : T) (u : ℕ → T), Tendsto u atTop (𝓝 t) → TendstoInMeasure μ (fun n => X (u n)) atTop (X t)

def HasVersion {T Ω : Type*} [MetricSpace T] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : T → Ω → ℝ) (r : ℝ≥0) : Prop :=
  ∃ Y : T → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[μ] X t) ∧
    ∀ ω, ∃ C : ℝ≥0, HolderWith C r (fun t => Y t ω)
end

theorem main :
    (¬ FiniteDimensional ℝ Index) ∧ (∀ t, Measurable (observation t)) ∧
    StochContinuous law observation ∧
    (∀ s t, (∫ ω, |observation s ω - observation t ω| ^ 2 ∂law) = dist s t ^ 2) ∧
    (∀ Y : Index → ℝ → ℝ, (∀ t, Y t =ᵐ[law] observation t) →
       ∀ᵐ ω ∂law, ¬ ContinuousAt (fun t => Y t ω) 0) ∧
    (∀ (T Ω : Type) [MetricSpace T] [MeasurableSpace Ω] (μ : Measure Ω)
      (D : Set T) [Countable D], Dense D → ∀ (r : ℝ≥0), 0 < r →
      ∀ (X : T → Ω → ℝ), (∀ t, Measurable (X t)) → StochContinuous μ X →
        ((∀ᵐ ω ∂μ, ω ∈ good D r X) ↔ HasVersion μ X r) ∧
        (∀ L : ℝ, (∑' i : D × D, μ {ω | L < quotientIncrement X r i.1 i.2 ω}) ≠ ∞ →
          HasVersion μ X r)) := by
  sorry

end OMA.S_mo_300228
