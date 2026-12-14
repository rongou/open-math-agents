import Mathlib

/-!
# Weak convergence of probability measures on weak versus strong dual

Source: https://mathoverflow.net/questions/202088
Asked by Abdelmalek Abdesselam.
Credit: @evnsnclr

If a sequence of Borel probability measures on the space of tempered distributions
converges weakly to a probability measure for the weak-star topology, does the same
sequence converge to the same measure for the strong dual topology?

The opening sentence uses S′(ℝᵈ). We model ℝᵈ by EuclideanSpace ℝ (Fin d), with
d a natural number as no lower bound is specified. We take S′ to be the continuous
real dual of the real Schwartz space, as in Section 2 of the reference linked from
the answer (https://arxiv.org/abs/1706.09326). Weak-star means pointwise convergence
on Schwartz test functions, and strong means uniform convergence on bounded sets
of Schwartz test functions.

The first paragraph identifies the two Borel σ-algebras. We use the Borel
measurable space of the strong topology for both limits. The second paragraph
specifies a sequence and convergence of integrals for every bounded continuous
real-valued function. We use the natural-number filter atTop, the real Bochner
integral, and a uniform bound on the absolute value of the test function.

Controls. In dimension one, let δ₀ be evaluation at zero and choose a Schwartz
function φ with φ(0) = 1. For the test F(T) = T(φ) / (1 + |T(φ)|), continuous for
both topologies, we compared the integrals for the two-atom probability measures
with weight 3/4 at (1 + 1/n)δ₀ and weight 1/4 at the zero distribution. Exact
rational arithmetic at n = 1, 2, 10, 100 gave 1/2, 9/20, 11/28, 101/268,
respectively, against the limit 3/8 obtained by replacing (1 + 1/n)δ₀ by δ₀.

The answer cites Fernique, Corollary 1 of Theorem III.6.5, for the affirmative
resolution. https://mathoverflow.net/a/202368
-/

namespace OMA.S_mo_202088

open Filter MeasureTheory
open scoped SchwartzMap Topology

abbrev TestFunctions (d : ℕ) := 𝓢(EuclideanSpace ℝ (Fin d), ℝ)

abbrev Distribution (d : ℕ) := StrongDual ℝ (TestFunctions d)

/-- Transport Mathlib's weak-star topology to the same underlying dual. -/
noncomputable abbrev weakStarTopology (d : ℕ) : TopologicalSpace (Distribution d) :=
  TopologicalSpace.induced
    (StrongDual.toWeakDual : Distribution d → WeakDual ℝ (TestFunctions d))
    inferInstance

/-- Convergence against all bounded real-valued functions continuous for t. -/
def weaklyConverges {X : Type*} [MeasurableSpace X] (t : TopologicalSpace X)
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X) : Prop :=
  ∀ (F : X → ℝ), @Continuous X ℝ t inferInstance F →
    (∃ C : ℝ, ∀ x : X, |F x| ≤ C) →
    Tendsto (fun n => ∫ x, F x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, F x ∂(μ : Measure X)))

theorem main : ∀ d : ℕ,
    letI : MeasurableSpace (Distribution d) := borel (Distribution d)
    ∀ (μs : ℕ → ProbabilityMeasure (Distribution d)) (μ : ProbabilityMeasure (Distribution d)),
      weaklyConverges (weakStarTopology d) μs μ →
      weaklyConverges (inferInstance : TopologicalSpace (Distribution d)) μs μ := by
  sorry

end OMA.S_mo_202088
