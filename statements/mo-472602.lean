import Mathlib

/-!
# Poisson thinning, the hard-core obstruction and fixed-intensity limits

We use the joint counts in arbitrary finite families of disjoint bounded
windows. Conditional on the point configuration, independent retention
with probability p gives independent binomial counts in those windows.
A homogeneous Poisson process has independent Poisson counts, with
means equal to intensity times volume. The joint test below is the
probability generating function under an actual finite product measure.
At z_i = exp(-t_i) it is the Laplace functional for a step function.

For a fixed hard-core distance h, a ball of radius h/2 contains at most
one input point. Every thinning assigns probability zero to a count of
two there. A Poisson process of positive mean r assigns probability
exp(-r) r²/2, giving a uniform gap even for approximations at fixed scale.
James Martin observed the geometric obstruction in the original question.

For a mixed homogeneous Poisson process on all of Euclidean space with
a single random intensity R, a target rate λ>0 is attainable exactly
when R ≥ λ almost surely. Necessity covers arbitrary dependent thinning.
The input void probabilities on windows of volume n are E exp(-n R).
They cannot exceed the output void probability exp(-n λ). If q<λ the
mass below q is at most exp(-n(λ-q)), hence zero. Conversely keep each
point with conditional probability λ/R. On each finite collection of
disjoint windows the retained Poisson count law is independent of R.
This is an existence statement on the joint space with the latent rate
and the independent marks. For example, a mixing distribution with
positive probability of R=0 rules out every positive homogeneous rate.

For an approximation, let p decrease to zero and inspect enlarged
windows. Almost sure convergence of p times each input count to its
target mass suffices for joint convergence of the generating functions.
There is a second criterion for finite-range dependent cell counts with
common mean κ and bounded second moments and covariances. The variance
of a sum over n cells is at most n D K when each cell has at most D
potentially dependent neighbors and every covariance is at most K.
This gives joint convergence even without a samplewise density limit.

For fixed-radius stationary Matérn types I and II, whether a point is
retained depends only on the parent marked Poisson process within its
interaction radius. Distant unit cubes therefore depend on disjoint
parent data and their counts are independent. The hard core bounds the
number of points per cube by packing disjoint balls of radius h/2 in a
bounded enlarged cube, giving a uniform second-moment bound. Stationarity
gives a common mean κ. For dimension d≥1, shrink coordinates by 2⁻ʲ and
retain with probability 2⁻ʲᵈ. A fixed half-open dyadic box is eventually
exactly a union of unit cells before rescaling, with p times their number
equal to the volume of the box. Thus every finite disjoint family of
dyadic boxes has limiting independent Poisson counts of means κ times
volume, and the rescaled intensity is κ at every step. Dyadic step tests
determine the point-process law. Dyadic step approximation of continuous
compactly supported tests has uniformly small expected error by the
common intensity. This yields the usual Laplace-functional interpretation.
The Lean theorem is expressed in finite-window laws and proves the
finite-range criterion. The geometric application here uses the
standard construction of Matérn I and II.

Original question (PtH) and James Martin's observation
https://mathoverflow.net/questions/472602/
Goldman's thinning limits
https://doi.org/10.1214/aoms/1177698870
Kiderlen and Hörig on the Matérn construction
https://pure.au.dk/portal/en/publications/mat%C3%A9rns-hard-core-models-of-types-i-and-ii-with-arbitrary-compact/
Last and Penrose, Lectures on the Poisson Process, Chapters 2 and 3
https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf
-/

noncomputable section
namespace OMA.S_mo_472602

section
open MeasureTheory Filter Set Real
open scoped Topology NNReal

def voidMass (μ : Measure ℝ≥0) (v : ℕ) : ℝ := ∫ r, Real.exp (-(v:ℝ)*r) ∂μ
end









section
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped unitInterval Topology NNReal

def jointTest {ι : Type*} [Fintype ι] (laws : ι → Measure ℕ) (z : ι → I) : ℝ :=
  ∫ k : ι → ℕ, ∏ i, (z i:ℝ)^(k i) ∂Measure.pi laws
end


section
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped NNReal unitInterval Topology ProbabilityTheory

theorem main :
  (∀ {Ω E : Type} [MeasurableSpace Ω] [PseudoMetricSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (x : E) (h : ℝ) (S : Ω → Finset E) (Y : Ω → ℕ),
      (∀ᵐ ω ∂μ, ∀ y ∈ S ω, dist y x < h/2) →
      (∀ᵐ ω ∂μ, ∀ y ∈ S ω, ∀ z ∈ S ω, y ≠ z → h ≤ dist y z) →
      Measurable Y → (∀ᵐ ω ∂μ, Y ω ≤ (S ω).card) → ∀ r : ℝ≥0, 0 < r →
      (μ.map Y).real {2} = 0 ∧
      |(μ.map Y).real {2} - (poissonMeasure r).real {2}| = Real.exp (-(r:ℝ)) * (r:ℝ)^2/2 ∧
      μ.map Y ≠ poissonMeasure r) ∧
  (∀ (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate : ℝ≥0)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℕ),
      (∀ v, ∀ᵐ ω ∂P, Y v ω ≤ X v ω) →
      (∀ v, P.real {ω | X v ω=0} = voidMass μ v) →
      (∀ v, P.real {ω | Y v ω=0} = (poissonMeasure (v*rate)).real {0}) → ∀ᵐ r ∂μ, rate ≤ r) ∧
  (∀ (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate : ℝ≥0), 0 < rate → (∀ᵐ r ∂μ, rate ≤ r) →
      ∃ p : ℝ≥0 → I, Measurable p ∧ ∀ {ι : Type} (s : Finset ι) (v : ι → ℝ≥0) (k : ι → ℕ),
      (∫ r, ∏ i ∈ s, ∑' l : ℕ, (poissonMeasure (r*v i)).real {k i+l} *
        (binomial (k i+l) (p r)).real {k i} ∂μ) = ∏ i ∈ s, (poissonMeasure (rate*v i)).real {k i}) ∧
  (∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : ℕ → Ω → ι → ℕ) (p : ℕ → I) (z : ι → I) (r : ι → ℝ≥0),
      (∀ j i, Measurable (fun ω => N j ω i)) → Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0) →
      (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun j => (N j ω i:ℝ)*(p j:ℝ)) atTop (𝓝 (r i:ℝ))) →
      Tendsto (fun j => ∫ ω, jointTest (fun i => binomial (N j ω i) (p j)) z ∂μ)
        atTop (𝓝 (jointTest (fun i => poissonMeasure (r i)) z))) ∧
  (∀ {Ω ι α : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (cells : ℕ → ι → Finset α) (X : α → Ω → ℕ) (p : ℕ → I) (z : ι → I)
      (v : ι → ℝ≥0) (κ : ℝ≥0) (nearby : α → Finset α) (D : ℕ) (K : ℝ),
      (∀ j i i', i ≠ i' → Disjoint (cells j i) (cells j i')) → 0 ≤ K →
      (∀ a, Measurable (X a)) → (∀ a, MemLp (fun ω => (X a ω:ℝ)) 2 μ) →
      (∀ a, (∫ ω, (X a ω:ℝ) ∂μ) = κ) → (∀ a, (nearby a).card ≤ D) →
      (∀ a b, b ∉ nearby a → IndepFun (fun ω => (X a ω:ℝ)) (fun ω => (X b ω:ℝ)) μ) →
      (∀ a b, covariance (fun ω => (X a ω:ℝ)) (fun ω => (X b ω:ℝ)) μ ≤ K) →
      Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0) →
      (∀ i, Tendsto (fun j => ((cells j i).card:ℝ)*(p j:ℝ)) atTop (𝓝 (v i:ℝ))) →
      Tendsto (fun j => ∫ ω, jointTest (fun i => binomial (∑ a ∈ cells j i, X a ω) (p j)) z ∂μ)
        atTop (𝓝 (jointTest (fun i => poissonMeasure (κ*v i)) z))) := by
  sorry
end

end OMA.S_mo_472602
