import Mathlib

/-!
# Learning a distribution from uncertain samples

Source: https://mathoverflow.net/questions/232234 (chausies).
Formalization by @jh005479-sudo.

The statistical answer depends on what the reported probability means.
* If the reports are conditional laws of the samples, average their masses
  on each symbol. More generally average their integrals against any test
  function taking values in [0,1]. By the tower property these numbers have
  the correct mean p. With pairwise independent reports their averaged
  squared error is at most p(1-p)/n, hence converges to zero. The estimate
  is a probability vector and coincides with empirical frequencies on exact
  observations. On the line the same guarantee applies to CDF evaluations
  and to bounded kernel evaluations after rescaling. For Gaussian *posterior
  reports*, Gaussian kernel smoothing adds the two variances.
* Independent, known instrument noise alone gives no general consistency
  guarantee. Instrument i reveals the true binary symbol with probability
  1/(i+2)^2 and otherwise reports the same 50/50 vector. Every instrument
  has a positive chance to disclose the truth. Their product law gives the
  same blank data under the two point-mass populations with probability
  (n+2)/(2(n+1)). No estimator can converge in probability for both.
* For the question's additive Gaussian *measurement errors*, a different
  estimator recovers each Fourier coefficient when there is enough
  information. At frequency t the weight for variance v is exp(-v*t^2/2).
  Average the observed complex exponentials with these weights and divide
  by the sum of squared weights. Both real and imaginary projections are
  unbiased and converge in mean square if this denominator diverges.
  This is the Fourier weighting of Delaigle and Meister, Bernoulli 14 (2008),
  https://doi.org/10.3150/08-BEJ121. No claim of priority for this estimator.
  For readings 4,5,2 with variances 2,3,10, these are precisely the three
  terms of the displayed estimator. Finite noisy data admit multiple
  underlying population laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal Convolution
namespace OMA.S_mo_232234

/-- Averaging the reports on one event or bounded test function. -/
def estimate {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Z i ω) / n

/-- Probability that instrument i reveals the true binary symbol. -/
def reveal (i : ℕ) : ℝ := 1 / ((i:ℝ)+2)^2

/-- Probability of a particular mask of independent reveals. -/
def weight {n : ℕ} (m : Fin n → Bool) : ℝ :=
  ∏ i, if m i then reveal i else 1 - reveal i

/-- Reported probability of the symbol 1, with an uninformative 50/50 report on erasure. -/
def reports {n : ℕ} (truth : Bool) (m : Fin n → Bool) (i : Fin n) : ℝ :=
  if m i then (if truth then 1 else 0) else 1/2

def risk {n : ℕ} (T : (Fin n → ℝ) → ℝ) (truth : Bool) : ℝ :=
  ∑ m : Fin n → Bool, weight m * |T (reports truth m) - (if truth then 1 else 0)|

/-- Error probability when a real-valued estimate must distinguish point masses at 0 and 1. -/
def errorProb {n : ℕ} (T : (Fin n → ℝ) → ℝ) (truth : Bool) : ℝ :=
  ∑ m : Fin n → Bool, if 1/2 ≤ |T (reports truth m) - (if truth then 1 else 0)|
                         then weight m else 0

def gain (v : ℝ≥0) (t : ℝ) : ℝ := Real.exp (-(v:ℝ)*t^2/2)
def information (v : ℕ → ℝ≥0) (t : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, gain (v i) t ^ 2
def wave (t y : ℝ) : ℂ := Complex.exp (((t*y:ℝ):ℂ)*Complex.I)
def fourierEstimate {Ω : Type*} (v : ℕ → ℝ≥0) (Y : ℕ → Ω → ℝ)
    (t : ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, gain (v i) t * L (wave t (Y i ω))) / information v t n

theorem main :
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → ℝ),
    ∫ ω, (μ[X | m]) ω ∂μ = ∫ ω, X ω ∂μ) ∧
    (∀ {k : ℕ} (q : ℕ → Fin k → ℝ) (n : ℕ) (hn : 0 < n)
    (hpos : ∀ i a, 0 ≤ q i a) (hnorm : ∀ i, ∑ a, q i a = 1),
    (∀ a, 0 ≤ estimate (fun i (_ : Unit) => q i a) n ()) ∧
      (∑ a, estimate (fun i (_ : Unit) => q i a) n ()) = 1) ∧
    (∀ {k : ℕ} (x : ℕ → Fin k) (a : Fin k) (n : ℕ),
    estimate (fun i (_ : Unit) => if x i = a then 1 else 0) n () =
      ((Finset.range n).filter (fun i => x i = a)).card / (n:ℝ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (p : ℝ) (hm : ∀ i, AEMeasurable (Z i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 1)
    (hp : ∀ i, ∫ ω, Z i ω ∂μ = p)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (n : ℕ) (hn : 0 < n),
    (∫ ω, estimate Z n ω ∂μ) = p ∧
      (∫ ω, (estimate Z n ω - p)^2 ∂μ) ≤ p * (1-p) / n) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (p : ℝ) (hm : ∀ i, AEMeasurable (Z i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 1)
    (hp : ∀ i, ∫ ω, Z i ω ∂μ = p)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) μ),
    Tendsto (fun n => ∫ ω, (estimate Z n ω - p)^2 ∂μ) atTop (𝓝 0)) ∧
    (∀ (n : ℕ),
    ∑ m : Fin n → Bool, weight m = 1) ∧
    (∀ (n : ℕ),
    weight (fun _ : Fin n => false) = ((n:ℝ)+2)/(2*((n:ℝ)+1))) ∧
    (∀ (n : ℕ) (T : (Fin n → ℝ) → ℝ),
    ((n:ℝ)+2)/(2*((n:ℝ)+1)) ≤ risk T false + risk T true) ∧
    (∀ (T : (n : ℕ) → (Fin n → ℝ) → ℝ),
    ¬ (Tendsto (fun n => errorProb (T n) false) atTop (𝓝 0) ∧
       Tendsto (fun n => errorProb (T n) true) atTop (𝓝 0))) ∧
    (∀ (v h : ℝ≥0) (y : ℝ),
    gaussianReal y v ∗ gaussianReal 0 h = gaussianReal y (v + h)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (v : ℕ → ℝ≥0) (Y : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hlaw : ∀ i, μ.map (Y i) = P ∗ gaussianReal 0 (v i))
    (t : ℝ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (n : ℕ) (hn : 0 < n),
    (∫ ω, fourierEstimate v Y t L n ω ∂μ) = L (charFun P t) ∧
    (∫ ω, (fourierEstimate v Y t L n ω - L (charFun P t))^2 ∂μ) ≤ 1 / information v t n) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (v : ℕ → ℝ≥0) (Y : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hlaw : ∀ i, μ.map (Y i) = P ∗ gaussianReal 0 (v i))
    (t : ℝ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hinfo : Tendsto (information v t) atTop atTop),
    Tendsto (fun n => ∫ ω, (fourierEstimate v Y t L n ω - L (charFun P t))^2 ∂μ)
      atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_232234
