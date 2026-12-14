import Mathlib

/-!
# Can a Wasserstein coupling control total variation?

Guillaume Dehaene asks about two laws that are easy to couple at small spatial
distance, particularly time-t marginals of the same diffusion from close
initial points. We use the convention TV = sup over events of the probability
difference in absolute value. All transport orders p from 1 through infinity
are covered by the counterexample.

Even smooth, everywhere positive densities on the real line of variance exactly
one admit arbitrarily small transport cost at every order while differing by at
least 3/8 on an event. The examples are finite mixtures of genuine Gaussians.
Regularity with a quantitative constant changes the conclusion. We prove a
Wasserstein-1 bound for a smoothing Markov kernel, the exact event maximizing
the discrepancy for two equal-variance translated Gaussians, and a bound for
the nonlinear one-dimensional diffusion with drift b and additive noise 2 dW.

For a globally L-Lipschitz drift and positive time t, the time-t TV distance
from x and y is at most (1 + t L) |x-y| / (4 sqrt t). We prove a log-Harnack
inequality on every Euler grid and pass to weak limits against bounded
continuous tests. The theorem states the diffusion conclusion for those
limit laws. Their identification with the usual SDE marginals for globally
Lipschitz coefficients uses classical Euler--Maruyama convergence. The estimate
applies to b = -phi' when the potential has a Lipschitz derivative.
For zero drift the Gaussian variance is 4t and the midpoint half-line realizes
the exact TV distance. Each quantitative bound uses an explicit regularity
or noise-scale parameter.

Original question by Guillaume Dehaene: https://mathoverflow.net/questions/229755/
Related log-Harnack estimates: https://arxiv.org/abs/0911.0290
Euler convergence: https://doi.org/10.1137/S0036142901389530
-/

noncomputable section
namespace OMA.S_mo_229755

section
open MeasureTheory

def TVBound {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (r : ℝ) : Prop :=
  ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ r

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def positions (a d : ℝ) : Fin 8 → ℝ := ![a+d,a+d,a+d,a-d,-a+d,-a+d,-a+d,-a-d]

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Couplings {E : Type*} [MeasurableSpace E] (μ ν : Measure E) :=
  {J : Measure (E × E) // IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧ J.map Prod.snd = ν}

noncomputable def wasserstein (p : ℝ≥0∞) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ J : Couplings μ ν, eLpNorm (fun z : ℝ × ℝ => z.1-z.2) p J.val

end

section
open MeasureTheory ProbabilityTheory Real

def LogHarnack {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (c : ℝ) : Prop :=
  ∀ g : E → ℝ, Measurable g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
    (∫ x, g x ∂μ) ≤ Real.log (∫ x, Real.exp (g x) ∂ν) + c

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable def blend {E : Type*} [MeasurableSpace E] (m : Fin 8 → Measure E) : Measure E :=
  (8:ℝ≥0∞)⁻¹ • ∑ i, m i

noncomputable def cloudy (a d : ℝ) (v : ℝ≥0) := blend (fun i => gaussianReal (positions a d i) v)

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable def gaussStep (b : C(ℝ,ℝ)) (h : ℝ≥0) (u v : ℝ) : Kernel ℝ ℝ where
  toFun z := gaussianReal (z-u+h*b (z-u)+v) (4*h)
  measurable' := measurable_gaussianReal.comp ((show Measurable (fun z : ℝ => z-u+h*b (z-u)+v) by fun_prop).prodMk measurable_const)

noncomputable def euler (b : C(ℝ,ℝ)) (h : ℝ≥0) (x : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac x
  | j+1 => gaussStep b h 0 0 ∘ₘ euler b h x j

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal

def EulerLimit (b : C(ℝ,ℝ)) (t : ℝ≥0) (x : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ f : C(ℝ,ℝ), (∃ B : ℝ, ∀ u, |f u| ≤ B) →
    Tendsto (fun n : ℕ => ∫ u, f u ∂euler b (t/(n+1 : ℕ)) x (n+1)) atTop (𝓝 (∫ u, f u ∂μ))

end

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ (a d : ℝ) (v : ℝ≥0), 0 < v ∧
      (let μ := cloudy a d v; let ν := cloudy a (-d) v;
       IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
       (∀ p : ℝ≥0∞, wasserstein p μ ν < ENNReal.ofReal ε) ∧
       μ ≪ volume ∧ volume ≪ μ ∧ ν ≪ volume ∧ volume ≪ ν ∧
       variance id μ = 1 ∧ variance id ν = 1 ∧
       ∃ A : Set ℝ, MeasurableSet A ∧ 3/8 ≤ μ.real A - ν.real A)) ∧
    (∀ (K : Kernel ℝ ℝ) [IsMarkovKernel K] (C : ℝ), 0 < C →
      (∀ x y, TVBound (K x) (K y) (C*dist x y)) → ∀ (μ ν : Measure ℝ) (A : Set ℝ),
      MeasurableSet A → ENNReal.ofReal |(K ∘ₘ μ).real A-(K ∘ₘ ν).real A| ≤
        ENNReal.ofReal C * wasserstein 1 μ ν) ∧
    (∀ (x y : ℝ) (v : ℝ≥0), v ≠ 0 →
      TVBound (gaussianReal x v) (gaussianReal y v) (|x-y| * (Real.sqrt (2*Real.pi*v))⁻¹) ∧
      (x ≤ y → let m := (x+y)/2; let r := (gaussianReal 0 v).real (Ioc (m-y) (m-x));
        TVBound (gaussianReal x v) (gaussianReal y v) r ∧
        (gaussianReal x v).real (Iic m) - (gaussianReal y v).real (Iic m) = r)) ∧
    (∀ (b : C(ℝ,ℝ)) (L : ℝ), 0 ≤ L → (∀ x y, |b x-b y| ≤ L*|x-y|) →
      ∀ (t : ℝ≥0), 0 < t → ∀ x y : ℝ,
      (∀ N : ℕ, 0 < N → LogHarnack (euler b (t/N) x N) (euler b (t/N) y N)
        (((1+t*L)*|y-x|)^2/(8*t))) ∧
      (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        EulerLimit b t x μ → EulerLimit b t y ν → TVBound μ ν ((1+t*L)*|y-x|/(4*Real.sqrt t)))) := by
  sorry

end OMA.S_mo_229755
