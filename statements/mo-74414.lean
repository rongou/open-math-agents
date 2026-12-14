import Mathlib

/-!
# Moments of a Poisson first hit and of an integrated-indicator argmin

David M. Kaplan asks for the first two moments of a Poisson-process
minimizer. The original subquestion asks to derive the moments of the
first arrival directly from counts. The general question uses a marked
process with product intensity (Lebesgue measure times the regressor
distribution) and allows the independent perturbation to be set aside.
We take that perturbation to equal zero throughout.

For a unit-rate process, the time at which the count first reaches m
exceeds t exactly when the count at t is less than m. Summing the
Poisson masses, then integrating the tail and twice the time-weighted
tail, gives mean m, second raw moment m(m+1), and variance m. No
waiting-time distribution or separate moment hypothesis is needed.

For the original one-dimensional integrated-indicator loss, every point
from positive arrival m through positive arrival m+1 minimizes the
objective for integer drift m ≥ 1. The two endpoints give different
means and variances even on the same process. The theorem uses zero-based
indices for arrival sequences. A componentwise least minimizer need not
exist for a vector. Duplicating a centered regressor leaves the sum of
its two coefficients unchanged under opposite cancelling shifts.

There is a different obstruction even in an identifiable model. Take
drift one and an equally likely regressor taking values c and −c with
c > 0. A Poisson process on the two disjoint mark classes is described
by independent Poisson clocks of intensity dt/2. The assumptions below
record only the clock marginals, independence of the two first positive
arrivals, and the path properties used in the proof. If T,V are those
arrivals, the unique minimizer has intercept (T+V)/2 and slope
(T−V)/(2c). Their mean vector is (2,0). The variances are 2 and
2/c² and their covariance is zero. This disproves the proposed
design-independent mean even at drift one and exhibits design-dependent
variance with a unique minimizer.

Source: https://mathoverflow.net/questions/74414/moments-of-function-of-poisson-process
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace OMA.S_mo_74414

def minimumAt (L : ℝ → ℝ) (t : ℝ) := ∀ s, L t ≤ L s

def stepAt (a s : ℝ) : ℝ := if a ≤ s then 1 else 0

def contribution (a t : ℝ) := ∫ s in (0:ℝ)..t, stepAt a s - (if a<0 then 1 else 0)

def pointLoss (P Q : ℕ → ℝ) (t : ℝ) :=
  (∑' j, contribution (P j) t) + (∑' j, contribution (-Q j) t)

def goodTimes (P : ℕ → ℝ) := 0 < P 0 ∧ StrictMono P ∧ Tendsto P atTop atTop

def scalarLoss (m : ℕ) (P Q : ℕ → ℝ) (t : ℝ) := -(m:ℝ)*t + pointLoss P Q t

def designLoss (c : ℝ) (P Q R S : ℕ → ℝ) (u : ℝ × ℝ) :=
  -u.1 + pointLoss P Q (u.1+c*u.2) + pointLoss R S (u.1-c*u.2)

def firstHit (N : ℝ → ℕ) (m : ℕ) (t : ℝ) := IsLeast {s | 0 ≤ s ∧ m ≤ N s} t

def halfFirst {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → ℝ) :=
  AEMeasurable T μ ∧ ∃ N : ℝ → Ω → ℕ,
    (∀ t : ℝ, ∀ ht : 0 ≤ t, HasLaw (N t) (poissonMeasure ⟨t/2,div_nonneg ht (by norm_num)⟩) μ) ∧
    ∀ᵐ ω ∂μ, MonotoneOn (fun t => N t ω) (Ici 0) ∧ firstHit (fun t => N t ω) 1 (T ω)

def pairAt (c a b : ℝ) : ℝ × ℝ := ((a+b)/2,(a-b)/(2*c))

def binaryStats {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ) (U : Ω → ℝ × ℝ) :=
  (∫ ω, (U ω).1 ∂μ)=2 ∧ (∫ ω, (U ω).2 ∂μ)=0 ∧
  variance (fun ω => (U ω).1) μ=2 ∧ variance (fun ω => (U ω).2) μ=2/c^2 ∧
  covariance (fun ω => (U ω).1) (fun ω => (U ω).2) μ=0

def unitCounts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℝ → Ω → ℕ) :=
  (∀ t : ℝ, ∀ ht : 0≤t, HasLaw (N t) (poissonMeasure ⟨t,ht⟩) μ) ∧
  ∀ᵐ ω ∂μ, MonotoneOn (fun t => N t ω) (Ici 0)

def selectors {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) (T V : Ω → ℝ) :=
  (∫ ω, T ω ∂μ)=(m:ℝ)+1 ∧ variance T μ=(m:ℝ)+1 ∧
  (∫ ω, V ω ∂μ)=(m:ℝ)+2 ∧ variance V μ=(m:ℝ)+2

def repeatedRegressorMin (L : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {u | ∀ v : ℝ × ℝ × ℝ, L (u.1,u.2.1+u.2.2) ≤ L (v.1,v.2.1+v.2.2)}

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    (∀ (N : ℝ → Ω → ℕ) (T : Ω → ℝ) (m : ℕ), unitCounts μ N → AEMeasurable T μ →
      (∀ᵐ ω ∂μ, firstHit (fun t => N t ω) m (T ω)) →
      MemLp T 2 μ ∧ (∫ ω, T ω ∂μ)=m ∧ (∫ ω, T ω^2 ∂μ)=m*(m+1:ℝ) ∧ variance T μ=m) ∧
    (∀ (m : ℕ) (P Q : ℕ → ℝ), goodTimes P → (∀ j, 0<Q j) →
      (∀ t, minimumAt (scalarLoss (m+1) P Q) t ↔ t ∈ Icc (P m) (P (m+1))) ∧
      ¬∃ u : ℝ × ℝ, IsLeast {v : ℝ × ℝ | minimumAt (scalarLoss (m+1) P Q) v.1} u) ∧
    (∀ (m : ℕ) (N : ℝ → Ω → ℕ) (P : Ω → ℕ → ℝ), unitCounts μ N →
      (∀ j, AEMeasurable (fun ω => P ω j) μ) →
      (∀ j, ∀ᵐ ω ∂μ, firstHit (fun t => N t ω) (j+1) (P ω j)) →
      selectors μ m (fun ω => P ω m) (fun ω => P ω (m+1))) ∧
    (∀ (c : ℝ) (P Q R S : ℕ → ℝ), 0<c → goodTimes P → goodTimes R →
      (∀ j, 0<Q j) → (∀ j, 0<S j) → ∀ u,
      (∀ v, designLoss c P Q R S u ≤ designLoss c P Q R S v) ↔ u=pairAt c (P 0) (R 0)) ∧
    (∀ L : ℝ × ℝ → ℝ, ¬ ∃ u, IsLeast (repeatedRegressorMin L) u) ∧
    (∀ (c : ℝ) (T V : Ω → ℝ), 0<c → halfFirst μ T → halfFirst μ V → IndepFun T V μ →
      binaryStats μ c (fun ω => pairAt c (T ω) (V ω))) := by
  sorry

end OMA.S_mo_74414
