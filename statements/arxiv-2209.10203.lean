import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration

/-!
# Pathwise uniqueness for the stochastically forced inviscid dyadic model

Cheskidov, Dai and Friedlander, the question after Theorem 4.8 about
Equation (4.8), https://arxiv.org/abs/2209.10203. We use the Itô form and
the exponentially integrable solution class of Barbato, Flandoli and
Morandin, Equation (2.1) and Definitions 2.1 and 2.2,
https://arxiv.org/abs/0910.4974. Shells are numbered from 1, with
the dummy shell 0 and its interaction coefficient set to zero.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2209_10203

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

abbrev ShellProcess (Ω : Type u) := ℕ → ℝ → Ω → ℝ

/-- The joint increment vector is independent of the past, with independent
centered Gaussian coordinates of variance equal to the time increment. -/
def AreBrownianDrivers (P : Measure Ω) (F : Filtration ℝ mΩ) (T : ℝ)
    (W : ShellProcess Ω) : Prop :=
  (∀ n : ℕ, ∀ t ∈ Icc 0 T, @Measurable Ω ℝ (F t) _ (W (n + 1) t)) ∧
  (∀ᵐ ω ∂P, ∀ n : ℕ, W (n + 1) 0 ω = 0 ∧
    ContinuousOn (fun t => W (n + 1) t ω) (Icc 0 T)) ∧
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
    let increment := fun (n : ℕ) ω => W (n + 1) t ω - W (n + 1) s ω
    iIndepFun (β := fun _ : ℕ => ℝ) increment P ∧
    (∀ n, Measure.map (increment n) P = gaussianReal 0 (Real.toNNReal (t - s))) ∧
    Indep (F s) (MeasurableSpace.comap (fun ω n => increment n ω)
      (inferInstance : MeasurableSpace (ℕ → ℝ))) P

def shellCoefficient (ratio : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ratio ^ n

def itoDrift (ratio σ : ℝ) (a : ShellProcess Ω) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  let k := shellCoefficient ratio
  k (n - 1) * (a (n - 1) t ω) ^ 2 - k n * a n t ω * a (n + 1) t ω -
    (σ ^ 2 / 2) * (k (n - 1) ^ 2 + k n ^ 2) * a n t ω

/-- Left-point sums for the two Itô terms in one shell, on a uniform partition. -/
def noiseSum (ratio σ : ℝ) (W a : ShellProcess Ω) (n : ℕ) (t : ℝ)
    (m : ℕ) (ω : Ω) : ℝ :=
  let k := shellCoefficient ratio
  let time := fun i : ℕ => (i : ℝ) * (t / (m + 1 : ℕ))
  ∑ i ∈ Finset.range (m + 1),
    (σ * k (n - 1) * a (n - 1) (time i) ω *
        (W (n - 1) (time (i + 1)) ω - W (n - 1) (time i) ω) -
      σ * k n * a (n + 1) (time i) ω * (W n (time (i + 1)) ω - W n (time i) ω))

def extendedExp (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal)

/-- The exponential moment in Theorem 4.8 and Definition 2.2. -/
def IsExponentiallyIntegrable (P : Measure Ω) (T σ : ℝ) (a : ShellProcess Ω) : Prop :=
  ∀ n : ℕ,
    (∫⁻ ω, extendedExp ((ENNReal.ofReal (1 / σ ^ 2)) *
      ∫⁻ t in Icc 0 T, ∑' j : ℕ, ENNReal.ofReal (a j t ω ^ 2)) *
      (1 + ∫⁻ t in Icc 0 T, ENNReal.ofReal (a n t ω ^ 4)) ^ 2 ∂P) < ⊤

/-- The Itô equation holds when the left-point sums converge in probability
to the solution minus its initial value and time-integrated drift. -/
def IsSolution (P : Measure Ω) (F : Filtration ℝ mΩ) (T ratio σ : ℝ)
    (W : ShellProcess Ω) (initial : ℕ → ℝ) (a : ShellProcess Ω) : Prop :=
  (∀ n : ℕ, Measurable (fun p : ℝ × Ω => a n p.1 p.2)) ∧
  (∀ n : ℕ, ∀ t ∈ Icc 0 T, @Measurable Ω ℝ (F t) _ (a n t)) ∧
  (∀ᵐ ω ∂P,
    (∀ n : ℕ, ContinuousOn (fun t => a n t ω) (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, a 0 t ω = 0 ∧ Summable (fun n : ℕ => a n t ω ^ 2)) ∧
  (∀ n : ℕ, 0 < n → ∀ t ∈ Icc 0 T,
    TendstoInMeasure P (noiseSum ratio σ W a n t) atTop
      (fun ω => a n t ω - initial n - ∫ s in 0..t, itoDrift ratio σ a n s ω)) ∧
  IsExponentiallyIntegrable P T σ a

/-- Two solutions with the same initial data and the same Brownian drivers
are indistinguishable over the entire time interval. -/
theorem main :
    ∀ (T ratio σ : ℝ), 0 < T → 1 < ratio → σ ≠ 0 →
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ mΩ),
    F T = mΩ → (∀ t ∈ Ico 0 T, F t = ⨅ s : Ioc t T, F s.val) →
    ∀ (W : ShellProcess Ω), AreBrownianDrivers P F T W →
    ∀ initial : ℕ → ℝ, initial 0 = 0 → Summable (fun n : ℕ => initial n ^ 2) →
      ∀ a b : ShellProcess Ω,
        IsSolution P F T ratio σ W initial a →
        IsSolution P F T ratio σ W initial b →
        ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t ∈ Icc 0 T, a n t ω = b n t ω := by
  sorry

end

end OMA.S_arxiv_2209_10203
