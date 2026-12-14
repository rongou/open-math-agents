import Mathlib

/-!
# Ergodicity of differentiated processes

Source: https://mathoverflow.net/questions/303932/ergodicity-of-differentiated-processes

S. Surace asks whether unique invariant probabilities and strong laws for
every pair of parameter evaluations force an analogous law for a value
and its parameter derivative. Here is a smooth deterministic counterexample
on the one-point probability space, with state space S equal to ℝ².
A real parameter derivative is identified with the value at 1 of its
continuous linear map from ℝ to S.

Take a smooth cutoff b which equals 1 near zero and vanishes outside
(-2,2). Put q(t,u)=u b(t u²) and X(t,u)=(q,t q). For any fixed u, X
is absorbed at zero after finite time. For a pair of parameters the
nonzero states determine their observation time by dividing the second
coordinate by the first in either nonzero particle. This gives an
autonomous measurable transition semigroup on the full pair state space.
At positive times off-trajectory states are sent to zero. Each semigroup
has the unique invariant probability δ₀. The time averages of every bounded
Borel observable along the pair trajectory converge to its value at zero.

At parameter zero the derivative is (1,t). The bounded continuous test
exp(-|y₂|) of the derivative has time average tending to zero. Its integral
is strictly positive for every probability measure on the state space.
Consequently no probability can give the proposed strong law. The example
uses the initial trajectory allowed in the question; additional stationarity
assumptions on the whole field would change the problem.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace OMA.S_mo_303932

section
abbrev Point := ℝ × ℝ

abbrev State := Point × Point

def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def field (t u : ℝ) : Point :=
  let x := u * bump (t*u^2)
  (x,t*x)

def trajectory (u v t : ℝ) : State := (field t u,field t v)
end

section
def age (z : State) : ℝ := if z.1.1 = 0 then z.2.2/z.2.1 else z.1.2/z.1.1

def live (u v : ℝ) (z : State) : Prop :=
  z ≠ 0 ∧ 0 ≤ age z ∧ trajectory u v (age z) = z

def evolution (u v h : ℝ) (z : State) : State := by
  classical
  exact if h = 0 then z else if live u v z then trajectory u v (age z+h) else 0

def Invariant (u v : ℝ) (μ : Measure State) : Prop :=
  ∀ h : ℝ, 0 ≤ h → μ.map (evolution u v h) = μ
end

section
def average (f : ℝ → ℝ) (T : ℝ) := (∫ s in (0:ℝ)..T, f s)/T

def differentiated (t : ℝ) : State := (field t 0,deriv (field t) 0)

def test (z : State) : ℝ := Real.exp (-|z.2.2|)
end

theorem main : ContDiff ℝ ∞ (fun z : ℝ × ℝ => field z.1 z.2) ∧
    (∀ t : ℝ, HasDerivAt (field t) (1,t) 0) ∧
    (∀ u v : ℝ, (evolution u v 0 = id) ∧
      (∀ h : ℝ, Measurable (evolution u v h)) ∧
      (∀ s h : ℝ, 0 ≤ s → 0 ≤ h → ∀ z, evolution u v (s+h) z = evolution u v h (evolution u v s z)) ∧
      (∀ t h : ℝ, 0 ≤ t → 0 ≤ h → evolution u v h (trajectory u v t) = trajectory u v (t+h)) ∧
      (∀ μ : Measure State, IsProbabilityMeasure μ → (Invariant u v μ ↔ μ = Measure.dirac 0)) ∧
      (∀ F : State → ℝ, Measurable F → ∀ C : ℝ, (∀ z, |F z| ≤ C) →
        Tendsto (average (fun t => F (trajectory u v t))) atTop (𝓝 (F 0)))) ∧
    Continuous test ∧ (∀ z, |test z| ≤ 1) ∧
    (∀ μ : Measure State, IsProbabilityMeasure μ →
      ¬ Tendsto (average (fun t => test (differentiated t))) atTop (𝓝 (∫ z, test z ∂μ))) := by
  sorry

end OMA.S_mo_303932
