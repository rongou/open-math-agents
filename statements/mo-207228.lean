import Mathlib

/-!
# The stochastic quotient in the HJB derivation
https://mathoverflow.net/questions/207228

Take discount rate one, utility u(x) = x - c and X = B + c t. Elapsed
time s parametrizes the future. The value function is the identity.
For its derivative, the elementary Itô integral is exactly the increment:
we include the equality for every left sum, even before taking limits.
Zero drift gives the first question and arbitrary constant drift already
refutes the proposed universal formula. The failure of finite limits
uses only the Brownian law. The payoff calculation uses the usual
jointly measurable martingale realization relative to the given filtration.
-/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal Topology
namespace OMA.S_mo_207228
variable {Ω : Type*}

def X (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) := B t ω + c * t

def payoff (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ s : ℝ in Ioi 0, Real.exp (-s) * (X B c (t + s.toNNReal) ω - c)

def quotient (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (t h : ℝ≥0) (ω : Ω) :=
  (X B c (t + h) ω - X B c t ω) / (h : ℝ)

theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hb : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0),
    (∀ (h : ℝ≥0) (n : ℕ) (p : ℕ → ℝ≥0), p 0 = t → p n = t + h → ∀ ω,
      (∑ i ∈ Finset.range n, deriv (id : ℝ → ℝ) (X B c (p i) ω) *
        (X B c (p (i+1)) ω - X B c (p i) ω)) = X B c (t+h) ω - X B c t ω) ∧
    (∀ᵐ ω ∂P, ∀ a : ℝ, ¬ Tendsto (fun h => quotient B c t h ω) (𝓝[>] 0) (𝓝 a)) ∧
    (∀ F : Filtration ℝ≥0 m, Martingale B F P → Measurable (Function.uncurry B) →
      Integrable (payoff B c t) P ∧ P[payoff B c t | F t] =ᵐ[P] X B c t ∧
      ∀ h : ℝ≥0, 0 < h → P[quotient B c t h | F t] =ᵐ[P] fun _ => c) := by
  sorry

end OMA.S_mo_207228
