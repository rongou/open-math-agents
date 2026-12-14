import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Weak convergence of tight stochastic processes via Lyapunov exponents
Source: https://mathoverflow.net/questions/176352
Credit: @yhay81

For a tight stochastic process `u(t)` (such as a solution of the stochastic
heat equation in a weighted `L²_ρ` space), the answer explains via Oseledets'
Lyapunov exponent `λ` (where `(1 / t) log ‖u(t)‖ → λ` almost surely) that:
1. Tightness of the laws of `{u(t)}_{t ≥ 0}` forces `λ ≤ 0` (since `λ > 0`
   causes `‖u(t)‖ → ∞` almost surely, violating tightness).
2. Whenever `λ < 0`, `u(t) → 0` almost surely, and therefore by dominated
   convergence `∫ f(u(t)) dμ → f(0)` for every bounded continuous test
   function `f : E → ℝ`, so the Dirac mass `δ_0` is the unique weak limit
   point.

We formalize both parts of this Lyapunov exponent dichotomy on an arbitrary
probability space `(Ω, μ)` and normed space `E`.
-/

namespace OMA.S_mo_176352

open MeasureTheory

theorem main :
    ∀ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (u : ℝ → Ω → E) (lam : ℝ),
      (∀ᵐ ω ∂μ,
        (∀ t : ℝ, 0 ≤ t → 0 < ‖u t ω‖) ∧
        Filter.Tendsto (fun t : ℝ => Real.log ‖u t ω‖ / t) Filter.atTop (nhds lam)) →
      ((lam < 0 →
        (∀ᵐ ω ∂μ, Filter.Tendsto (fun t : ℝ => u t ω) Filter.atTop (nhds 0)) ∧
        ∀ (f : E → ℝ) (C : ℝ),
          Continuous f →
          (∀ x : E, ‖f x‖ ≤ C) →
          (∀ t : ℝ, AEStronglyMeasurable (fun ω => f (u t ω)) μ) →
          Filter.Tendsto (fun t : ℝ => ∫ ω, f (u t ω) ∂μ) Filter.atTop (nhds (f 0))) ∧
       ((∀ ε : ENNReal, 0 < ε → ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
          μ {ω : Ω | M < ‖u t ω‖} ≤ ε) →
        lam ≤ 0)) := by
  sorry

end OMA.S_mo_176352
