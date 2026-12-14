import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-!
# Laplace transform of an integral functional of a CIR/CEV process

Source: https://mathoverflow.net/questions/227091
Credit: @yhay81

For the Cox-Ingersoll-Ross (CIR) process `dX_t = κ(θ - X_t) dt + σ √(X_t) dW_t`, the
Laplace transform `u(t, x) = E_x[exp(-μ ∫_0^t X_s ds)]` of the integrated process
(which governs the hitting time `I_a = inf{t ≥ 0 : ∫_0^t X_s ds = a}` in the question)
has the affine exponential form `u(t, x) = exp(-A(t) - B(t) x)`.

We prove:
1. Exact Feynman-Kac PDE to Riccati ODE reduction: `u(t, x) = exp(-A(t) - B(t) x)`
   satisfies `∂_t u = κ(θ - x) ∂_x u + (1/2) σ² x ∂_{xx} u - μ x u` for all `x ∈ ℝ`
   if and only if `A'(t) = κ θ B(t)` and `B'(t) = -κ B(t) - (1/2) σ² B(t)² + μ`.
2. Explicit closed-form solution of the CIR Riccati ODE: for `γ = √(κ² + 2 σ² μ) > 0`,
   `B(t) = 2 μ (e^{γ t} - 1) / ((γ + κ)(e^{γ t} - 1) + 2 γ)` satisfies `B(0) = 0` and
   `B'(t) = -κ B(t) - (1/2) σ² B(t)² + μ` for all `t ≥ 0`.
-/

namespace OMA.S_mo_227091

/-- Affine exponential ansatz `u(t, x) = exp(-A(t) - B(t) x)`. -/
noncomputable def cirAnsatz (A B : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-A t - B t * x)

/-- Explicit closed-form solution `B(t)` of the CIR Riccati ODE
`B'(t) = -κ B(t) - (1/2) σ² B(t)² + μ` with `B(0) = 0`. -/
noncomputable def cirB (κ σ μ t : ℝ) : ℝ :=
  let γ := Real.sqrt (κ ^ 2 + 2 * σ ^ 2 * μ)
  2 * μ * (Real.exp (γ * t) - 1) / ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ)

/-- Feynman-Kac PDE to Riccati ODE equivalence for the CIR affine ansatz, and
verification of the explicit closed-form Riccati solution `cirB`. -/
theorem main :
    (∀ (A B : ℝ → ℝ) (κ θ σ μ t : ℝ),
      DifferentiableAt ℝ A t →
      DifferentiableAt ℝ B t →
      ((∀ x : ℝ,
        deriv (fun s => cirAnsatz A B s x) t =
          κ * (θ - x) * deriv (fun y => cirAnsatz A B t y) x +
            (1 / 2 : ℝ) * σ ^ 2 * x * deriv (deriv (fun y => cirAnsatz A B t y)) x -
            μ * x * cirAnsatz A B t x) ↔
      (deriv A t = κ * θ * B t ∧
        deriv B t = -κ * B t - (1 / 2 : ℝ) * σ ^ 2 * (B t) ^ 2 + μ))) ∧
    (∀ (κ σ μ : ℝ),
      0 < κ ^ 2 + 2 * σ ^ 2 * μ →
      0 ≤ σ ^ 2 * μ →
      cirB κ σ μ 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (cirB κ σ μ)
          (-κ * cirB κ σ μ t - (1 / 2 : ℝ) * σ ^ 2 * (cirB κ σ μ t) ^ 2 + μ) t) := by
  sorry

end OMA.S_mo_227091
