import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence and uniqueness of an elliptic equation coupled with mean curvature flow

Source: https://mathoverflow.net/questions/275273
Credit: @yhay81

The question considers the coupled elliptic–parabolic free-boundary system
`Δu = 1` in `Ω(t)`, `∇u · n + u = g` on `Γ(t) = ∂Ω(t)`, with normal velocity `V = κ + u`
(mean curvature flow coupled to the Robin–Poisson boundary value).

We formalize the exact radially symmetric solution on a ball `B_R(0) ⊂ ℝ^n` (`n ≥ 1`, `R > 0`):
1. `u(x) = (∑ xᵢ² - R²) / (2n) + g - R / n` solves `Δu = 1` identically in `ℝ^n` and satisfies
   the Robin boundary condition `∇u(x) · (x / R) + u(x) = g` on `∂B_R(0)` (`∑ xᵢ² = R²`).
2. The coupled normal-velocity law `V = κ + u` (with `κ = -(n - 1) / R`) reduces to the
   autonomous radial ODE `R' = Φ(R) := -(n - 1) / R + g - R / n`.
3. For `n ≥ 2`: if `g < 2 √((n - 1) / n)`, then `Φ(R) < 0` for all `R > 0` (every sphere
   shrinks strictly); if `g ≥ 2 √((n - 1) / n)`, then there exists a positive stationary
   equilibrium radius `R* > 0` with `Φ(R*) = 0`.
-/

namespace OMA.S_mo_275273

noncomputable def radialSol (n : ℕ) (R g : ℝ) (x : Fin n → ℝ) : ℝ :=
  ((∑ i : Fin n, (x i) ^ 2) - R ^ 2) / (2 * (n : ℝ)) + g - R / (n : ℝ)

noncomputable def radialVel (n : ℕ) (g R : ℝ) : ℝ :=
  -((n : ℝ) - 1) / R + g - R / (n : ℝ)

theorem main :
    ∀ (n : ℕ) (R g : ℝ),
      1 ≤ n → 0 < R →
      (∀ x : Fin n → ℝ,
        (∑ i : Fin n,
          deriv (fun t => deriv (fun s => radialSol n R g (Function.update x i s)) t) (x i)) = 1) ∧
      (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2) = R ^ 2 →
        (∑ i : Fin n,
          deriv (fun s => radialSol n R g (Function.update x i s)) (x i) * (x i / R)) +
          radialSol n R g x = g) ∧
      (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2) = R ^ 2 →
        -((n : ℝ) - 1) / R + radialSol n R g x = radialVel n g R) ∧
      (2 ≤ n → g < 2 * Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) →
        ∀ r : ℝ, 0 < r → radialVel n g r < 0) ∧
      (2 ≤ n → 2 * Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) ≤ g →
        ∃ r : ℝ, 0 < r ∧ radialVel n g r = 0) := by
  sorry

end OMA.S_mo_275273
