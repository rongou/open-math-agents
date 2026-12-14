import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Laplacian on a manifold with two boundary components

Source: https://mathoverflow.net/questions/364681
Credit: @yhay81

For the 3D Laplace equation `ΔΦ = 0` on a bounded domain with two disjoint boundary
components taking differing constant Dirichlet values `c₁ > c₂` (the concentric
spherical shell `{r₁ < ‖x‖ < r₂}` in `ℝ³` with `0 < r₁ < r₂`), the question and
comments ask about uniqueness and the critical set of the solution.

We prove for the radial 3D Laplacian `Φ''(r) + (2 / r) Φ'(r) = 0` on `(0, ∞)`:
1. The explicit radial harmonic function
   `Φ(r) = (c₂ r₂ - c₁ r₁) / (r₂ - r₁) + ((c₁ - c₂) r₁ r₂) / ((r₂ - r₁) r)`
   satisfies `Φ''(r) + (2 / r) Φ'(r) = 0` for all `r > 0`, takes boundary values
   `Φ(r₁) = c₁` and `Φ(r₂) = c₂`, and has `Φ'(r) < 0` for all `r > 0` (so its
   critical set is empty).
2. Uniqueness: any twice-differentiable radial solution `w` on `(0, ∞)` satisfying
   `w''(r) + (2 / r) w'(r) = 0` for all `r > 0` and `w(r₁) = w(r₂) = 0` vanishes
   identically on `(0, ∞)`.
-/

namespace OMA.S_mo_364681

/-- Explicit radial 3D harmonic potential on a spherical shell `0 < r₁ < r₂` with
Dirichlet values `c₁` at `r₁` and `c₂` at `r₂`. -/
noncomputable def radialPotential (r₁ r₂ c₁ c₂ r : ℝ) : ℝ :=
  (c₂ * r₂ - c₁ * r₁) / (r₂ - r₁) + ((c₁ - c₂) * r₁ * r₂) / ((r₂ - r₁) * r)

/-- Existence of a critical-point-free radial harmonic potential and uniqueness of
radial harmonic solutions on `(0, ∞)` with prescribed values at `r₁ < r₂`. -/
theorem main :
    ∀ (r₁ r₂ c₁ c₂ : ℝ),
      0 < r₁ →
      r₁ < r₂ →
      c₂ < c₁ →
      (let Φ := radialPotential r₁ r₂ c₁ c₂
       Φ r₁ = c₁ ∧
       Φ r₂ = c₂ ∧
       (∀ r : ℝ, 0 < r → deriv Φ r < 0) ∧
       (∀ r : ℝ, 0 < r → deriv (deriv Φ) r + (2 / r) * deriv Φ r = 0)) ∧
      (∀ w : ℝ → ℝ,
        (∀ r : ℝ, 0 < r → DifferentiableAt ℝ w r) →
        (∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv w) r) →
        (∀ r : ℝ, 0 < r → deriv (deriv w) r + (2 / r) * deriv w r = 0) →
        w r₁ = 0 →
        w r₂ = 0 →
        ∀ r : ℝ, 0 < r → w r = 0) := by
  sorry

end OMA.S_mo_364681
