import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete spectrum of Dirac operator

Source: https://mathoverflow.net/questions/389920
Credit: @yhay81

The question asks when the spectrum of a Dirac operator is discrete vs. continuous and
when zero eigenvalues occur. As explained in the comments, the 1-dimensional flat
Dirac operator is `P = -i d/dt`, whose spectrum illustrates all three phenomena:
1. On the compact circle `S¹ = ℝ/ℤ` with periodic boundary condition `u(1) = u(0)`
   (trivial spin structure), the eigenvalues are the discrete set `{2π n | n ∈ ℤ}`,
   which contains `0` (constant zero modes).
2. On `S¹` with anti-periodic boundary condition `u(1) = -u(0)` (bounding spin
   structure), the eigenvalues are the discrete set `{(2n + 1)π | n ∈ ℤ}`, which has
   no zero eigenvalue.
3. On the non-compact line `ℝ`, every real `λ ∈ ℝ` admits a bounded eigenfunction
   `u(t) = exp(i λ t)` with `‖u(t)‖ = 1` (continuous spectrum `ℝ`).
-/

namespace OMA.S_mo_389920

/-- Spectrum of the 1D Dirac operator `P = -i d/dt` on `S¹` (periodic and anti-periodic
spin structures) and on `ℝ`. -/
theorem main :
    (∀ lam : ℝ,
      (∃ u : ℝ → ℂ, Differentiable ℝ u ∧
        (∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) ∧
        u 1 = u 0 ∧ ∃ t : ℝ, u t ≠ 0) ↔
      ∃ n : ℤ, lam = 2 * Real.pi * (n : ℝ)) ∧
    (∀ lam : ℝ,
      (∃ u : ℝ → ℂ, Differentiable ℝ u ∧
        (∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) ∧
        u 1 = -u 0 ∧ ∃ t : ℝ, u t ≠ 0) ↔
      ∃ n : ℤ, lam = (2 * (n : ℝ) + 1) * Real.pi) ∧
    (∀ lam : ℝ,
      ∃ u : ℝ → ℂ, Differentiable ℝ u ∧
        (∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) ∧
        ∀ t : ℝ, ‖u t‖ = 1) := by
  sorry

end OMA.S_mo_389920
