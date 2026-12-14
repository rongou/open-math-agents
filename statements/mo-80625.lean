import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Eigenfunctions of the 1D quantum harmonic oscillator via the creation operator

Source: https://mathoverflow.net/questions/80625 (comment on the question)

A comment on the question notes that for the 1D quantum harmonic oscillator
`H = -d²/dx² + x²/4`, the ground state `ψ₀(x) = exp(-x²/4)` and the creation operator
`A = x/2 - d/dx` generate the Hermite eigenfunctions `A^n ψ₀` with eigenvalues `n + 1/2`.

We formalize three statements for `H f x = -deriv (deriv f) x + (x ^ 2 / 4) * f x`,
`A f x = (x / 2) * f x - deriv f x`, and `ψ₀ x = Real.exp (-x ^ 2 / 4)`:
1. `∀ x : ℝ, H ψ₀ x = (1 / 2) * ψ₀ x`.
2. For every `f : ℝ → ℝ` with `ContDiff ℝ 3 f`, `∀ x : ℝ, H (A f) x - A (H f) x = A f x`.
3. For every `n : ℕ` and `x : ℝ`, `H (A^[n] ψ₀) x = ((n : ℝ) + 1 / 2) * (A^[n] ψ₀) x`.

Conventions: `deriv`, `ContDiff`, and `Real.exp` from Mathlib on `ℝ → ℝ`.

Credit: @yhay81

Not stated: higher dimensions `d > 1`, `L²` normalization constants `(2π)^(-d/4) (α!)^(-1/2)`,
completeness of the Hermite basis in `L²(ℝ)`, essential self-adjointness, and Plancherel
theorems.
-/

namespace OMA.S_mo_80625

/-- The 1D quantum harmonic oscillator Hamiltonian `H f(x) = -f''(x) + (x²/4) f(x)`. -/
noncomputable def H (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x + (x ^ 2 / 4) * f x

/-- The creation operator `A f(x) = (x/2) f(x) - f'(x)`. -/
noncomputable def A (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x / 2) * f x - deriv f x

/-- The unnormalized Gaussian ground state `ψ₀(x) = exp(-x²/4)`. -/
noncomputable def psi0 (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 4)

theorem main :
    (∀ x : ℝ, H psi0 x = (1 / 2) * psi0 x) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 3 f → ∀ x : ℝ, H (A f) x - A (H f) x = A f x) ∧
    (∀ (n : ℕ) (x : ℝ), H (A^[n] psi0) x = ((n : ℝ) + 1 / 2) * (A^[n] psi0) x) := by
  sorry

end OMA.S_mo_80625
