import Mathlib

/-!
Source: https://mathoverflow.net/questions/404475
Formalization: AI-generated with Codex, submitted by @Genbox.

For M = 2, the quadratic exponential sum S_d(M) has the exact value i + 2^d for every natural d. This finite calculation does not assert the asymptotic conjecture.
-/
namespace OMA.S_mo_404475

theorem main : ∀ d : ℕ,
    (∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ d *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 / (2 * 2)))) = Complex.I + (2 : ℂ) ^ d := by sorry

end OMA.S_mo_404475