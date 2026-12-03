import Mathlib

/-!
# Entire potentials with free Hill spectrum

Source: https://arxiv.org/html/2409.10266, Section 8.
The spectrum is expressed through the unit-modulus Floquet multipliers
of Section 2.1. The conclusion includes vanishing of the constant Fourier
coefficient.
-/

namespace OMA.S_arxiv_2409_10266

def floquetSpectrum (q : ℂ → ℂ) : Set ℂ :=
  {energy | ∃ (u : ℝ → ℂ) (multiplier : ℂ),
    (∃ x, u x ≠ 0) ∧ ‖multiplier‖ = 1 ∧
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    (∀ x : ℝ, -deriv (deriv u) x + q x * u x = energy * u x) ∧
    ∀ x : ℝ, u (x + 2 * Real.pi) = multiplier * u x}

noncomputable def fourierCoeff (q : ℂ → ℂ) (k : ℤ) : ℂ :=
  (∫ x in (0 : ℝ)..(2 * Real.pi),
    q x * Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I)) / (2 * (Real.pi : ℂ))

theorem main :
    ∀ q : ℂ → ℂ, Differentiable ℂ q →
      Function.Periodic q (2 * (Real.pi : ℂ)) →
      floquetSpectrum q = Complex.ofReal '' Set.Ici (0 : ℝ) →
      (∀ k : ℤ, 0 ≤ k → fourierCoeff q k = 0) ∨
        (∀ k : ℤ, k ≤ 0 → fourierCoeff q k = 0) := by
  sorry

end OMA.S_arxiv_2409_10266
