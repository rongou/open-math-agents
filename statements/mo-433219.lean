import Mathlib

/-!
https://mathoverflow.net/questions/433219

Does the coefficient bound for the smooth Green–Tao cutoff imply the
displayed pointwise bound for its Fourier kernel? The frequency variable
is the residue of the product in the question, represented by an integer
from zero to p minus one. The polynomial shifts the frequency indices
up by the ceiling of N, and the prefactor in the kernel shifts them back.
The implicit constants are uniform in the scale, prime and frequency.
The paper itself uses a bound on a weighted average on page 23.
Terry Tao clarified the distinction in the MathOverflow comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_433219

open Set Real Polynomial
open scoped FourierTransform ContDiff

def Cutoff (ψ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧
  (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ (-x) = ψ x) ∧ (∀ x, 1 < |x| → ψ x = 0) ∧
  (∀ x, |x| ≤ 1/2 → 0 < ψ x) ∧
  ∀ ξ : ℝ, ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (fun x : ℝ => (ψ x : ℂ)) ξ = (r : ℂ)

def CoefficientBound (ψ : ℝ → ℝ) : Prop := ∃ D : ℝ, 0 ≤ D ∧
  ∀ (N : ℝ), 1 ≤ N → ∀ k : ℤ,
    |ψ (k/N) - (ψ ((k-1:ℝ)/N) + ψ ((k+1:ℝ)/N)) / 2| ≤
      D / N^2 * ∑ j ∈ Finset.Icc (-8:ℤ) 8, ψ (k/N-j/4)

noncomputable def circleRoot (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

noncomputable def fourierPoly (ψ : ℝ → ℝ) (N : ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (2*⌈N⌉₊+1), monomial j ((ψ (((j:ℝ)-⌈N⌉₊)/N)):ℂ)

noncomputable def kernel (ψ : ℝ → ℝ) (N : ℝ) (p n : ℕ) : ℂ :=
  ((circleRoot p)^n)⁻¹^⌈N⌉₊ * (fourierPoly ψ N).eval ((circleRoot p)^n)

theorem main : ∀ (ψ : ℝ → ℝ), Cutoff ψ → CoefficientBound ψ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ p : ℕ, p.Prime → 2*N < p → ∀ n < p,
      ‖kernel ψ N p n‖ * (1-Real.cos (2*Real.pi*n/p)) ≤ C/N^2*‖kernel ψ N p n‖ := by
  sorry

end OMA.S_mo_433219
