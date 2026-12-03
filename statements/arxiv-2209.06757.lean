import Mathlib

/-!
# Spectral bound for a retarded delay system

Islam Boussaada, Guilherme Mazanti, Silviu-Iulian Niculescu, and Amina Benarab,
*MID Property for Delay Systems: Insights on Spectral Values with Intermediate Multiplicity*,
Proposition 2(1), equation (5).
https://arxiv.org/abs/2209.06757

For a retarded system, a characteristic root is an eigenvalue of the complexified
system matrix evaluated at that root. Its modulus is bounded by the Euclidean
operator norm of this matrix, including the exponential delay factor.
-/

namespace OMA.S_arxiv_2209_06757

open scoped Matrix Matrix.Norms.L2Operator

noncomputable def characteristicMatrix {n : ℕ} (A₀ Aτ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (root : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A₀.map Complex.ofReal + Complex.exp (- (τ : ℂ) * root) • Aτ.map Complex.ofReal

theorem main : ∀ {n : ℕ} (A₀ Aτ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (_hτ : 0 < τ) (root : ℂ)
    (hroot : ∃ v : Fin n → ℂ,
      v ≠ 0 ∧ characteristicMatrix A₀ Aτ τ root *ᵥ v = root • v),
    ‖root‖ ≤ ‖characteristicMatrix A₀ Aτ τ root‖ := by
  sorry

end OMA.S_arxiv_2209_06757
