import Mathlib
/-! # Voronoi formula and twists by additive characters
https://mathoverflow.net/questions/187072

We test the proposed common main term even with a pointwise o(x) remainder,
a necessary condition for every power-saving estimate at fixed modulus.
The sum is expanded over the representations themselves. -/
namespace OMA.S_mo_187072
open Finset

noncomputable def disk (x : ℕ) : Finset (ℤ × ℤ) :=
  (((Icc (-(x:ℤ)) x).product (Icc (-(x:ℤ)) x))).filter fun p =>
    0 < p.1^2 + p.2^2 ∧ p.1^2 + p.2^2 ≤ x

noncomputable def twist (a q x : ℕ) : ℂ := ∑ p ∈ disk x,
  (Complex.exp (2 * Real.pi * Complex.I * a / q)) ^ (p.1^2 + p.2^2).toNat

theorem main : ∃ c : ℕ → ℂ, ∀ a q : ℕ, 0 < a → 0 < q → a.Coprime q →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ x ≥ N,
      ‖twist a q x - c q * x / q‖ ≤ δ * x := by sorry
end OMA.S_mo_187072
