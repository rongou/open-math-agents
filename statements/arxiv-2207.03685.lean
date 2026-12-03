import Mathlib

/-!
# Weyl translates modulo the scaled type A root lattice

Shashank Kanade, *Coloured sl_r invariants of torus knots and characters of W_r algebras*,
Lemma 3.1.
https://arxiv.org/abs/2207.03685

The type A weight lattice consists of sum-zero vectors with integral coordinate differences.
The root lattice consists of sum-zero integer vectors. For every weight, its r-fold multiple
differs from the Weyl vector minus a Weyl translate by an element of the r-fold root lattice.
-/

namespace OMA.S_arxiv_2207_03685

def weylVector (r : ℕ) (i : Fin r) : ℚ := ((r : ℚ) - 1) / 2 - i.val

theorem main : ∀ (r : ℕ), 2 ≤ r → ∀ (μ : Fin r → ℚ), (∑ i, μ i = 0) →
    (∀ i j, ∃ a : ℤ, μ i - μ j = a) →
    ∃ (w : Equiv.Perm (Fin r)) (v : Fin r → ℤ),
      (∑ i, v i = 0) ∧
      ∀ i, (r : ℚ) * μ i - weylVector r i + weylVector r (w.symm i) = r * v i := by
  sorry

end OMA.S_arxiv_2207_03685
