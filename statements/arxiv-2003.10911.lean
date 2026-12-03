import Mathlib

/-!
# Bounds for the falling factorial

Source: https://arxiv.org/abs/2003.10911, Lemma 5.23 (Michael Magee, Frédéric Naud and Doron Puder,
A random cover of a compact hyperbolic surface has relative spectral gap 3/16 - ε)

For natural numbers `n` and `q` with `q ≤ n / 2`, the falling factorial `(n)_q` (Pochhammer symbol)
satisfies
`n^q (1 - q^2/n) ≤ n^q exp(-q^2/n) ≤ (n)_q ≤ n^q`.

Modelling notes: `(n)_q` is `Nat.descFactorial n q`, cast to `ℝ`; the hypothesis `q ≤ n / 2` is
written `2 * q ≤ n`. The degenerate case `n = 0` forces `q = 0`, where all terms equal `1`
(with Lean's convention `0 / 0 = 0`).
-/

namespace OMA.S_arxiv_2003_10911

theorem main : ∀ n q : ℕ, 2 * q ≤ n →
    (n : ℝ) ^ q * (1 - (q : ℝ) ^ 2 / n) ≤ (n : ℝ) ^ q * Real.exp (-((q : ℝ) ^ 2 / n)) ∧
    (n : ℝ) ^ q * Real.exp (-((q : ℝ) ^ 2 / n)) ≤ (n.descFactorial q : ℝ) ∧
    (n.descFactorial q : ℝ) ≤ (n : ℝ) ^ q := by
  sorry

end OMA.S_arxiv_2003_10911
