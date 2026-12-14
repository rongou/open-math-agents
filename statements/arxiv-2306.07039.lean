import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The exponent in the level index

Yifeng Liu, *Anticyclotomic p-adic L-functions for Rankin--Selberg product*,
displayed index computation in the proof of Lemma 4.11(2).
https://arxiv.org/abs/2306.07039

The off-diagonal congruences each contribute the sum of i(n-i) and
the diagonal sum constraints contribute the sum of i. The range
uses one-based indices and includes the vanishing term n(n-n).
-/
namespace OMA.S_arxiv_2306_07039

open Finset

theorem main : ∀ n q : ℕ,
    q ^ (∑ i ∈ range n, (i + 1) * (n - (i + 1))) *
    q ^ (∑ i ∈ range n, (i + 1) * (n - (i + 1))) *
    q ^ (∑ i ∈ range n, (i + 1)) = q ^ (n * (n + 1) * (2 * n + 1) / 6) := by
  sorry

end OMA.S_arxiv_2306_07039
