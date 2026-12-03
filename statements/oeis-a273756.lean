import Mathlib

/-!
# Arbitrarily long prime runs in the quadratic family of OEIS A273756

For each fixed odd linear coefficient `2 * n + 1`, the conjecture predicts
initial runs of prime values of every finite length as the prime constant `p`
varies. The bound on `p` in the companion sequence specifies how its numerical
records were computed. The conjecture ranges over all prime constants.

Sources: https://oeis.org/A273756 and https://oeis.org/A273770
Credit: @rongou
-/

namespace OMA.S_oeis_a273756

theorem main : ∀ n L : ℕ, ∃ p : ℕ, p.Prime ∧
    ∀ x : ℕ, x < L → (p + (2 * n + 1) * x + x ^ 2).Prime := by
  sorry

end OMA.S_oeis_a273756

