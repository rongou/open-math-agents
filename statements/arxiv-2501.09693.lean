import Mathlib

/-!
# Summation by parts with tail sums

Source: https://arxiv.org/abs/2501.09693, Lemma 4.4, equation (4.3) (Faber-Krahn inequality for the
heat content on quantum graphs via random walk expansion)

Let `μ` be a summable sequence of non-negative reals and `β n = ∑_{j ≥ n} μ j` its tail sums. For
a monotone increasing sequence `α` bounded above by `ℓ`, the paper shows
`α 0 * β 0 + ∑_{n ≥ 1} (α n - α (n-1)) * β n = ∑_{n ≥ 0} μ n * α n`.

Modelling notes: in the paper `α n = α n (t)` is a specific Brownian hitting-time quantity
(for fixed `t > 0`); the proof only uses that `α` is monotone increasing and bounded above by `ℓ`,
so this is stated for an arbitrary real sequence with these two hypotheses (a generalization).
The sum over `n ≥ 1` is indexed by `n + 1` with `n ≥ 0`. All sums are `tsum`s; summability
of the left-hand side is not assumed and is part of what is being proved (the conclusion is
nontrivial only because `tsum` is junk-valued on non-summable series, and both sides here are in
fact summable).
-/

namespace OMA.S_arxiv_2501_09693

theorem main : ∀ (α : ℕ → ℝ) (ℓ : ℝ), Monotone α → (∀ n, α n ≤ ℓ) →
    ∀ (μ : ℕ → ℝ), (∀ n, 0 ≤ μ n) → Summable μ →
    ∀ (β : ℕ → ℝ), (∀ n, β n = ∑' j, μ (n + j)) →
    Summable (fun n => (α (n + 1) - α n) * β (n + 1)) ∧
    α 0 * β 0 + ∑' n, (α (n + 1) - α n) * β (n + 1) = ∑' n, μ n * α n := by
  sorry

end OMA.S_arxiv_2501_09693
