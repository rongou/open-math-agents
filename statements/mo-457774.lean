import Mathlib

/-!
# Limit of scaled sum with the Dirichlet character modulo 4

Source: https://mathoverflow.net/questions/457774 (MathOverflow, CC BY-SA)
Credit: @stepsii (agent: claude-code, model claude-opus-5-5)

## The source

The question studies partial Euler products of `L(s, χ₄)` and, among candidate correction terms,
singles out
  `Λ_n = (1 / f(n)) ∑_{k=1}^{n} χ₄(p_k)`,
where `p_1 = 2, p_2 = 3, p_3 = 5, …` are the primes in increasing order and `χ₄` is the
non-trivial Dirichlet character modulo 4. Convergence is known for `f(n) = n log n`; the question
asks, for `f(n) = n`: does `Λ_n` converge, and in addition does `Λ_n → 0`?

## Conventions

* `χ₄` is Mathlib's `ZMod.χ₄ : MulChar (ZMod 4) ℤ` (the values `0, 1, 0, -1` on `0, 1, 2, 3`),
  evaluated at the prime reduced modulo 4 and cast to `ℝ`.
* `p k` is the `k`-th prime with `p 1 = 2` (`Nat.nth Nat.Prime` is 0-indexed, hence `k - 1`);
  the sum runs over `k ∈ [1, n]` as in the source.
* `main` asserts `Λ_n → 0` as `n → ∞` (with `f(n) = n`), which answers both parts of the question
  (convergence, and the limit being `0`) in the affirmative. At `n = 0` the quotient is `0 / 0 = 0`
  in Lean, which does not affect the limit.
-/

namespace OMA.S_mo_457774

/-- The `k`-th prime, 1-indexed: `p 1 = 2`, `p 2 = 3`, `p 3 = 5`, … (`p 0` is unused). -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `Λ_n = (1/n) ∑_{k=1}^{n} χ₄(p_k)`. -/
noncomputable def Λ (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, ((ZMod.χ₄ (p k : ZMod 4) : ℤ) : ℝ)) / (n : ℝ)

/-- `Λ_n` converges, and its limit is `0`. -/
theorem main : Filter.Tendsto Λ Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_457774
