import FormalConjectures.Wikipedia.QuasiperfectNumbers

-- Reduction QuasiperfectNumbers.exists_quasiperfect.R1 of Quasiperfect Numbers Conjecture.
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Cattaneo Odd-Square Prime-Power Reduction (`QuasiperfectNumbers.exists_quasiperfect`)

By Cattaneo (1951), every quasiperfect number `n` (`σ₁(n) = 2n + 1`) must be an odd square `k^2`
with `k > 1`. We decompose `exists_quasiperfect` into:
- `H1` (provable via multiplicativity of `σ₁`): for every positive odd `k : ℕ`,
  `σ₁(k^2) = ∏ p ∈ k.primeFactors, ∑ i ∈ Finset.range (2 * k.factorization p + 1), p ^ i`.
- `H2` (equivalent open problem): existence of an odd integer `k > 1` satisfying the resulting
  prime-power divisor-sum equation `∏ p ∈ k.primeFactors, ∑ i ∈ Finset.range (2 * k.factorization p + 1), p ^ i = 2 * k^2 + 1`.
-/

namespace OMA.R_QuasiperfectNumbers_exists_quasiperfect_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Odd k →
    ArithmeticFunction.sigma 1 (k ^ 2) =
      ∏ p ∈ k.primeFactors, ∑ i ∈ Finset.range (2 * k.factorization p + 1), p ^ i

def H2 : Prop :=
  ∃ k : ℕ, 1 < k ∧ Odd k ∧
    (∏ p ∈ k.primeFactors, ∑ i ∈ Finset.range (2 * k.factorization p + 1), p ^ i) = 2 * k ^ 2 + 1

theorem main : H1 → H2 → type_of% @QuasiperfectNumbers.exists_quasiperfect := by
  rintro h1 ⟨k, hk1, hkodd, heq⟩
  refine ⟨k ^ 2, ?_⟩
  change ArithmeticFunction.sigma 1 (k ^ 2) = 2 * (k ^ 2) + 1
  rw [h1 k (by omega) hkodd]
  exact heq

end OMA.R_QuasiperfectNumbers_exists_quasiperfect_R1
