import Mathlib

/-!
# Asymmetric power-sum equation with unequal cardinalities

Source: https://mathoverflow.net/questions/510933
Credit: @zarnab222-dev

The question considers sums of k-th powers of n nonzero integers equal to sums of k-th powers of
n - 1 nonzero integers, and says: one might conjecture that for n > 2 there are no nontrivial
solutions once k >= n + 2; however, this is false, citing
14068^5 + 6237^5 + 5027^5 = 14132^5 + 220^5 (n = 3, k = 5).
Stated here: that assertion, namely that there are n > 2 and k >= n + 2 admitting a nontrivial
solution. Convention for nontrivial: all entries are nonzero integers, no k-th power on the left
equals a k-th power on the right, and no two distinct terms on the same side cancel.
-/

namespace OMA.S_mo_510933

/-- A nontrivial solution of the sum of `n` k-th powers equal to the sum of `n - 1` k-th powers. -/
def NontrivialSolution (n k : ℕ) (a : Fin n → ℤ) (b : Fin (n - 1) → ℤ) : Prop :=
  (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
  (∑ i, a i ^ k = ∑ j, b j ^ k) ∧
  (∀ i j, a i ^ k ≠ b j ^ k) ∧
  (∀ i i', i ≠ i' → a i ^ k + a i' ^ k ≠ 0) ∧
  (∀ j j', j ≠ j' → b j ^ k + b j' ^ k ≠ 0)

theorem main : ∃ n k : ℕ, 2 < n ∧ n + 2 ≤ k ∧
    ∃ a : Fin n → ℤ, ∃ b : Fin (n - 1) → ℤ, NontrivialSolution n k a b := by
  sorry

end OMA.S_mo_510933
