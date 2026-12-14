import Mathlib

/-!
# Infinite positive matrices with probability eigenvector

Source: https://mathoverflow.net/questions/382591
Credit: @marcusbuffett

A sufficient condition is that a fixed finite collection of rows dominates
every row with summable nonnegative coefficients, uniformly in the column.
The criterion applies whenever the positive right Perron eigenvector in the
question exists, and does not require equal column sums.
-/

open scoped BigOperators

namespace OMA.S_mo_382591

def PositiveEigenvector (A : ℕ → ℕ → ℕ) (eigenvalue : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
  ∀ i, HasSum (fun j ↦ (A i j : ℝ) * x j) (eigenvalue * x i)

theorem main : ∀ (A : ℕ → ℕ → ℕ) (eigenvalue : ℝ) (x : ℕ → ℝ),
    0 < eigenvalue → PositiveEigenvector A eigenvalue x →
    ∀ (anchors : Finset ℕ) (c : ℕ → ℕ → ℝ),
      (∀ a ∈ anchors, (∀ i, 0 ≤ c a i) ∧ Summable (c a)) →
      (∀ i j, (A i j : ℝ) ≤ ∑ a ∈ anchors, c a i * (A a j : ℝ)) →
      ∃ y : ℕ → ℝ, PositiveEigenvector A eigenvalue y ∧ HasSum y 1 := by
  sorry

end OMA.S_mo_382591
