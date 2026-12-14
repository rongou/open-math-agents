import Mathlib
/-! # A185392: joint rank of n + |sin n|
Source: https://oeis.org/A185392
The rank is one plus the number of entries strictly below g(n), with indices starting at 1.
-/
namespace OMA.S_oeis_a185392
noncomputable def f (n : ℕ) : ℝ := n + |Real.cos n|
noncomputable def g (n : ℕ) : ℝ := n + |Real.sin n|
theorem main : ∀ n : ℕ, 0 < n →
    (∀ j : ℕ, 0 < j → (f j < g n ↔ j < n ∨ (j = n ∧ |Real.cos n| < |Real.sin n|))) ∧
    (∀ k : ℕ, 0 < k → (g k < g n ↔ k < n)) ∧
    (∀ j : ℕ, 0 < j → f j ≠ g n) ∧
    (1 + ((Finset.Icc 1 n).filter (fun j => f j < g n)).card +
      ((Finset.Icc 1 n).filter (fun k => g k < g n)).card =
      2 * n - 1 + if |Real.cos n| < |Real.sin n| then 1 else 0) := by sorry
end OMA.S_oeis_a185392
