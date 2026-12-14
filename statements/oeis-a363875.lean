import Mathlib
/-! # A363875: Numbers k such that there is no odd number whose aliquot sequence contains k.
https://oeis.org/A363875 -/
namespace OMA.S_oeis_a363875

def aliquot (n : ℕ) : ℕ := n.properDivisors.sum id

def starts (k : ℕ) : Set ℕ := {n | Odd n ∧ ∃ t : ℕ, aliquot^[t] n = k}

def member (k : ℕ) : Prop := 0 < k ∧ starts k = ∅

def strongGoldbach : Prop := ∀ n : ℕ, 6 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q

/-- Five refutes both the literal equivalence and the proposed none-or-infinitely-many dichotomy. -/
theorem main : strongGoldbach → starts 5 = {5} ∧
  ¬ (∀ k : ℕ, 0 < k → (member k ↔ (starts k).Infinite)) ∧
  ¬ (∀ k : ℕ, 0 < k → (member k ∨ (starts k).Infinite)) := by sorry
end OMA.S_oeis_a363875
