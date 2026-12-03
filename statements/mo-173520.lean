import Mathlib

namespace OMA.S_mo_173520

/-- The arithmetic assertion used in the question: for coprime degrees a,b
    greater than 1, ab−a−b is not a nonnegative combination of a and b,
    while every larger natural number is. This does not construct maps from
    curves or improve the geometric degree bound.
    Source: https://mathoverflow.net/questions/173520
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ a b : ℕ, Nat.Coprime a b → 1 < a → 1 < b →
    (¬ ∃ i j : ℕ, a * b - a - b = i * a + j * b) ∧
    (∀ k : ℕ, a * b - a - b < k → ∃ i j : ℕ, k = i * a + j * b) := by
  sorry

end OMA.S_mo_173520