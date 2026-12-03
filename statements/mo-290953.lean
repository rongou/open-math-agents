import Mathlib

/-!
# Mixtures of Markov rows are probability distributions
MathOverflow question 290953 studies a mixture of a fixed distribution r and
row distributions qᵢ with parameter α∈[0,1]. We verify that every resulting
row is nonnegative and sums to one. This establishes feasibility of the
mixture as a probability transition row; the KL optimization is not solved.

Source: https://mathoverflow.net/questions/290953
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_290953

theorem main : ∀ {I J : Type*} [Fintype J] (r : J → ℝ) (q : I → J → ℝ) (α : ℝ),
    0 ≤ α → α ≤ 1 → (∀ j, 0 ≤ r j) → (∀ i j, 0 ≤ q i j) →
    (∑ j, r j)=1 → (∀ i, (∑ j, q i j)=1) →
    ∀ i, (∀ j, 0 ≤ α*r j+(1-α)*q i j) ∧
      (∑ j, (α*r j+(1-α)*q i j))=1 := by sorry

end OMA.S_mo_290953