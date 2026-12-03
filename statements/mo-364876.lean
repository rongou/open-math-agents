import Mathlib

/-!
# Finite Markov bound for the weak mean
MathOverflow question 364876 defines the weak mean as the supremum of
threshold times tail probability and notes that it is bounded by the usual
mean. We verify the threshold inequality for any nonnegative random variable
on a finite weighted sample space. This does not address limit theorems.

Source: https://mathoverflow.net/questions/364876
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_364876

theorem main : ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p X : Ω → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ X i) → 0 < t →
    t * (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i) ≤ ∑ i, p i * X i := by sorry

end OMA.S_mo_364876