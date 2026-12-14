import Mathlib
/-! # Lower bound on the tail of the hypergeometric distribution
Source: https://mathoverflow.net/questions/199108

The tails are expressed by the hypergeometric mass function. Deviations t
are strictly positive, as in a tail bound approaching zero from above.
The sample is nonempty and no larger than the population. The question
makes no nondegeneracy assumption on the composition of the bag.
-/
namespace OMA.S_mo_199108
noncomputable def upper (n N M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if (i : ℝ) / n ≥ (M : ℝ) / N + t then
      ((M.choose i : ℝ) * ((N - M).choose (n - i) : ℝ)) / (N.choose n : ℝ)
    else 0
noncomputable def lower (n N M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if (i : ℝ) / n ≤ (M : ℝ) / N - t then
      ((M.choose i : ℝ) * ((N - M).choose (n - i) : ℝ)) / (N.choose n : ℝ)
    else 0

theorem main : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ,
  (∀ n N M, 0 < n → n ≤ N → M ≤ N → ∀ t, 0 < t →
    f n N M t ≤ upper n N M t ∧ f n N M t ≤ lower n N M t) ∧
  (∀ n N M, 0 < n → n ≤ N → M ≤ N → ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 0 < k ∧ ∃ t : ℝ, 0 < t ∧
      (1 / 2 : ℝ) - ε < f (k * n) (k * N) (k * M) t) := by sorry
end OMA.S_mo_199108
