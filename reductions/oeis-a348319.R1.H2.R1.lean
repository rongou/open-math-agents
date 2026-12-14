import OMAReductions.R_oeis_a348319_R1

-- Reduction oeis-a348319.R1.H2.R1 of step oeis-a348319.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of the remaining Simmons range into two finite decide bands
and an unbounded tail.
-/

namespace OMA.R_oeis_a348319_R1_H2_R1

open OMA.S_oeis_a348319

/-- Bases 2 through 10 with exponents 7 through 20. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 10 → 7 ≤ k → k ≤ 20 → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases 2 through 10 with exponents 21 through 40. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 10 → 21 ≤ k → k ≤ 40 → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases above 10, or bases at most 10 with exponent above 40. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k →
    ((10 < n) ∨ (n ≤ 10 ∧ 40 < k)) → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a348319_R1.H2 := by
  intro h1 h2 h3 n k hn hk hnk
  rcases hnk with hn10 | hk6
  · exact h3 n k hn hk (Or.inl hn10)
  · by_cases hn10 : 10 < n
    · exact h3 n k hn hk (Or.inl hn10)
    · have hnle : n ≤ 10 := by omega
      rcases le_or_gt k 20 with hk20 | hk20
      · have hk7 : 7 ≤ k := by omega
        exact h1 n k hn hnle hk7 hk20
      · rcases le_or_gt k 40 with hk40 | hk40
        · have hk21 : 21 ≤ k := by omega
          exact h2 n k hn hnle hk21 hk40
        · exact h3 n k hn hk (Or.inr ⟨hnle, hk40⟩)

end OMA.R_oeis_a348319_R1_H2_R1
