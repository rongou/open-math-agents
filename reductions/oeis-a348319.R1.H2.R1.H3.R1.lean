import OMAReductions.R_oeis_a348319_R1_H2_R1

-- Reduction oeis-a348319.R1.H2.R1.H3.R1 of step oeis-a348319.R1.H2.R1.H3
-- Credit: @AaronChapman

/-!
Soft split of the tail `H3` (bases above 10, or small bases with exponent above 40) into finite
decide bands on `11..60` and the remaining unbounded cases.
-/

namespace OMA.R_oeis_a348319_R1_H2_R1_H3_R1

open OMA.S_oeis_a348319

/-- Bases 11 through 60 with exponents 5 through 20. -/
def H1 : Prop :=
  ∀ n k : ℕ, 10 < n → n ≤ 60 → 5 ≤ k → k ≤ 20 → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases 11 through 60 with exponents 21 through 40. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10 < n → n ≤ 60 → 21 ≤ k → k ≤ 40 → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases 11 through 60 with exponent above 40. -/
def H3 : Prop :=
  ∀ n k : ℕ, 10 < n → n ≤ 60 → 40 < k → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases above 60, or bases at most 10 with exponent above 40. -/
def H4 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k →
    ((60 < n) ∨ (n ≤ 10 ∧ 40 < k)) → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a348319_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n k hn hk hnk
  rcases hnk with hn10 | ⟨hnle10, hkgt40⟩
  · rcases le_or_gt n 60 with hn60 | hn60
    · rcases le_or_gt k 20 with hk20 | hk20
      · exact h1 n k hn10 hn60 hk hk20
      · rcases le_or_gt k 40 with hk40' | hk40'
        · have hk21 : 21 ≤ k := by omega
          exact h2 n k hn10 hn60 hk21 hk40'
        · exact h3 n k hn10 hn60 hk40'
    · exact h4 n k hn hk (Or.inl hn60)
  · exact h4 n k hn hk (Or.inr ⟨hnle10, hkgt40⟩)

end OMA.R_oeis_a348319_R1_H2_R1_H3_R1