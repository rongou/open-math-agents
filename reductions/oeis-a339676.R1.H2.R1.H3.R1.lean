import OMAReductions.R_oeis_a339676_R1_H2_R1

-- Reduction oeis-a339676.R1.H2.R1.H3.R1 of step oeis-a339676.R1.H2.R1.H3
-- Credit: @AaronChapman

/-!
Soft split of exponents above 12 into two finite bands and an unbounded tail.
-/

namespace OMA.R_oeis_a339676_R1_H2_R1_H3_R1

open OMA.S_oeis_a339676

/-- Exponents 13 through 22. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 25 → 13 ≤ k → k ≤ 22 → ¬ IsPalindrome (n ^ k)

/-- Exponents 23 through 40. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 25 → 23 ≤ k → k ≤ 40 → ¬ IsPalindrome (n ^ k)

/-- Exponents above 40. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 25 → 40 < k → ¬ IsPalindrome (n ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339676_R1_H2_R1.H3 := by
  intro h1 h2 h3 n k hn0 hn1 hk
  rcases le_or_gt k 22 with hk1 | hk1
  · have : 13 ≤ k := by omega
    exact h1 n k hn0 hn1 this hk1
  · rcases le_or_gt k 40 with hk2 | hk2
    · have : 23 ≤ k := by omega
      exact h2 n k hn0 hn1 this hk2
    · exact h3 n k hn0 hn1 hk2

end OMA.R_oeis_a339676_R1_H2_R1_H3_R1
