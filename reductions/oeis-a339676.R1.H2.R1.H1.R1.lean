import OMAReductions.R_oeis_a339676_R1_H2_R1

-- Reduction oeis-a339676.R1.H2.R1.H1.R1 of step oeis-a339676.R1.H2.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of bases larger than 40 into two finite decide bands and an unbounded tail.
-/

namespace OMA.R_oeis_a339676_R1_H2_R1_H1_R1

open OMA.S_oeis_a339676

/-- Bases 41 through 60 with exponent at least 5. -/
def H1 : Prop :=
  ∀ n k : ℕ, 40 < n → n ≤ 60 → 5 ≤ k → ¬ IsPalindrome (n ^ k)

/-- Bases 61 through 100 with exponent at least 5. -/
def H2 : Prop :=
  ∀ n k : ℕ, 60 < n → n ≤ 100 → 5 ≤ k → ¬ IsPalindrome (n ^ k)

/-- Bases larger than 100 with exponent at least 5. -/
def H3 : Prop :=
  ∀ n k : ℕ, 100 < n → 5 ≤ k → ¬ IsPalindrome (n ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339676_R1_H2_R1.H1 := by
  intro h1 h2 h3 n k hn0 hk hn1
  rcases le_or_gt n 60 with hn60 | hn60
  · exact h1 n k hn1 hn60 hk
  · rcases le_or_gt n 100 with hn100 | hn100
    · exact h2 n k hn60 hn100 hk
    · exact h3 n k hn100 hk

end OMA.R_oeis_a339676_R1_H2_R1_H1_R1

-- CI cleanup: check-proof retrigger (2026-12-11T00:22Z)
