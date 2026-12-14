import OMAReductions.R_oeis_a348429_R1_H2_R1

-- Reduction oeis-a348429.R1.H2.R1.H1.R1 of step oeis-a348429.R1.H2.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of bases larger than 25 (not multiples of 10) into two finite decide bands
and an unbounded tail.
-/

namespace OMA.R_oeis_a348429_R1_H2_R1_H1_R1

open OMA.S_oeis_a348429

/-- Bases 26 through 60, not multiples of 10, with exponent at least 5. -/
def H1 : Prop :=
  ∀ m k : ℕ, 25 < m → m ≤ 60 → 5 ≤ k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- Bases 61 through 100, not multiples of 10, with exponent at least 5. -/
def H2 : Prop :=
  ∀ m k : ℕ, 60 < m → m ≤ 100 → 5 ≤ k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- Bases larger than 100, not multiples of 10, with exponent at least 5. -/
def H3 : Prop :=
  ∀ m k : ℕ, 100 < m → 5 ≤ k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a348429_R1_H2_R1.H1 := by
  intro h1 h2 h3 m k hm hk h10
  rcases le_or_gt m 60 with hm60 | hm60
  · exact h1 m k hm hm60 hk h10
  · rcases le_or_gt m 100 with hm100 | hm100
    · exact h2 m k hm60 hm100 hk h10
    · exact h3 m k hm100 hk h10

end OMA.R_oeis_a348429_R1_H2_R1_H1_R1
