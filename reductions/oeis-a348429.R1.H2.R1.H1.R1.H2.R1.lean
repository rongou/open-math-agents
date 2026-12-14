import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1

-- Reduction oeis-a348429.R1.H2.R1.H1.R1.H2.R1 of step oeis-a348429.R1.H2.R1.H1.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of exponents at least 5 on bases 61..100 into two finite decide bands and an unbounded tail.
-/

namespace OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a348429

/-- Exponents 5 through 20 on bases 61..100 not divisible by 10. -/
def H1 : Prop :=
  ∀ m k : ℕ, 60 < m → m ≤ 100 → 5 ≤ k → k ≤ 20 → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- Exponents 21 through 40 on bases 61..100 not divisible by 10. -/
def H2 : Prop :=
  ∀ m k : ℕ, 60 < m → m ≤ 100 → 21 ≤ k → k ≤ 40 → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- Exponents above 40 on bases 61..100 not divisible by 10. -/
def H3 : Prop :=
  ∀ m k : ℕ, 60 < m → m ≤ 100 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a348429_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 m k hm hm100 hk h10
  rcases le_or_gt k 20 with hk20 | hk20
  · exact h1 m k hm hm100 hk hk20 h10
  · rcases le_or_gt k 40 with hk40 | hk40
    · have : 21 ≤ k := by omega
      exact h2 m k hm hm100 this hk40 h10
    · exact h3 m k hm hm100 hk40 h10

end OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1