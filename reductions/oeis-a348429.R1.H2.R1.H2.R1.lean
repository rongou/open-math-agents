import OMAReductions.R_oeis_a348429_R1_H2_R1

-- Reduction oeis-a348429.R1.H2.R1.H2.R1 of step oeis-a348429.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of exponents above 10 into two finite bands and an unbounded tail.
-/

namespace OMA.R_oeis_a348429_R1_H2_R1_H2_R1

open OMA.S_oeis_a348429

/-- Exponents 11 through 20. -/
def H1 : Prop :=
  ∀ m k : ℕ, 1 < m → m ≤ 25 → 11 ≤ k → k ≤ 20 → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- Exponents 21 through 40. -/
def H2 : Prop :=
  ∀ m k : ℕ, 1 < m → m ≤ 25 → 21 ≤ k → k ≤ 40 → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- Exponents above 40. -/
def H3 : Prop :=
  ∀ m k : ℕ, 1 < m → m ≤ 25 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a348429_R1_H2_R1.H2 := by
  intro h1 h2 h3 m k hn0 hn1 hk
  rcases le_or_gt k 20 with hk1 | hk1
  · have : 11 ≤ k := by omega
    exact h1 m k hn0 hn1 this hk1
  · rcases le_or_gt k 40 with hk2 | hk2
    · have : 21 ≤ k := by omega
      exact h2 m k hn0 hn1 this hk2
    · exact h3 m k hn0 hn1 hk2

end OMA.R_oeis_a348429_R1_H2_R1_H2_R1
