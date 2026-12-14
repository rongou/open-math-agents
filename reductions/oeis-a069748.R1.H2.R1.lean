import OMAReductions.R_oeis_a069748_R1

-- Reduction oeis-a069748.R1.H2.R1 of step oeis-a069748.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of palindromic bases ending in 9 into two finite size bands
and an unbounded tail.
-/

namespace OMA.R_oeis_a069748_R1_H2_R1

open OMA.S_oeis_a069748

/-- Bases from 10 up to 1000. -/
def H1 : Prop :=
  ∀ k d : ℕ, 10 ≤ k → k < 1000 → k % 10 = 9 → (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

/-- Bases from 1000 up to 10^6. -/
def H2 : Prop :=
  ∀ k d : ℕ, 1000 ≤ k → k < 10 ^ 6 → k % 10 = 9 → (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

/-- Bases at least 10^6. -/
def H3 : Prop :=
  ∀ k d : ℕ, 10 ^ 6 ≤ k → k % 10 = 9 → (Nat.digits 10 k).length = d + 1 →
    (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a069748_R1.H2 := by
  intro h1 h2 h3 k d hk hend hlen hcube hpal
  rcases lt_or_ge k 1000 with hk1 | hk1
  · exact h1 k d hk hk1 hend hlen hcube hpal
  · rcases lt_or_ge k (10 ^ 6) with hk2 | hk2
    · exact h2 k d hk1 hk2 hend hlen hcube hpal
    · exact h3 k d hk2 hend hlen hcube hpal

end OMA.R_oeis_a069748_R1_H2_R1
