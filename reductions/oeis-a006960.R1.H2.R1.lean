import OMAReductions.R_oeis_a006960_R1

-- Reduction oeis-a006960.R1.H2.R1 of step oeis-a006960.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of odd iteration counts from 80 upward into three bands.
-/

namespace OMA.R_oeis_a006960_R1_H2_R1

open OMA.S_oeis_a006960

/-- Iterations 80 through 120 (odd). -/
def H1 : Prop :=
  ∀ k : ℕ, 80 ≤ k → k ≤ 120 → k % 2 = 1 → ¬ IsPalindrome (revAdd^[k] 196)

/-- Iterations 121 through 200 (odd). -/
def H2 : Prop :=
  ∀ k : ℕ, 121 ≤ k → k ≤ 200 → k % 2 = 1 → ¬ IsPalindrome (revAdd^[k] 196)

/-- Iterations above 200 (odd). -/
def H3 : Prop :=
  ∀ k : ℕ, 200 < k → k % 2 = 1 → ¬ IsPalindrome (revAdd^[k] 196)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006960_R1.H2 := by
  intro h1 h2 h3 k hk hodd
  rcases le_or_gt k 120 with hk120 | hk120
  · exact h1 k hk hk120 hodd
  · rcases le_or_gt k 200 with hk200 | hk200
    · exact h2 k hk120 hk200 hodd
    · exact h3 k hk200 hodd

end OMA.R_oeis_a006960_R1_H2_R1
