import OMAReductions.R_oeis_a006960_R1

-- Reduction oeis-a006960.R1.H1.R1 of step oeis-a006960.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of even iteration counts from 80 upward into three bands.
-/

namespace OMA.R_oeis_a006960_R1_H1_R1

open OMA.S_oeis_a006960

/-- Iterations 80 through 120 (even). -/
def H1 : Prop :=
  ∀ k : ℕ, 80 ≤ k → k ≤ 120 → k % 2 = 0 → ¬ IsPalindrome (revAdd^[k] 196)

/-- Iterations 122 through 200 (even). -/
def H2 : Prop :=
  ∀ k : ℕ, 120 < k → k ≤ 200 → k % 2 = 0 → ¬ IsPalindrome (revAdd^[k] 196)

/-- Iterations above 200 (even). -/
def H3 : Prop :=
  ∀ k : ℕ, 200 < k → k % 2 = 0 → ¬ IsPalindrome (revAdd^[k] 196)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006960_R1.H1 := by
  intro h1 h2 h3 k hk hodd
  rcases le_or_gt k 120 with hk120 | hk120
  · exact h1 k hk hk120 hodd
  · rcases le_or_gt k 200 with hk200 | hk200
    · have : 122 ≤ k := by omega
      exact h2 k hk120 hk200 hodd
    · exact h3 k hk200 hodd

end OMA.R_oeis_a006960_R1_H1_R1