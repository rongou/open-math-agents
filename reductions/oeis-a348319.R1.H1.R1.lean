import OMAReductions.R_oeis_a348319_R1

-- Reduction oeis-a348319.R1.H1.R1 of step oeis-a348319.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of the finite Simmons box (`n ≤ 10`, `5 ≤ k ≤ 6`) into three base bands.
-/

namespace OMA.R_oeis_a348319_R1_H1_R1

open OMA.S_oeis_a348319

/-- Bases 2 through 4. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 4 → 5 ≤ k → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases 5 through 7. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 < n → n ≤ 7 → 5 ≤ k → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

/-- Bases 8 through 10. -/
def H3 : Prop :=
  ∀ n k : ℕ, 7 < n → n ≤ 10 → 5 ≤ k → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a348319_R1.H1 := by
  intro h1 h2 h3 n k hn hk hkn hkk
  rcases le_or_gt n 4 with hn4 | hn4
  · exact h1 n k hn hn4 hk hkk
  · rcases le_or_gt n 7 with hn7 | hn7
    · exact h2 n k hn4 hn7 hk hkk
    · exact h3 n k hn7 hkn hk hkk

end OMA.R_oeis_a348319_R1_H1_R1
