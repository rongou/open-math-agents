import OMAReductions.R_Green95_green_95_variants_three_palindromes_R1

-- Reduction Green95.green_95.variants.three_palindromes.R1.H2.R2 of step Green95.green_95.variants.three_palindromes.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of the induction step by the size of `n` relative to the base `g`.
This is sibling reduction `R2`; `R1.H2.R1` stays on main unchanged.
-/

namespace OMA.R_Green95_green_95_variants_three_palindromes_R1_H2_R2

open Green95

/-- One-digit range above the base: `g ≤ n < 2g`. -/
def H1 : Prop :=
  ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, g ≤ n → n < 2 * g →
    ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n

/-- Mid range: `2g ≤ n < 4g`. -/
def H2 : Prop :=
  ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 2 * g ≤ n → n < 4 * g →
    ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n

/-- Large range: `n ≥ 4g`. -/
def H3 : Prop :=
  ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 4 * g ≤ n →
    ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n

theorem main : H1 → H2 → H3 → OMA.R_Green95_green_95_variants_three_palindromes_R1.H2 := by
  intro h1 h2 h3 g hg n hn
  rcases lt_or_ge n (2 * g) with hn2 | hn2
  · exact h1 g hg n hn hn2
  · rcases lt_or_ge n (4 * g) with hn4 | hn4
    · exact h2 g hg n hn2 hn4
    · exact h3 g hg n hn4

end OMA.R_Green95_green_95_variants_three_palindromes_R1_H2_R2
