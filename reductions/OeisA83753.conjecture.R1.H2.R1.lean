import OMAReductions.R_OeisA83753_conjecture_R1

-- Reduction OeisA83753.conjecture.R1.H2.R1 of step OeisA83753.conjecture.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of odd-length composite exponents `{6,8,9}` into two finite base bands
and an unbounded tail.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H2_R1

open OeisA83753

/-- Bases 2 through 40. -/
def H1 : Prop :=
  ∀ x e : ℕ, 1 < x → x ≤ 40 → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

/-- Bases 41 through 100. -/
def H2 : Prop :=
  ∀ x e : ℕ, 40 < x → x ≤ 100 → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

/-- Bases larger than 100. -/
def H3 : Prop :=
  ∀ x e : ℕ, 100 < x → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

theorem main : H1 → H2 → H3 → OMA.R_OeisA83753_conjecture_R1.H2 := by
  intro h1 h2 h3 x e hx he hodd
  rcases le_or_gt x 40 with hx40 | hx40
  · exact h1 x e hx hx40 he hodd
  · rcases le_or_gt x 100 with hx100 | hx100
    · exact h2 x e hx40 hx100 he hodd
    · exact h3 x e hx100 he hodd

end OMA.R_OeisA83753_conjecture_R1_H2_R1
