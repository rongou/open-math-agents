import OMAReductions.R_OeisA83753_conjecture_R1

-- Reduction OeisA83753.conjecture.R1.H1.R1 of step OeisA83753.conjecture.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of odd-length prime exponents into two finite decide bands
and an unbounded tail.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H1_R1

open OeisA83753

/-- Bases 2..15 and prime exponents 5..19. -/
def H1 : Prop :=
  ∀ x p : ℕ, 1 < x → x ≤ 15 → p.Prime → 5 ≤ p → p ≤ 19 →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

/-- Bases 2..15 and prime exponents 23..41. -/
def H2 : Prop :=
  ∀ x p : ℕ, 1 < x → x ≤ 15 → p.Prime → 19 < p → p ≤ 41 →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

/-- Bases above 15, or prime exponents above 41. -/
def H3 : Prop :=
  ∀ x p : ℕ, 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

theorem main : H1 → H2 → H3 → OMA.R_OeisA83753_conjecture_R1.H1 := by
  intro h1 h2 h3 x p hx hp hge hodd
  by_cases hx15 : x ≤ 15
  · by_cases hp19 : p ≤ 19
    · exact h1 x p hx hx15 hp hge hp19 hodd
    · by_cases hp41 : p ≤ 41
      · exact h2 x p hx hx15 hp (by omega) hp41 hodd
      · exact h3 x p hx hp hge (Or.inr (by omega)) hodd
  · exact h3 x p hx hp hge (Or.inl (by omega)) hodd

end OMA.R_OeisA83753_conjecture_R1_H1_R1
