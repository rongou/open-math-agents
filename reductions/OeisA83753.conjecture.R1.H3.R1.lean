import OMAReductions.R_OeisA83753_conjecture_R1

-- Reduction OeisA83753.conjecture.R1.H3.R1 of step OeisA83753.conjecture.R1.H3
-- Credit: @AaronChapman

/-!
Soft split of the even-length, eleven-divisible core into two finite bands
and an unbounded tail.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H3_R1

open OeisA83753

/-- Bases up to 220, exponents in `{6,8,9}` or primes from 5 through 19. -/
def H1 : Prop :=
  ∀ x e : ℕ, 1 < x → 11 ∣ x → x ≤ 220 →
    ((e.Prime ∧ 5 ≤ e ∧ e ≤ 19) ∨ e = 6 ∨ e = 8 ∨ e = 9) →
    Even (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

/-- Bases up to 220 and prime exponents from 23 through 41. -/
def H2 : Prop :=
  ∀ x e : ℕ, 1 < x → 11 ∣ x → x ≤ 220 → e.Prime → 19 < e → e ≤ 41 →
    Even (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

/-- Bases above 220, or prime exponents above 41. -/
def H3 : Prop :=
  ∀ x e : ℕ, 1 < x → 11 ∣ x → (220 < x ∨ (e.Prime ∧ 41 < e)) →
    ((e.Prime ∧ 5 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) →
    Even (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

theorem main : H1 → H2 → H3 → OMA.R_OeisA83753_conjecture_R1.H3 := by
  intro h1 h2 h3 x e hx h11 he hlen
  by_cases hx220 : x ≤ 220
  · rcases he with hp | hc
    · rcases le_or_gt e 19 with he19 | he19
      · exact h1 x e hx h11 hx220 (Or.inl ⟨hp.1, hp.2, he19⟩) hlen
      · rcases le_or_gt e 41 with he41 | he41
        · exact h2 x e hx h11 hx220 hp.1 he19 he41 hlen
        · exact h3 x e hx h11 (Or.inr ⟨hp.1, he41⟩) (Or.inl hp) hlen
    · exact h1 x e hx h11 hx220 (Or.inr hc) hlen
  · exact h3 x e hx h11 (Or.inl (by omega)) he hlen

end OMA.R_OeisA83753_conjecture_R1_H3_R1
