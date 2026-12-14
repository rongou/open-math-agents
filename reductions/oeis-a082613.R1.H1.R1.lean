import OMAReductions.R_oeis_a082613_R1

-- Reduction oeis-a082613.R1.H1.R1 of step oeis-a082613.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of exponents above 28 into three finite bands (prime power 3^n).
-/

namespace OMA.R_oeis_a082613_R1_H1_R1

open OMA.S_oeis_a082613

/-- Exponents 29 through 40. -/
def H1 : Prop :=
  ∀ n P : ℕ, 28 < n → n ≤ 40 → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

/-- Exponents 41 through 60. -/
def H2 : Prop :=
  ∀ n P : ℕ, 40 < n → n ≤ 60 → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

/-- Exponents above 60. -/
def H3 : Prop :=
  ∀ n P : ℕ, 60 < n → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

theorem main : H1 → H2 → H3 → OMA.R_oeis_a082613_R1.H1 := by
  intro h1 h2 h3 n P hn hp hpal hdiv
  rcases le_or_gt n 40 with hn40 | hn40
  · exact h1 n P hn hn40 hp hpal hdiv
  · rcases le_or_gt n 60 with hn60 | hn60
    · exact h2 n P hn40 hn60 hp hpal hdiv
    · exact h3 n P hn60 hp hpal hdiv

end OMA.R_oeis_a082613_R1_H1_R1
