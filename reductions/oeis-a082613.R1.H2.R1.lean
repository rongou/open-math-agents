import OMAReductions.R_oeis_a082613_R1

-- Reduction oeis-a082613.R1.H2.R1 of step oeis-a082613.R1.H2
-- Credit: @AaronChapman

/-!
Soft split of exponents above 50 into three finite bands.
-/

namespace OMA.R_oeis_a082613_R1_H2_R1

open OMA.S_oeis_a082613

/-- Exponents 51 through 80. -/
def H1 : Prop :=
  ∀ n p P : ℕ, 50 < n → n ≤ 80 → p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ) →
    0 < P → P < 21 ^ n → IsDecimalPalindrome P → p ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

/-- Exponents 81 through 120. -/
def H2 : Prop :=
  ∀ n p P : ℕ, 80 < n → n ≤ 120 → p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ) →
    0 < P → P < 21 ^ n → IsDecimalPalindrome P → p ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

/-- Exponents above 120. -/
def H3 : Prop :=
  ∀ n p P : ℕ, 120 < n → p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ) →
    0 < P → P < 21 ^ n → IsDecimalPalindrome P → p ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

theorem main : H1 → H2 → H3 → OMA.R_oeis_a082613_R1.H2 := by
  intro h1 h2 h3 n p P hn hp hP hpal hpdiv
  rcases le_or_gt n 80 with hn80 | hn80
  · exact h1 n p P hn hn80 hp hP hpal hpdiv
  · rcases le_or_gt n 120 with hn120 | hn120
    · exact h2 n p P hn80 hn120 hp hP hpal hpdiv
    · exact h3 n p P hn120 hp hP hpal hpdiv

end OMA.R_oeis_a082613_R1_H2_R1
