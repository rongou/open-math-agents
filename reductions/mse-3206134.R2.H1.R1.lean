import OMAReductions.R_mse_3206134_R2

-- Reduction mse-3206134.R2.H1.R1 of step mse-3206134.R2.H1
-- Credit: @AaronChapman

/-!
Soft split of the palindrome-value reconstruction by progression length.
-/

namespace OMA.R_mse_3206134_R2_H1_R1

open Finset OMA.S_mse_3206134

/-- Lengths 6 through 12. -/
def H1 : Prop :=
  ∀ length value : ℕ, 6 ≤ length → length ≤ 12 → 0 < value → IsPalindrome value →
    let center := sInf {root : ℕ | 2 ^ length * value < root ^ length}
    ∀ first ∈ value.divisors, 2 * first < center → first * (center - first) ∣ value →
      length - 1 ∣ center - 2 * first → (center - 2 * first - 1) ^ 2 < 4 * first →
      (∏ index ∈ range length, (first + index * ((center - 2 * first) / (length - 1)))) ≠ value

/-- Lengths 13 through 20. -/
def H2 : Prop :=
  ∀ length value : ℕ, 13 ≤ length → length ≤ 20 → 0 < value → IsPalindrome value →
    let center := sInf {root : ℕ | 2 ^ length * value < root ^ length}
    ∀ first ∈ value.divisors, 2 * first < center → first * (center - first) ∣ value →
      length - 1 ∣ center - 2 * first → (center - 2 * first - 1) ^ 2 < 4 * first →
      (∏ index ∈ range length, (first + index * ((center - 2 * first) / (length - 1)))) ≠ value

/-- Lengths above 20. -/
def H3 : Prop :=
  ∀ length value : ℕ, 20 < length → 0 < value → IsPalindrome value →
    let center := sInf {root : ℕ | 2 ^ length * value < root ^ length}
    ∀ first ∈ value.divisors, 2 * first < center → first * (center - first) ∣ value →
      length - 1 ∣ center - 2 * first → (center - 2 * first - 1) ^ 2 < 4 * first →
      (∏ index ∈ range length, (first + index * ((center - 2 * first) / (length - 1)))) ≠ value

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R2.H1 := by
  intro h1 h2 h3 length value hlen hval hpal
  rcases le_or_gt length 12 with hl12 | hl12
  · exact h1 length value hlen hl12 hval hpal
  · rcases le_or_gt length 20 with hl20 | hl20
    · exact h2 length value hl12 hl20 hval hpal
    · exact h3 length value hl20 hval hpal

end OMA.R_mse_3206134_R2_H1_R1