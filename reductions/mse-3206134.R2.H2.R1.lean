import OMAReductions.R_mse_3206134_R2

-- Reduction mse-3206134.R2.H2.R1 of step mse-3206134.R2.H2
-- Credit: @AaronChapman

/-!
Soft split of arithmetic-progression palindrome lengths into three bands.
-/

namespace OMA.R_mse_3206134_R2_H2_R1

open Finset OMA.S_mse_3206134

/-- Lengths 6 through 20. -/
def H1 : Prop :=
  ∀ length step : ℕ, 6 ≤ length → length ≤ 20 → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

/-- Lengths 21 through 40. -/
def H2 : Prop :=
  ∀ length step : ℕ, 21 ≤ length → length ≤ 40 → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

/-- Lengths above 40. -/
def H3 : Prop :=
  ∀ length step : ℕ, 40 < length → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R2.H2 := by
  intro h1 h2 h3 length step hlen hstep first hfirst hbound
  rcases le_or_gt length 20 with hl20 | hl20
  · exact h1 length step hlen hl20 hstep first hfirst hbound
  · rcases le_or_gt length 40 with hl40 | hl40
    · exact h2 length step hl20 hl40 hstep first hfirst hbound
    · exact h3 length step hl40 hstep first hfirst hbound

end OMA.R_mse_3206134_R2_H2_R1
