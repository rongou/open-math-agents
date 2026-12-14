import OMAStatements.S_oeis_a179799
import Mathlib

namespace LabA
open OMA.S_oeis_a179799

lemma sqrt_val : Nat.sqrt (2 ^ 13) = 90 := by
  symm
  rw [Nat.eq_sqrt]
  norm_num

lemma two_not_square : ∀ k : ℕ, 2 ≠ k ^ 2 := by
  intro k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> omega
  · have h4 : 2 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left h 2
    omega

lemma not_thirteenth : ∀ k : ℕ, 45 ≠ k ^ 13 := by
  intro k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> omega
  · have h4 : 2 ^ 13 ≤ k ^ 13 := Nat.pow_le_pow_left h 13
    omega

/-- The gap is taken with exponent thirteen and the bound with exponent eleven: at the first
position, with x equal to two and y equal to forty-five, the left side is 92 and the right side 23. -/
theorem not_main : ¬ (type_of% @OMA.S_oeis_a179799.main) := by
  intro h
  have h1 := h 1 2 45 Nat.one_pos 2 (show positions[1 - 1]? = some 2 from rfl) (le_refl 2)
    (by norm_num) two_not_square not_thirteenth (by norm_num)
  unfold recordGap at h1
  rw [sqrt_val] at h1
  norm_num at h1

end LabA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179799.main) := LabA.not_main
