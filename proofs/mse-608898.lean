import OMAStatements.S_mse_608898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_608898.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro j
  constructor
  · rintro ⟨t, h0, h98, h⟩
    have lo : (1 : ℤ) < 50 * j := by exact_mod_cast (show (1 : ℚ) < 50 * j by linarith)
    have hi : (50 : ℤ) * j < 4803 := by exact_mod_cast (show (50 : ℚ) * j < 4803 by linarith)
    omega
  · rintro ⟨lo, hi⟩
    have loQ : (1 : ℚ) ≤ j := by exact_mod_cast lo
    have hiQ : (j : ℚ) ≤ 96 := by exact_mod_cast hi
    refine ⟨(50 * (j : ℚ) - 1) / 49, ?_, ?_, ?_⟩ <;> linarith
