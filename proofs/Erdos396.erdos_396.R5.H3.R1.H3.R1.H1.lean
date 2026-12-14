import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1
import Mathlib

-- Credit (first proof): @futurum-dev
-- With s = sqrt (M T): 3 B s ≤ T, and 2 B ≤ B ^ 2 ≤ T / 9, so (s + 1) B ≤ T.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1 := by
  intro B M T hB hM hT
  have hs := Nat.sqrt_le (M * T)
  generalize Nat.sqrt (M * T) = s at *
  have : 3 * (B * s) ≤ T := Nat.mul_self_le_mul_self_iff.1
    (by nlinarith [Nat.mul_le_mul_left (9 * B ^ 2) hs, Nat.mul_le_mul_right T hT])
  have := (Nat.le_div_iff_mul_le (by omega)).2 (show (s + 1) * B ≤ T by nlinarith)
  omega
