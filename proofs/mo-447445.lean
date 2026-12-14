import OMAStatements.S_mo_447445
import Mathlib
open OMA.S_mo_447445
theorem OMA.solution : type_of% @OMA.S_mo_447445.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h (k : ℕ) : v (k + 1) * (k + 1) = v k * (3 * (3 * k + 2)) := by
    have := Ring.choose_smul_choose (-2 / 3 : ℚ) (Nat.le_succ k)
    simp [Nat.choose_succ_self_right, Ring.choose_one_right] at this
    simp only [v, pow_succ]
    linear_combination (-9 : ℚ) ^ k * (-9) * this
  have h0 := h m
  have h1 := h (m + 1)
  simp only [Nat.add_sub_cancel] at *
  push_cast at *
  linear_combination ((m : ℚ) + 2) ^ 4 * h1 + (-3 * ((m : ℚ) + 1) ^ 3 * (3 * (m : ℚ) + 4)) * h0
