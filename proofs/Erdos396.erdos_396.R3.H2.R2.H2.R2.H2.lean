import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2.H2 := by
  intro p n hp
  have ht : ∀ j, (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
    fun j => by
      have h := Nat.div_add_mod n (p ^ j)
      have h2 := Nat.mod_lt n (pow_pos hp.pos j)
      rw [mul_comm] at h
      split_ifs <;> exact Nat.sub_eq_of_eq_add (Nat.div_eq_of_lt_le (by rw [add_mul, mul_assoc]; omega) (by rw [add_mul, add_mul, mul_assoc]; omega))
  simp [ht]
