import OMAStatements.S_oeis_a053824
import Mathlib

open OMA.S_oeis_a053824 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053824.main := by
  have L (k r d : ℕ) (h : r < 5 ^ k) (hd5 : d < 5) : a (r + 5 ^ k * d) = d + a r := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    have e := Nat.digits_append_zeroes_append_digits (n := r) (m := d)
      (k := k - (Nat.digits 5 r).length) (show 1 < 5 by norm_num) hd
    rw [Nat.add_sub_cancel' ((Nat.digits_length_le_iff (by norm_num) _).2 h)] at e
    rw [a, a, ← e, Nat.digits_of_lt 5 d hd.ne' hd5]
    simp [add_comm]
  have M (k j : ℕ) (h : j < 5 ^ k) : rowEntry k j = 1 + a j := by
    rw [rowEntry, add_comm, ← L k j 1 h (by norm_num), mul_one]
  refine ⟨fun k j h => ?_, fun n _ => ⟨n, fun k hk => ?_⟩⟩
  · obtain ⟨d, r, hr, rfl⟩ : ∃ d r, r < 5 ^ k ∧ j = r + 5 ^ k * d :=
      ⟨_, _, Nat.mod_lt _ (by positivity), (Nat.mod_add_div _ _).symm⟩
    have hd : d < 4 := Nat.lt_of_mul_lt_mul_left (by omega : 5 ^ k * d < 5 ^ k * 4)
    rw [M (k + 1) _ (by rw [pow_succ]; omega), rowEntry,
      show 5 ^ k + (r + 5 ^ k * d) = r + 5 ^ k * (d + 1) by ring, L k r d hr (by omega),
      L k r (d + 1) hr (by omega)]
    ring
  · have := Nat.lt_pow_self (n := k) (show 1 < 5 by norm_num)
    exact ⟨by omega, M k _ (by omega)⟩
