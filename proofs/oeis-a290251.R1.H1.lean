import OMAReductions.R_oeis_a290251_R1
import Mathlib

-- Step oeis-a290251.R1.H1: hypothesis H1 of reduction oeis-a290251.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a290251


namespace OMA.AuxStep
open OMA.S_oeis_a290251

theorem mersenne_digits (j : ℕ) : (Nat.digits 2 (2 ^ j - 1)).count 0 = 0 ∧ (Nat.digits 2 (2 ^ j - 1)).length = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 2 ^ (j+1) - 1 := by
      have : 2 ≤ 2 ^ (j+1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [Nat.digits_def' (by norm_num) hpos]
    have h2 : (2 ^ (j+1) - 1) % 2 = 1 := by
      have := Nat.one_le_two_pow (n := j)
      rw [pow_succ]; omega
    have h3 : (2 ^ (j+1) - 1) / 2 = 2 ^ j - 1 := by
      have := Nat.one_le_two_pow (n := j)
      rw [pow_succ]; omega
    rw [h2, h3]
    simp [List.count_cons, ih.1, ih.2]

theorem key (j m : ℕ) :
    a (2 ^ (j + m) + 2 ^ j - 1) = m + 1 := by
  have hd := Nat.digits_append_zeroes_append_digits (b := 2) (k := m) (m := 1) (n := 2 ^ j - 1) (by norm_num) (by norm_num)
  have hlen := (mersenne_digits j).2
  have hcnt := (mersenne_digits j).1
  rw [hlen] at hd
  have he : 2 ^ j - 1 + 2 ^ (j + m) * 1 = 2 ^ (j + m) + 2 ^ j - 1 := by
    have := Nat.one_le_two_pow (n := j)
    omega
  rw [he] at hd
  have hpos : 0 < 2 ^ (j + m) + 2 ^ j - 1 := by
    have := Nat.one_le_two_pow (n := j)
    have := Nat.one_le_two_pow (n := j + m)
    omega
  unfold a
  rw [if_neg (by omega), ← hd]
  simp [List.count_append, hcnt]
  omega

theorem firstRow_pow (j : ℕ) (hj : 1 ≤ j) : firstRow (2 ^ j) = j + 1 := by
  unfold firstRow
  apply le_antisymm
  · apply Nat.sInf_le
    show 2 ^ j ≤ rowLen (j+1)
    unfold rowLen
    simp
  · apply le_csInf
    · exact ⟨j+1, by unfold rowLen; simp⟩
    · intro n hn
      simp only [Set.mem_setOf_eq] at hn
      unfold rowLen at hn
      split_ifs at hn with h0
      · have : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        omega
      · have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hn
        omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a290251_R1.H1 := by
  unfold OMA.R_oeis_a290251_R1.H1
  intro k hk ⟨j, hj⟩ m
  subst hj
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hk
    · exact h
  rw [OMA.AuxStep.firstRow_pow j hj1]
  unfold OMA.S_oeis_a290251.T OMA.S_oeis_a290251.rowStart
  rw [if_neg (by omega)]
  have h2 := OMA.AuxStep.key j m
  have e : 2 ^ (j + 1 + m - 1) + 2 ^ j - 1 = 2 ^ (j + m) + 2 ^ j - 1 := by
    have : j + 1 + m - 1 = j + m := by omega
    rw [this]
  rw [e]
  exact h2
