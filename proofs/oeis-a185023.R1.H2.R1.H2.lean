import OMAReductions.R_oeis_a185023_R1_H2_R1
import Mathlib

/-! In every class exactly two of the first three iterates are non-multiples of `3`. -/

open OMA.S_oeis_a185023 in
theorem OMA.solution : OMA.R_oeis_a185023_R1_H2_R1.H2 := by
  intro n hn _ _ _ h
  have F v : v % 3 = 0 ∧ 3 * f v = v ∨ v % 3 = 1 ∧ 3 * f v + 1 = 4 * v ∨
      v % 3 = 2 ∧ 3 * f v = 4 * v + 1 := by
    unfold f; split_ifs <;> omega
  have e : (∑ i ∈ Finset.range 3, if f^[i] n % 3 = 0 then 0 else 1) = 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change 0 + (if n % 3 = 0 then 0 else 1) + (if f n % 3 = 0 then 0 else 1) +
      (if f (f n) % 3 = 0 then 0 else 1) = 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have a := F n
    have b := F (f n)
    split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  dsimp only
  rw [e]
  rw [show (3:ℕ) ^ 3 = 27 by norm_num]
  nlinarith
