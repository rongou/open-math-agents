import OMAReductions.R_oeis_a096469_R1
import Mathlib

set_option maxRecDepth 100000 in
open OMA.S_oeis_a096469 in
theorem OMA.solution : OMA.R_oeis_a096469_R1.H1 := by
  intro n hn1 hn3
  interval_cases n
  · refine ⟨1, le_rfl, ?_⟩
    rw [show concatPowers 1 1 = 11 by simp [concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]]; norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [show concatPowers 3 2 = 139 by simp [concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]]; norm_num
  · refine ⟨33, by norm_num, ?_⟩
    rw [show concatPowers 33 3 = 133108935937 by simp [concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]]; norm_num
