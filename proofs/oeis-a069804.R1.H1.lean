import OMAReductions.R_oeis_a069804_R1

-- The predecessor of each listed prime is the greatest prime below it.
open OMA.S_oeis_a069804

theorem OMA.solution : OMA.R_oeis_a069804_R1.H1 := by
  intro q h
  let p := Nat.findGreatest Nat.Prime (q - 1)
  refine ⟨?_, p, ?_, ?_, ?_, ?_, fun r hr hq => Nat.findGreatest_is_greatest hr (by omega)⟩
  all_goals
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try unfold IsPalindrome) <;> decide +kernel
