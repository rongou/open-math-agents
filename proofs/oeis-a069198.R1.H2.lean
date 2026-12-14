import OMAReductions.R_oeis_a069198_R1

namespace OMA.F1A069198

open OMA.S_oeis_a069198

/-- `step s ≥ s / 3` in each branch, so one update keeps at least a third of its input sum. -/
theorem H2_holds : OMA.R_oeis_a069198_R1.H2 := by
  intro n
  rw [show a (n + 3) = step (a (n + 2) + a (n + 1)) from rfl]
  unfold step
  split_ifs <;> omega

end OMA.F1A069198

theorem OMA.solution : OMA.R_oeis_a069198_R1.H2 := OMA.F1A069198.H2_holds
