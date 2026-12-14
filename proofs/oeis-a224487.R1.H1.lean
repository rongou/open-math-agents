import OMAReductions.R_oeis_a224487_R1

open OMA.S_oeis_a224487 in
theorem OMA.solution : OMA.R_oeis_a224487_R1.H1 := by
  intro n _ _
  interval_cases n
  · exact ⟨2, by norm_num [Nat.fib, show S 2 2 = 3 from rfl]⟩
  · exact ⟨4, by norm_num [Nat.fib, show S 3 4 = 37 from rfl]⟩
  · exact ⟨4, by norm_num [Nat.fib, show S 4 4 = 229 from rfl]⟩
  · exact ⟨6, by norm_num [Nat.fib, show S 5 6 = 7207 from rfl]⟩
  · exact ⟨10, by norm_num [Nat.fib, show S 6 10 = 853211 from rfl]⟩
