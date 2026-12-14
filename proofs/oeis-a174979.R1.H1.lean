import OMAReductions.R_oeis_a174979_R1

namespace OMA.F1A174979

open OMA.S_oeis_a174979

/-- Explicit primes `11, 181, 127, 641, 11251, 2161` (`n = 1, …, 6`), built from `n^3` and
cubic digits `1` before and/or after the block. -/
theorem H1_holds : OMA.R_oeis_a174979_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact ⟨[], [1], by simp [CubicDigits], by simp [CubicDigits], by norm_num [concat, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨[1], [1], by simp [CubicDigits], by simp [CubicDigits], by norm_num [concat, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨[1], [], by simp [CubicDigits], by simp [CubicDigits], by norm_num [concat, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨[], [1], by simp [CubicDigits], by simp [CubicDigits], by norm_num [concat, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨[1], [1], by simp [CubicDigits], by simp [CubicDigits], by norm_num [concat, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨[], [1], by simp [CubicDigits], by simp [CubicDigits], by norm_num [concat, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩

end OMA.F1A174979

theorem OMA.solution : OMA.R_oeis_a174979_R1.H1 := OMA.F1A174979.H1_holds
