import OMAReductions.R_oeis_a348319_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a348319_R1_H1_R1.H1 := by
  intro n k h1 h2 h3 h4
  interval_cases n <;> interval_cases k <;>
    first
    | (norm_num [OMA.S_oeis_a348319.IsDecimalPalindrome])
    | (simp [OMA.S_oeis_a348319.IsDecimalPalindrome, Nat.digits_def'])
    | (unfold OMA.S_oeis_a348319.IsDecimalPalindrome; decide +kernel)
