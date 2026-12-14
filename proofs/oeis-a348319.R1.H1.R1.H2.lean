import OMAReductions.R_oeis_a348319_R1_H1_R1

open OMA.S_oeis_a348319

theorem OMA.solution : OMA.R_oeis_a348319_R1_H1_R1.H2 := by
  intro n k h4 h7 h5 h6
  unfold IsDecimalPalindrome
  interval_cases n <;> interval_cases k <;> norm_num
