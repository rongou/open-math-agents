import OMAReductions.R_oeis_a339676_R1_H2_R1_H3_R1

/-! Step `oeis-a339676.R1.H2.R1.H3.R1.H2`: no 
^k with 1 < n ≤ 25 and `23 ≤ k ≤ 40` is a
decimal palindrome.  A finite check over 432 cases. -/

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H3_R1.H2 := by
  intro n k hn hn25 hk23 hk40
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a339676.IsPalindrome; decide)