import OMAReductions.R_oeis_a348319_R1_H2_R1

/-! Step `oeis-a348319.R1.H2.R1.H2`: no `n^k` with `1 < n ≤ 10` and `21 ≤ k ≤ 40` is a decimal
palindrome.  A finite check over 180 cases. -/

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R1.H2 := by
  intro n k hn hn10 hk21 hk40
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a348319.IsDecimalPalindrome; decide)