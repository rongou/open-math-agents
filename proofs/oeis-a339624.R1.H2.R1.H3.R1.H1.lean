import OMAReductions.R_oeis_a339624_R1_H2_R1_H3_R1

/-! Step `oeis-a339624.R1.H2.R1.H3.R1.H1`: no `n^k` with `1 < n ≤ 25` and `13 ≤ k ≤ 22` is a
decimal palindrome.  A finite check over 240 cases. -/

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H3_R1.H1 := by
  intro n k hn hn25 hk13 hk22
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a339624.Pal; decide)