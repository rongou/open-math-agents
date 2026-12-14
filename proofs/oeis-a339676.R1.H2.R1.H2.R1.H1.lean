import OMAReductions.R_oeis_a339676_R1_H2_R1_H2_R1

/-! Step `oeis-a339676.R1.H2.R1.H2.R1.H1`: no `n ^ k` with `25 < n ≤ 40` and `11 ≤ k ≤ 20`
is a decimal palindrome. A finite check over 150 cases, mirroring the merged sibling proof
`proofs/oeis-a339676.R1.H2.R1.H3.R1.H2.lean`. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hn40 hk11 hk20
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a339676.IsPalindrome; decide)
