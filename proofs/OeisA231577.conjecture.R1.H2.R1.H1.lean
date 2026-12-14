import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1

/- The four witnesses from PR #107925 can share a single application of
the reduction's positivity criterion. The kernel checks each prime. -/
theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1.H1 := by
  intro n hn hmax
  apply OMA.R_OeisA231577_conjecture_R1.pos_of n
    (if n = 20001 then 24 else if n = 20002 then 17 else if n = 20003 then 6 else 3)
    <;> interval_cases n <;> norm_num
