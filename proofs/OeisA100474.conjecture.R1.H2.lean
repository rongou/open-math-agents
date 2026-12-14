import OMAReductions.R_OeisA100474_conjecture_R1

-- Step proof (proverF2u for @YevhenDiachenko0): the terms at indices 0 and 1 are 0 and 1.
theorem OMA.solution : OMA.R_OeisA100474_conjecture_R1.H2 := by
  intro n hn
  interval_cases n
  · simp [OeisA100474.a]
  · simp [OeisA100474.a]
