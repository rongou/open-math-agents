import OMAReductions.R_oeis_a185145_R1

/-- Each `n ≤ 200` is served by one of 18 values `s` (with `s ± 1` twin primes), found by search. -/
theorem OMA.solution : OMA.R_oeis_a185145_R1.H1 := by
  intro n hn h1
  interval_cases n <;> first
    | (use 30; norm_num; done) | (use 60; norm_num; done) | (use 6; norm_num; done) | (use 12; norm_num; done)
    | (use 180; norm_num; done) | (use 420; norm_num; done) | (use 2310; norm_num; done) | (use 3300; norm_num; done)
    | (use 228; norm_num; done) | (use 5850; norm_num; done) | (use 600; norm_num; done) | (use 810; norm_num; done)
    | (use 1488; norm_num; done) | (use 2550; norm_num; done) | (use 4260; norm_num; done) | (use 42; norm_num; done)
    | (use 240; norm_num; done) | (use 5100; norm_num; done)
