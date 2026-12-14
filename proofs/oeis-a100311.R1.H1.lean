import OMAReductions.R_oeis_a100311_R1

/-! Step `oeis-a100311.R1.H1`: `a 0 = 1`, since the defining sum over `Finset.range 1` has the
single term `k = 0`, where `(0.choose 0) % 2 = 1` and `8 ^ 0 = 1`. -/

theorem OMA.solution : OMA.R_oeis_a100311_R1.H1 := by
  unfold OMA.R_oeis_a100311_R1.H1 OMA.S_oeis_a100311.a
  simp