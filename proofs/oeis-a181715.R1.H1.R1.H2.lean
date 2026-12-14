import OMAReductions.R_oeis_a181715_R1_H1_R1

-- Step oeis-a181715.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a181715.R1.H1.R1
-- Credit: reduction by daniel-dona; step proof by adammcarter.
-- Take n = 0: every value 2 ^ i * 0 + 1 equals 1, and no prime divides 1.

theorem OMA.solution : OMA.R_oeis_a181715_R1_H1_R1.H2 := by
  intro s q hq
  exact ⟨0, fun i h => hq.not_dvd_one (by simpa using h)⟩
