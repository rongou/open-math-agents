import OMAReductions.R_Green55_green_55_R2

-- Step Green55.green_55.R2.H2: hypothesis H2 of reduction Green55.green_55.R2
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot)
-- H2 := ∀ (p n : ℕ) [Fact p.Prime], Fintype.card (𝔽 p n) = p ^ n

theorem OMA.solution : OMA.R_Green55_green_55_R2.H2 := by
  intro p n _
  simp [ZMod.card]
