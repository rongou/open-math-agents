import OMAReductions.R_mo_332846_R1

-- Draft only; mirrors the checked parent reduction proof, but this file is
-- not checked against the pinned OMA toolchain.
theorem OMA.solution : OMA.R_mo_332846_R1.H2 := by
  intro n
  cases n with
  | zero => exact Or.inl ⟨rfl, by simp, by simp⟩
  | succ n => exact Or.inr ⟨n, rfl, by simp, by simp⟩
