import OMAStatements.S_mo_98900

open HurwitzZeta

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98900.main) := by
  intro h
  have hThird := (h (1 / 3) (by norm_num) (by norm_num)).mpr (Or.inr (Or.inl rfl))
  have hOther := (h (2 / 3) (by norm_num) (by norm_num)).mp (by
    intro s hs₀ hs₁
    simpa only [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
      show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num, add_comm] using hThird s hs₀ hs₁)
  norm_num at hOther
