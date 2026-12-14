import OMAStatements.S_mo_137237

open OMA.S_mo_137237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have h1 := h 1 one_pos
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : Real.sqrt (1 ^ 2 + Real.sqrt 3 ^ 2) = 2 := by
    rw [hs, show ((1:ℝ) ^ 2 + 3) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hr2 : Real.sqrt ((2 * (1:ℝ)) ^ 2 + (0:ℝ) ^ 2) = 2 := by
    rw [show ((2 * (1:ℝ)) ^ 2 + 0 ^ 2) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hmem : expAtOrigin (1, Real.sqrt 3) ∈ expAtOrigin '' {v : ℝ × ℝ | v.1 = 1} :=
    ⟨(1, Real.sqrt 3), rfl, rfl⟩
  rw [h1] at hmem
  obtain ⟨_, _, heq⟩ := hmem
  simp only [expAtOrigin, hyperbolicDist] at heq
  simp only [hr1, hr2] at heq
  have hc : 1 ≤ Real.cosh 2 := Real.one_le_cosh 2
  have hcs : Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 = 1 := by
    have := Real.cosh_sq 2
    linarith [Real.cosh_sq 2, Real.sinh_sq 2]
  have hne : Real.cosh 2 ≠ 1 := by
    intro h0
    have : Real.sinh 2 ^ 2 = 0 := by nlinarith
    have : Real.sinh 2 = 0 := by simpa using this
    have := Real.sinh_pos_iff.mpr (show (0:ℝ) < 2 by norm_num)
    linarith
  have hinj := Real.arcosh_injOn
  have key := hinj (x₁ := 1 * Real.cosh 2 - 0 * (Real.sinh 2 / 2 * 1) - 0 * (Real.sinh 2 / 2 * Real.sqrt 3))
    (x₂ := Real.cosh 2 * Real.cosh 2 - Real.sinh 2 / 2 * (2 * 1) * (Real.sinh 2 / 2 * 1) - Real.sinh 2 / 2 * 0 * (Real.sinh 2 / 2 * Real.sqrt 3))
    (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; nlinarith) heq
  apply hne
  nlinarith [sq_nonneg (Real.cosh 2 - 1)]
