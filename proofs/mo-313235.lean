import OMAStatements.S_mo_313235

-- Problem: mo-313235
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hpi := Real.pi_pos
  have hL : 0 < L := by linarith
  constructor
  · have h3 : Real.pi / L < 1 := by rw [div_lt_one hL]; exact h1
    have h4 : 0 < Real.pi / L := by positivity
    nlinarith
  · intro n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 1 ≤ (n:ℝ) * Real.pi / L := by
      rw [le_div_iff₀ hL]; nlinarith
    nlinarith
