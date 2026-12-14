import OMAStatements.S_mo_298209

-- Problem: Optimization with bounds on the control and its derivative
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_298209.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have key : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by
    simp only [F]
    ring
  refine ⟨key, ?_⟩
  rw [key]
  have h1 : 0 < 1 - w := by linarith
  have h2 : a - b ≠ 0 := sub_ne_zero.mpr hab
  positivity
