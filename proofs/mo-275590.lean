import OMAStatements.S_mo_275590

-- Problem: the regularity of the level set of distance function on Riemannian manifolds
-- Upstream: formal-conjectures statements/mo-275590.lean:0 (declaration OMA.S_mo_275590.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · intro x y
    constructor
    · simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    · simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  · intro x y r hr h
    by_contra hc
    push_neg at hc
    obtain ⟨hx, hy⟩ := hc
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0] at h
    nlinarith
