import OMAStatements.S_mo_153627

-- Problem: Subsets of all Diophantine's sets
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_153627.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  have key : ∀ v : Option α → ℕ,
      p (v ∘ some) = (v none : ℤ) ↔ (p.map some - Poly.proj none : Poly (Option α)) v = 0 := by
    intro v
    simp [sub_eq_zero]
  exact ⟨_, key, Dioph.of_no_dummies _ _ key⟩
