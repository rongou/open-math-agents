import OMAStatements.S_mo_117570

-- Problem mo-117570: for every non-zero commutative ring R, the set T = {x | x^3 = x} carries a group structure.
-- Upstream: statements/mo-117570.lean (declaration OMA.S_mo_117570.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. T is nonempty (it contains 0), and every nonempty type carries a commutative ring structure
-- (Mathlib: nonempty_commRing, by transport from Fin n or from a free commutative ring of the same
-- cardinality). The additive group of such a ring, written multiplicatively, is a group structure on T.

theorem OMA.solution : type_of% @OMA.S_mo_117570.main := by
  intro R _ _
  let T := {x : R // x ^ 3 = x}
  haveI : Nonempty T := ⟨⟨0, by simp⟩⟩
  obtain ⟨r⟩ := nonempty_commRing T
  letI := r
  exact ⟨(Multiplicative.ofAdd : T ≃ Multiplicative T).group⟩
