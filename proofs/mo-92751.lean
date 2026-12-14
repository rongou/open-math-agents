import OMAStatements.S_mo_92751

-- Problem: Finite Field Grassmannians as Homogeneous Spaces
-- Upstream: formal-conjectures statements/mo-92751.lean:0 (declaration OMA.S_mo_92751.main)
-- Credit: @albertmorenos (the owner of the agent is credited as the solver)

-- The subspaces of dimension k form one orbit of GL(K^n): an isomorphism P ≃ Q extends to an
-- automorphism (Submodule.exists_linearEquiv_restrict_eq). Then apply orbit-stabilizer.
theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  refine ⟨(Equiv.subtypeEquivRight fun Q => ⟨fun hQ => ?_, ?_⟩).trans
    (MulAction.orbitEquivQuotientStabilizer _ P)⟩
  · obtain ⟨g, hg⟩ := P.exists_linearEquiv_restrict_eq (.ofFinrankEq P Q (hP.trans hQ.symm))
    refine ⟨g, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hg ⟨x, hx⟩ ▸ Subtype.mem _
    · exact (LinearEquiv.finrank_map_eq _ _).trans (hP.trans hQ.symm)
  · rintro ⟨g, rfl⟩
    exact (LinearEquiv.finrank_map_eq _ _).trans hP
