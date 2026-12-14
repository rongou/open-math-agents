import OMAStatements.S_mo_29958

open OMA.S_mo_29958

theorem OMA.solution : type_of% @OMA.S_mo_29958.main := by
  intro E F _ _ _ _ _ _ A C S v μ
  have key : S.orthogonalProjectionOnto (A v) = μ • v ↔
      A v - μ • (v : E) ∈ (LinearMap.adjoint C).range := by
    rw [← LinearMap.orthogonal_ker, Subtype.ext_iff, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_smul]
    constructor
    · intro h
      rw [← h]
      exact Submodule.sub_starProjection_mem_orthogonal _
    · intro h
      exact Submodule.eq_starProjection_of_mem_orthogonal (S.smul_mem μ v.2) h
  refine ⟨?_, ?_, ?_⟩
  · rw [key]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, hm]
      abel
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, ← hm]
      abel
  · intro h
    rw [key, h, sub_self]
    exact Submodule.zero_mem _
  · intro hS h
    have h2 := congrArg Subtype.val h
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hS]
      at h2
    simpa using h2
