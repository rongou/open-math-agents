import OMAStatements.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro x y hxy
    refine ⟨by linarith [neg_sq y], ?_⟩
    constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      rw [hy0] at hxy
      have hx2 : x ^ 2 = 1 ^ 2 := by linarith
      exact ⟨eq_or_eq_neg_of_sq_eq_sq x 1 hx2, hy0⟩
    · rintro ⟨_, hy0⟩
      linarith
