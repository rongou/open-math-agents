import OMAStatements.S_arxiv_2112_14803

-- Problem: Two non-tangent unisecants in an osculating plane
-- Upstream: formal-conjectures statements/arxiv-2112.14803.lean:0 (declaration OMA.S_arxiv_2112_14803.main)
-- Credit: @Faisven22

open OMA.S_arxiv_2112_14803

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _ k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    rfl
  · intro t
    constructor
    · rintro ⟨a, b, h⟩
      have h0 : t ^ 3 = 0 := congrFun h 0
      exact eq_zero_of_pow_eq_zero h0
    · rintro rfl
      refine ⟨1, 0, ?_⟩
      ext i
      fin_cases i <;> simp
  · rintro ⟨a, b, h⟩
    have h0 : (1 : F) = 0 := congrFun h 0
    exact one_ne_zero h0
  · intro heq
    have hmem : (![0, 1, k, 0] : Fin 4 → F) ∈ line k :=
      ⟨0, 1, by ext i; fin_cases i <;> simp⟩
    rw [heq] at hmem
    have h1 : (1 : F) = 0 := hmem.2
    exact one_ne_zero h1
