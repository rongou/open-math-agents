import OMAStatements.S_mo_107820

open OMA.S_mo_107820

theorem OMA.solution : type_of% @OMA.S_mo_107820.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp [fiberDifferential] at h
      exact Prod.ext h (Subsingleton.elim _ _)
    · intro c
      exact ⟨(c, 0), by simp [fiberDifferential]⟩
  · constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp [fiberDifferential] at h
      exact Prod.ext (Subsingleton.elim _ _) h
    · intro c
      exact ⟨(0, -c), by simp [fiberDifferential]⟩
  · intro hs
    obtain ⟨⟨x, y⟩, hxy⟩ := hs ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    have hx : x = 0 := Subsingleton.elim _ _
    have hy : y = 0 := Subsingleton.elim _ _
    subst hx hy
    simp [fiberDifferential] at hxy
    have h2 := congrArg (TensorProduct.lid ℚ ℚ) hxy
    simp at h2
  · constructor
    · intro a b _
      exact Subsingleton.elim _ _
    · intro c
      exact ⟨0, Subsingleton.elim _ _⟩
  · constructor
    · intro a b _
      exact Subsingleton.elim _ _
    · intro c
      exact ⟨0, Subsingleton.elim _ _⟩
