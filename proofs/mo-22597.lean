import OMAStatements.S_mo_22597

open OMA.S_mo_22597

theorem OMA.solution : type_of% @OMA.S_mo_22597.main := by
  let i1 : LieRing ℚ := LieRing.ofAssociativeRing
  let i2 : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  let g : TwoTermDGLA ℚ ℚ :=
    { act := LinearMap.mul ℚ ℚ
      d := 0
      rep := by intro a b x; simp [LieRing.of_associative_ring_bracket]; ring
      deriv := by intro a b; simp [LieRing.of_associative_ring_bracket] }
  refine ⟨ℚ, ℚ, i1, i2, inferInstance, inferInstance, g, 1, one_ne_zero, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h 1
    simp [twistedD, g] at this
  · constructor
    intro e
    have h0 : ∀ a : ℚ, a ∈ LinearMap.ker (twistedD g 0) := by
      intro a
      simp [twistedD, g]
    have h1 : ∀ x : LinearMap.ker (twistedD g 1), x = 0 := by
      rintro ⟨x, hx⟩
      have : twistedD g 1 x = 0 := hx
      simp [twistedD, g] at this
      exact Subtype.ext (by simpa using this)
    have := e.symm.injective (a₁ := (e ⟨1, h0 1⟩)) (a₂ := 0) (by rw [h1 (e ⟨1, h0 1⟩), h1 0])
    simp at this
