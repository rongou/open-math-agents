import OMAStatements.S_mo_254464

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_254464.main := by
  intro C _ _ _
  constructor
  · intro hA X
    have : IsIso (prod.fst : X ⨯ ⊥_ C ⟶ X) := hA X
    refine ⟨⟨⟨inv (prod.fst : X ⨯ ⊥_ C ⟶ X) ≫ prod.snd⟩, fun g => ?_⟩⟩
    have hu : prod.lift (𝟙 X) g = inv (prod.fst : X ⨯ ⊥_ C ⟶ X) := by
      rw [← cancel_mono (prod.fst : X ⨯ ⊥_ C ⟶ X)]
      simp [prod.lift_fst]
    calc
      g = prod.lift (𝟙 X) g ≫ prod.snd := (prod.lift_snd (𝟙 X) g).symm
      _ = inv (prod.fst : X ⨯ ⊥_ C ⟶ X) ≫ prod.snd := by rw [hu]
  · intro hT X f
    have : IsIso (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) := hT X
    refine ⟨⟨initial.to X, ?_, ?_⟩⟩
    · have hu : prod.lift (𝟙 X) f = f ≫ inv (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) := by
        rw [← cancel_mono (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C)]
        simp [prod.lift_snd]
      have h1 : f ≫ (inv (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) ≫ prod.fst) = 𝟙 X := by
        rw [← Category.assoc, ← hu]
        exact prod.lift_fst (𝟙 X) f
      have h2 : inv (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) ≫ prod.fst = initial.to X :=
        initial.hom_ext _ _
      rwa [h2] at h1
    · exact initial.hom_ext _ _
