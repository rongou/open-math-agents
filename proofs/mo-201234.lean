import OMAStatements.S_mo_201234

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201234.main) := by
  intro h
  have H := h Scheme.zariskiPrecoverage (Or.inl rfl)
  let X : Scheme.{0} := Spec (CommRingCat.of ℤ)
  let R : Presieve X := fun _ g => IsOpenImmersion g
  have hR : R ∈ Scheme.zariskiPrecoverage X := by
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨_, Scheme.forget.map (𝟙 X), Presieve.map_map (inferInstance : R (𝟙 X)), x, rfl⟩
    · intro Y g hg
      exact hg
  have hf : (show MorphismProperty Scheme from @Surjective) (𝟙 X) := by
    show Surjective (𝟙 X)
    infer_instance
  have key := H.comp hR (Scheme.emptyTo X) (inferInstance : R (Scheme.emptyTo X)) hf
  let p : X := (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum ℤ)
  obtain ⟨y, _⟩ := key.surj p
  exact PEmpty.elim y

