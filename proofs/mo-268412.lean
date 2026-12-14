import OMAStatements.S_mo_268412

open OMA.S_mo_268412

open CategoryTheory Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_268412.main := by
  intro C _ _ _ X Y _
  have hW₂ : (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C)).IsInvertedBy
      (Under.forget (⊥_ C) ⋙ (weakEquivalences C).Q) :=
    fun _ _ f hf => (weakEquivalences C).Q_inverts f.right hf
  have hW₁ : weakEquivalences C ≤
      (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C)).isoClosure.inverseImage
        (Under.equivalenceOfIsInitial (initialIsInitial (C := C))).symm.functor :=
    fun _ _ f hf => MorphismProperty.le_isoClosure _ _ hf
  have hloc : (Under.forget (⊥_ C) ⋙ (weakEquivalences C).Q).IsLocalization
      (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C)) :=
    Functor.IsLocalization.of_equivalence_source (weakEquivalences C).Q (weakEquivalences C)
      (Under.forget (⊥_ C) ⋙ (weakEquivalences C).Q)
      (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C))
      (Under.equivalenceOfIsInitial (initialIsInitial (C := C))).symm hW₁ hW₂
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (by intro _ _ f; exact (Category.comp_id _).trans (Category.id_comp _).symm))
  have heq : (forgetPointedHoCat (C := C)).IsEquivalence := hloc.isEquivalence
  exact (forgetPointedHoCat (C := C)).map_injective
