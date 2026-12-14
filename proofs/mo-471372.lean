import OMAStatements.S_mo_471372

open OMA.S_mo_471372
open CategoryTheory CategoryTheory.Limits MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_471372.main := by
  intro C _ _ _ _ _ q hq
  haveI := hq
  have hnat : ∀ (X Y : C) (f : X ⟶ Y), q X ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ q Y := by
    intro X Y f
    have h := BraidedCategory.braiding_naturality f f
    simp only [q, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, h]
  refine ⟨{ obj := fun X => cokernel (q X)
            map := fun {X Y} f => cokernel.map (q X) (q Y) (f ⊗ₘ f) (f ⊗ₘ f) (hnat X Y f)
            map_id := ?_
            map_comp := ?_ }, fun X => cokernel.π (q X), fun X => cokernel.condition (q X), ?_, ?_⟩
  · intro X
    apply coequalizer.hom_ext
    simp
  · intro X Y Z f g
    apply coequalizer.hom_ext
    simp
  · intro X
    exact ⟨cokernelIsCokernel (q X)⟩
  · intro X Y f
    exact (cokernel.π_desc _ _ _).symm
