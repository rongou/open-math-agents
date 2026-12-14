import OMAStatements.S_mo_491348

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_491348.main := by
  intro C _ _ X Y f
  constructor
  · intro hf
    have hfs : pullback.fst f f = pullback.snd f f :=
      (cancel_mono f).mp pullback.condition
    refine ⟨⟨pullback.lift (𝟙 X) (𝟙 X) rfl, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp, hfs]
    · exact pullback.lift_fst _ _ _
  · intro hiso
    let d : X ⟶ pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl
    have hdf : d ≫ pullback.fst f f = 𝟙 X := pullback.lift_fst _ _ _
    have hds : d ≫ pullback.snd f f = 𝟙 X := pullback.lift_snd _ _ _
    have hinv : inv (pullback.fst f f) = d := by
      rw [← Category.id_comp (inv (pullback.fst f f)), ← hdf, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    have hfs : pullback.fst f f = pullback.snd f f := by
      rw [← Category.id_comp (pullback.snd f f), ← IsIso.hom_inv_id (pullback.fst f f),
        Category.assoc, hinv, hds, Category.comp_id]
    refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
    have h1 : pullback.lift g₁ g₂ hg ≫ pullback.fst f f = g₁ := pullback.lift_fst _ _ _
    have h2 : pullback.lift g₁ g₂ hg ≫ pullback.snd f f = g₂ := pullback.lift_snd _ _ _
    rw [← h1, hfs, h2]
