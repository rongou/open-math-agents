import OMAStatements.S_mo_312804

open OMA.S_mo_312804

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  refine ⟨⟨fun Y => ⟨⟨⟨Under.homMk Y.hom (by simp)⟩, fun a => ?_⟩⟩,
    fun Y => ⟨⟨⟨Under.homMk (terminal.from Y.right) (terminal.hom_ext _ _)⟩,
      fun a => ?_⟩⟩⟩, ?_⟩
  · apply Under.UnderMorphism.ext
    simpa using Under.w a
  · apply Under.UnderMorphism.ext
    exact terminal.hom_ext _ _
  · refine ⟨fun X => ⟨fun u => coprod.inr ≫ u.right,
      fun p => Under.homMk (coprod.desc X.hom p) (coprod.inl_desc _ _),
      fun u => ?_, fun p => ?_⟩, ?_⟩
    · apply Under.UnderMorphism.ext
      apply coprod.hom_ext
      · exact (coprod.inl_desc _ _).trans (Under.w u).symm
      · exact coprod.inr_desc _ _
    · exact coprod.inr_desc _ _
    · intro X Y f u
      show coprod.inr ≫ (u ≫ f).right = (coprod.inr ≫ u.right) ≫ f.right
      rw [Under.comp_right, Category.assoc]
