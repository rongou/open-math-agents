import OMAStatements.S_mo_442242

open CategoryTheory Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_442242.main := by
  intro k _ K _ _ _ X Y p q f h
  set g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  set P : MorphismProperty Scheme.{_} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hg : P g :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hQ : P (pullback.fst q g) := by
    have := hg.1.1; have := hg.1.2; have := hg.2
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  set F := pullback.map p g q g f (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp])
  have outer : IsPullback (F ≫ pullback.snd q g) (pullback.fst p g) g (f ≫ q) := by
    rw [pullback.lift_snd, Category.comp_id, h]
    exact (IsPullback.of_hasPullback p g).flip
  have sq : IsPullback F (pullback.fst p g) (pullback.fst q g) f :=
    IsPullback.of_right outer (by rw [pullback.lift_fst]) (IsPullback.of_hasPullback q g).flip
  exact MorphismProperty.iff_of_isPullback sq hQ

