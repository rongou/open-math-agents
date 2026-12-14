import OMAStatements.S_mo_490123

/-
Crux: For every pair of universes u and v, every C : Type u with
[Category.{max u v} C], every Grothendieck topology J on C, every X : C,
and every sieve S on X, if the sheafification into Sheaf J (Type (max u v))
of S.functorInclusion is an epimorphism, then S ∈ J X.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u v

private theorem covering_of_epi_sheafified_inclusion
    {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)
    {X : C} (S : Sieve X)
    (h : Epi ((presheafToSheaf J (Type (max u v))).map S.functorInclusion)) :
    S ∈ J X := by
  letI : Presheaf.IsLocallySurjective J S.functorInclusion := by
    rwa [← Presheaf.isLocallySurjective_presheafToSheaf_map_iff,
      Sheaf.isLocallySurjective_iff_epi]
  refine J.superset_covering (fun Y f hf => ?_)
    (Presheaf.imageSieve_mem J S.functorInclusion (U := Opposite.op X) (𝟙 X))
  obtain ⟨a, ha⟩ := hf
  change a.val = f ≫ 𝟙 X at ha
  rw [Category.comp_id] at ha
  exact ha ▸ a.property

theorem OMA.solution : type_of% @OMA.S_mo_490123.main := by
  intro C _ J _ s _ _
  let e : yoneda ⋙ presheafToSheaf J _ ≅ J.yoneda :=
    isoWhiskerRight J.yonedaCompSheafToPresheaf.symm (presheafToSheaf J _) ≪≫
      J.yoneda.associator (sheafToPresheaf J _) (presheafToSheaf J _) ≪≫
      isoWhiskerLeft J.yoneda (asIso (sheafificationAdjunction J _).counit) ≪≫
      J.yoneda.rightUnitor
  let sqIso : s.map (yoneda ⋙ presheafToSheaf J _) ≅ s.map J.yoneda :=
    (Square.mapFunctor.mapIso e).app s
  constructor
  · intro h
    have h₁₂ : Mono (s.map J.yoneda).f₁₂ :=
      inferInstanceAs (Mono (J.yoneda.map s.f₁₂))
    have h₁₃ : Mono (s.map J.yoneda).f₁₃ :=
      inferInstanceAs (Mono (J.yoneda.map s.f₁₃))
    have hm₂₄ : Mono (J.yoneda.map s.f₂₄) := Adhesive.mono_of_isPushout_of_mono_right h
    have hm₃₄ : Mono (J.yoneda.map s.f₃₄) := Adhesive.mono_of_isPushout_of_mono_left h
    have hp : (s.map J.yoneda).IsPullback := Adhesive.isPullback_of_isPushout_of_mono_left h
    refine ⟨J.yoneda.mono_of_mono_map hm₂₄, J.yoneda.mono_of_mono_map hm₃₄,
      Square.IsPullback.of_map J.yoneda hp, ?_⟩
    let S := Sieve.ofTwoArrows s.f₂₄ s.f₃₄
    have h₂₄ : S s.f₂₄ := Sieve.ofArrows_mk _ _ WalkingPair.left
    have h₃₄ : S s.f₃₄ := Sieve.ofArrows_mk _ _ WalkingPair.right
    have h' : (s.map (yoneda ⋙ presheafToSheaf J _)).IsPushout := h.of_iso sqIso.symm
    apply covering_of_epi_sheafified_inclusion J S
    constructor
    intro F g k hgk
    have cancel_leg {Y : C} (f : Y ⟶ s.X₄) (hf : S f) :
        (presheafToSheaf J _).map (yoneda.map f) ≫ g =
          (presheafToSheaf J _).map (yoneda.map f) ≫ k := by
      have fac : S.toFunctor f hf ≫ S.functorInclusion = yoneda.map f := rfl
      rw [← fac, Functor.map_comp, Category.assoc, Category.assoc, hgk]
    exact IsPushout.hom_ext h' (cancel_leg s.f₂₄ h₂₄) (cancel_leg s.f₃₄ h₃₄)
  · rintro ⟨hm₂₄, hm₃₄, hp, hS⟩
    exact ((GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback s hp hS).isPushout).of_iso
      sqIso
