import OMAStatements.S_mo_332846
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_332846

namespace OMA.ResolutionAux

universe u v

noncomputable section

variable {C : Type u} [Category.{v} C]

private abbrev envelope [HasProducts.{v} C] (J : C) : C ⥤ C where
  obj X := ∏ᶜ fun _ : X ⟶ J => J
  map f := Pi.lift fun h => Pi.π _ (f ≫ h)
  map_id X := by ext h; simp
  map_comp f g := by ext h; simp

private def inclusion [HasProducts.{v} C] (J : C) : 𝟭 C ⟶ envelope J where
  app X := Pi.lift fun h : X ⟶ J => h
  naturality X Y f := by
    change f ≫ Pi.lift (fun h : Y ⟶ J => h) = _
    apply Pi.hom_ext
    intro h
    simp [envelope, Category.assoc]

private theorem inclusion_mono [HasProducts.{v} C] {J : C} (hJ : IsCoseparator J)
    (X : C) : Mono ((inclusion J).app X) := by
  constructor
  intro Z f g w
  apply (isCoseparator_def J).mp hJ
  intro h
  have hh := congrArg (fun t => t ≫ Pi.π (fun _ : X ⟶ J => J) h) w
  change _ ≫ Pi.π _ h = _ ≫ Pi.π _ h at hh
  simpa only [Category.assoc, inclusion, Pi.lift_π] using hh

variable [Abelian C] {E : C ⥤ C} (η : 𝟭 C ⟶ E)

private abbrev quotient : C ⥤ C where
  obj X := cokernel (η.app X)
  map f := cokernel.map _ _ f (E.map f) (η.naturality f).symm
  map_id X := by
    apply (cancel_epi (cokernel.π (η.app X))).mp
    simp [cokernel.map]
  map_comp f g := by
    apply (cancel_epi (cokernel.π (η.app _))).mp
    simp [cokernel.map, Category.assoc]

private abbrev iterate : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => iterate n ⋙ quotient η

private abbrev obj (X : C) (n : ℕ) := E.obj ((iterate η n).obj X)

private def differential (X : C) (n : ℕ) : obj η X n ⟶ obj η X (n+1) :=
  cokernel.π (η.app ((iterate η n).obj X)) ≫ η.app ((iterate η (n+1)).obj X)

private lemma differential_squared (X : C) (n : ℕ) :
    differential η X n ≫ differential η X (n+1) = 0 := by
  change (cokernel.π (η.app ((iterate η n).obj X)) ≫
      η.app (cokernel (η.app ((iterate η n).obj X)))) ≫
    cokernel.π (η.app (cokernel (η.app ((iterate η n).obj X)))) ≫
      η.app (cokernel (η.app (cokernel (η.app ((iterate η n).obj X))))) = 0
  rw [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

private abbrev complex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (obj η X) (differential η X) (differential_squared η X)

private lemma complex_d (X : C) (n : ℕ) :
    (complex η X).d n (n + 1) = differential η X n :=
  CochainComplex.of_d _ _ _

private def complexMap {X Y : C} (f : X ⟶ Y) : complex η X ⟶ complex η Y :=
  CochainComplex.ofHom (fun n => E.map ((iterate η n).map f)) (by
    intro n
    rw [complex_d, complex_d]
    let f₀ := (iterate η n).map f
    let f₁ := cokernel.map _ _ f₀ (E.map f₀) (η.naturality f₀).symm
    change E.map f₀ ≫ cokernel.π (η.app ((iterate η n).obj Y)) ≫
        η.app (cokernel (η.app ((iterate η n).obj Y))) =
      (cokernel.π (η.app ((iterate η n).obj X)) ≫
        η.app (cokernel (η.app ((iterate η n).obj X)))) ≫ E.map f₁
    rw [Category.assoc, ← η.naturality f₁]
    simp only [Functor.id_map, f₁, cokernel.map, cokernel.π_desc_assoc, Category.assoc])

private lemma augmentation_zero (X : C) :
    η.app X ≫ differential η X 0 = 0 := by
  change η.app X ≫ cokernel.π (η.app X) ≫ η.app (cokernel (η.app X)) = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

private def augmentation (X : C) : (CochainComplex.single₀ C).obj X ⟶ complex η X :=
  HomologicalComplex.mkHomFromSingle (η.app X) (by
    intro k hk
    have e : k = 1 := hk.symm
    subst k
    rw [complex_d]
    exact augmentation_zero η X)

private lemma augmentation_f (X : C) :
    (augmentation η X).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).hom ≫ η.app X := by
  exact HomologicalComplex.mkHomFromSingle_f _ _

variable [monoη : ∀ X, Mono (η.app X)]

private lemma exactPair {A B D P : C} (f : B ⟶ D) (p : A ⟶ B) [Epi p]
    (m : cokernel f ⟶ P) [Mono m] (w : (p ≫ f) ≫ (cokernel.π f ≫ m) = 0) :
    (ShortComplex.mk (p ≫ f) (cokernel.π f ≫ m) w).Exact := by
  apply (ShortComplex.exact_iff_mono_cokernel_desc _).2
  have e : cokernel.desc (p ≫ f) (cokernel.π f ≫ m) w =
      (cokernelEpiComp p f).hom ≫ m := by
    apply (cancel_epi (cokernel.π (p ≫ f))).mp
    simp [cokernelEpiComp_hom]
  rw [e]
  infer_instance

private def resolution [∀ X, Injective (E.obj X)] (X : C) : InjectiveResolution X where
  cocomplex := complex η X
  injective n := inferInstanceAs (Injective (obj η X n))
  ι := augmentation η X
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · let S := ShortComplex.mk (η.app X) (differential η X 0) (by
          exact augmentation_zero η X)
        refine (ShortComplex.exact_and_mono_f_iff_of_iso (S₂ := S) ?_).2 ⟨?_, ?_⟩
        · refine ShortComplex.isoMk
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X)
            (Iso.refl _) (Iso.refl _) ?_ ?_
          · change _ ≫ η.app X = (augmentation η X).f 0 ≫ 𝟙 _
            rw [Category.comp_id, augmentation_f]
          · change 𝟙 _ ≫ differential η X 0 = (complex η X).d 0 (0+1) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, complex_d]
        · have h := exactPair (η.app X) (𝟙 X) (η.app ((quotient η).obj X)) (by
            rw [Category.id_comp]
            exact augmentation_zero η X)
          simp only [Category.id_comp] at h
          exact h
        · change Mono (η.app X)
          infer_instance
      · rfl
      · rfl
      · exact (complex η X).shape 0 0 (by decide)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1) (by simp) (by simp)]
        change (ShortComplex.mk ((complex η X).d n (n+1))
          ((complex η X).d (n+1) (n+1+1)) _).Exact
        let p : E.obj ((iterate η n).obj X) ⟶ (iterate η (n+1)).obj X :=
          cokernel.π (η.app ((iterate η n).obj X))
        let : Epi p := inferInstanceAs (Epi (cokernel.π (η.app ((iterate η n).obj X))))
        let S := ShortComplex.mk (differential η X n) (differential η X (n+1))
          (differential_squared η X n)
        apply (ShortComplex.exact_iff_of_iso (S₂ := S) ?_).2
        · let m := η.app ((iterate η (n+1+1)).obj X)
          let : Mono m := monoη _
          exact exactPair (η.app ((iterate η (n+1)).obj X)) p m (differential_squared η X n)
        · refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
          · change 𝟙 _ ≫ differential η X n = (complex η X).d n (n+1) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, complex_d]
          · change 𝟙 _ ≫ differential η X (n+1) = (complex η X).d (n+1) (n+1+1) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, complex_d]
      · exact CochainComplex.exactAt_succ_single_obj X n⟩

private theorem canonical [∀ X, Injective (E.obj X)] :
    Canonical (resolution η) := by
  have compat : ∀ {X Y : C} (f : X ⟶ Y), (resolution η X).ι ≫ complexMap η f =
      (CochainComplex.single₀ C).map f ≫ (resolution η Y).ι := by
    intro X Y f
    apply HomologicalComplex.from_single_hom_ext
    change (augmentation η X).f 0 ≫ E.map f =
      ((CochainComplex.single₀ C).map f).f 0 ≫ (augmentation η Y).f 0
    rw [augmentation_f, augmentation_f]
    erw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (fun t => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).hom ≫ t)
      (η.naturality f).symm
  refine ⟨fun f => complexMap η f, ?_, ?_, compat, ?_⟩
  · intro X
    ext n
    change E.map ((iterate η n).map (𝟙 X)) = 𝟙 _
    simp
  · intro X Y Z f g
    ext n
    change E.map ((iterate η n).map (f ≫ g)) =
      E.map ((iterate η n).map f) ≫ E.map ((iterate η n).map g)
    simp
  · intro X Y f J
    refine ⟨J.desc f (resolution η X), InjectiveResolution.desc_commutes _ _ _, ?_⟩
    intro b hb
    exact ⟨InjectiveResolution.descHomotopy f _ _ (InjectiveResolution.desc_commutes _ _ _) hb⟩

private theorem existsCanonical [HasLimitsOfSize.{v,v} C] [EnoughInjectives C] [HasSeparator C] :
    ∃ R : ∀ F : C, InjectiveResolution F, Canonical R := by
  obtain ⟨J, hI, hJ⟩ := Abelian.has_injective_coseparator _ (isSeparator_separator C)
  let (X : C) : Mono ((inclusion J).app X) := inclusion_mono hJ X
  let (X : C) : Injective ((envelope J).obj X) :=
    inferInstanceAs (Injective (∏ᶜ fun _ : X ⟶ J => J))
  exact ⟨resolution (inclusion J), canonical (inclusion J)⟩

end
end OMA.ResolutionAux

theorem OMA.solution : type_of% @OMA.S_mo_332846.main := by
  intro X
  obtain ⟨R, hR⟩ := OMA.ResolutionAux.existsCanonical (C := Coeff X)
  refine ⟨R, hR, ?_⟩
  intro ℓ hℓ n
  exact ⟨⟨(R (integral X ℓ)).extAddEquivCohomologyClass⟩,
    ⟨(R (rational X ℓ)).extAddEquivCohomologyClass⟩⟩
