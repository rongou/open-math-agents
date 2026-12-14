import OMAStatements.S_mo_28827

open CategoryTheory CategoryTheory.Limits ZeroObject OMA.S_mo_28827

namespace OMA.P_mo_28827

universe v u

/-! ### Helper wrappers normalizing `homologyFunctor` to `HomologicalComplex.homology` -/

private noncomputable def isoRD {A B : Type u} [Category.{v} A] [Category.{v} B]
    [Abelian A] [EnoughInjectives A] [Abelian B]
    {X : A} (I : InjectiveResolution X) (F : A ⥤ B) [F.Additive] (n : ℕ) :
    (F.rightDerived n).obj X ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n :=
  I.isoRightDerivedObj F n

private lemma isoRD_hom_naturality {A B : Type u} [Category.{v} A] [Category.{v} B]
    [Abelian A] [EnoughInjectives A] [Abelian B]
    {X Y : A} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0)
    (F : A ⥤ B) [F.Additive] (n : ℕ) :
    (F.rightDerived n).map f ≫ (isoRD J F n).hom =
      (isoRD I F n).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ comm F n

private lemma isoRD_inv_naturality {A B : Type u} [Category.{v} A] [Category.{v} B]
    [Abelian A] [EnoughInjectives A] [Abelian B]
    {X Y : A} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0)
    (F : A ⥤ B) [F.Additive] (n : ℕ) :
    (isoRD I F n).inv ≫ (F.rightDerived n).map f =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n ≫
        (isoRD J F n).inv :=
  InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ comm F n

private lemma natTrans_rightDerived_app {A B : Type u} [Category.{v} A] [Category.{v} B]
    [Abelian A] [EnoughInjectives A] [Abelian B]
    {F F' : A ⥤ B} [F.Additive] [F'.Additive] (α : F ⟶ F')
    {X : A} (I : InjectiveResolution X) (n : ℕ) :
    (NatTrans.rightDerived α n).app X =
      (isoRD I F n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) n ≫
        (isoRD I F' n).inv :=
  InjectiveResolution.rightDerived_app_eq α I n

private lemma desc_f_zero {A : Type u} [Category.{v} A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) (J : InjectiveResolution Y) (I : InjectiveResolution X) :
    I.ι.f 0 ≫ (InjectiveResolution.desc f J I).f 0 = f ≫ J.ι.f 0 :=
  InjectiveResolution.desc_commutes_zero f J I

private lemma compComplexIso_naturality {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C]
    (G : A ⥤ B) [G.Additive] (F : B ⥤ C) [F.Additive]
    {K L : CochainComplex A ℕ} (φ : K ⟶ L) :
    ((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map φ ≫
        (compComplexIso G F L).hom =
      (compComplexIso G F K).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ F)) (ComplexShape.up ℕ)).inv.naturality φ

private lemma compComplexIso_whiskerLeft {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C]
    (G : A ⥤ B) [G.Additive] {F F' : B ⥤ C} [F.Additive] [F'.Additive]
    (α : F ⟶ F') (K : CochainComplex A ℕ) :
    (NatTrans.mapHomologicalComplex (Functor.whiskerLeft G α) (ComplexShape.up ℕ)).app K ≫
        (compComplexIso G F' K).hom =
      (compComplexIso G F K).hom ≫
        (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) := by
  ext n
  change α.app (G.obj (K.X n)) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (G.obj (K.X n))
  simp

private lemma compComplexIso_whiskerRight {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C]
    {G G' : A ⥤ B} [G.Additive] [G'.Additive] (β : G ⟶ G')
    (F : B ⥤ C) [F.Additive] (K : CochainComplex A ℕ) :
    (NatTrans.mapHomologicalComplex (Functor.whiskerRight β F) (ComplexShape.up ℕ)).app K ≫
        (compComplexIso G' F K).hom =
      (compComplexIso G F K).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K) := by
  ext n
  change F.map (β.app (K.X n)) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (β.app (K.X n))
  simp

/-! ### Section 1: Second Edge Morphism `e₂` (Parts 3 and 4) -/

section Edge2

variable {B C : Type u} [Category.{v} B] [Category.{v} C] [Abelian B] [Abelian C]

private lemma map_iCycles_comp_g (F : B ⥤ C) [F.Additive] (S : ShortComplex B) :
    F.map S.iCycles ≫ (F.mapShortComplex.obj S).g = 0 := by
  change F.map S.iCycles ≫ F.map S.g = 0
  rw [← F.map_comp]
  simp

private noncomputable def cyclesPreservesIso (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) :
    F.obj S.cycles ≅ (F.mapShortComplex.obj S).cycles := by
  let hlim₁ : IsLimit (KernelFork.ofι (F.map S.iCycles) (map_iCycles_comp_g F S)) :=
    KernelFork.mapIsLimit (KernelFork.ofι S.iCycles S.iCycles_g) S.cyclesIsKernel F
  let hlim₂ : IsLimit (KernelFork.ofι (F.mapShortComplex.obj S).iCycles
      (F.mapShortComplex.obj S).iCycles_g) :=
    (F.mapShortComplex.obj S).cyclesIsKernel
  exact IsLimit.conePointUniqueUpToIso hlim₁ hlim₂

private lemma cyclesPreservesIso_hom_iCycles (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) :
    (cyclesPreservesIso F S).hom ≫ (F.mapShortComplex.obj S).iCycles = F.map S.iCycles :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

private lemma cyclesPreservesIso_hom_eq (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) :
    (cyclesPreservesIso F S).hom =
      (F.mapShortComplex.obj S).liftCycles (F.map S.iCycles) (map_iCycles_comp_g F S) := by
  apply ShortComplex.cycles_ext
  have h1 : (F.mapShortComplex.obj S).liftCycles (F.map S.iCycles) (map_iCycles_comp_g F S) ≫
      (F.mapShortComplex.obj S).iCycles = F.map S.iCycles :=
    ShortComplex.liftCycles_i _ _ _
  rw [h1, cyclesPreservesIso_hom_iCycles]

private lemma toCycles_comp_cyclesPreservesIso_inv (F : B ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex B) :
    (F.mapShortComplex.obj S).toCycles ≫ (cyclesPreservesIso F S).inv = F.map S.toCycles := by
  have h : (F.mapShortComplex.obj S).toCycles ≫ (cyclesPreservesIso F S).inv ≫
      (cyclesPreservesIso F S).hom = F.map S.toCycles ≫ (cyclesPreservesIso F S).hom := by
    rw [Iso.inv_hom_id, Category.comp_id]
    apply ShortComplex.cycles_ext
    rw [ShortComplex.toCycles_i]
    change F.map S.f = (F.map S.toCycles ≫ (cyclesPreservesIso F S).hom) ≫
      (F.mapShortComplex.obj S).iCycles
    rw [Category.assoc, cyclesPreservesIso_hom_iCycles]
    exact (congrArg F.map S.toCycles_i.symm).trans (F.map_comp S.toCycles S.iCycles)
  rw [← Category.assoc] at h
  exact (cancel_mono (cyclesPreservesIso F S).hom).mp h
/-
  apply ShortComplex.cycles_ext
  rw [Category.assoc, cyclesPreservesIso_hom_iCycles, ShortComplex.toCycles_i]
  change F.map S.f = F.map S.toCycles ≫ F.map S.iCycles
  rw [← F.map_comp, ShortComplex.toCycles_i]
-/

private noncomputable def edge2ShortComplex (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) :
    (F.mapShortComplex.obj S).homology ⟶ F.obj S.homology :=
  (F.mapShortComplex.obj S).descHomology
    ((cyclesPreservesIso F S).inv ≫ F.map S.homologyπ)
    (by
      rw [← Category.assoc, toCycles_comp_cyclesPreservesIso_inv]
      change F.map S.toCycles ≫ F.map S.homologyπ = 0
      rw [← F.map_comp]
      simp)

private lemma cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (S : ShortComplex B) :
    (cyclesPreservesIso F S).hom ≫ (F.mapShortComplex.obj S).homologyπ ≫
      edge2ShortComplex F S = F.map S.homologyπ := by
  rw [edge2ShortComplex, ShortComplex.π_descHomology, Iso.hom_inv_id_assoc]

private lemma edge2ShortComplex_naturality (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    {S₁ S₂ : ShortComplex B} (φ : S₁ ⟶ S₂) :
    ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫ edge2ShortComplex F S₂ =
      edge2ShortComplex F S₁ ≫ F.map (ShortComplex.homologyMap φ) := by
  have hcyc : (cyclesPreservesIso F S₁).hom ≫ ShortComplex.cyclesMap (F.mapShortComplex.map φ) =
      F.map (ShortComplex.cyclesMap φ) ≫ (cyclesPreservesIso F S₂).hom := by
    apply ShortComplex.cycles_ext
    rw [Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
      cyclesPreservesIso_hom_iCycles, Category.assoc, cyclesPreservesIso_hom_iCycles]
    change F.map S₁.iCycles ≫ F.map φ.τ₂ = F.map (ShortComplex.cyclesMap φ) ≫ F.map S₂.iCycles
    rw [← F.map_comp, ← F.map_comp, ShortComplex.cyclesMap_i]
  rw [← cancel_epi (F.mapShortComplex.obj S₁).homologyπ,
    ← cancel_epi (cyclesPreservesIso F S₁).hom]
  calc
    (cyclesPreservesIso F S₁).hom ≫ (F.mapShortComplex.obj S₁).homologyπ ≫
        ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫ edge2ShortComplex F S₂
        = ((cyclesPreservesIso F S₁).hom ≫ ShortComplex.cyclesMap (F.mapShortComplex.map φ)) ≫
            (F.mapShortComplex.obj S₂).homologyπ ≫ edge2ShortComplex F S₂ := by
          rw [ShortComplex.homologyπ_naturality_assoc, Category.assoc]
    _ = F.map (ShortComplex.cyclesMap φ) ≫
          ((cyclesPreservesIso F S₂).hom ≫ (F.mapShortComplex.obj S₂).homologyπ ≫
            edge2ShortComplex F S₂) := by
          rw [hcyc, Category.assoc]
    _ = F.map (ShortComplex.cyclesMap φ) ≫ F.map S₂.homologyπ := by
          rw [cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex]
    _ = F.map S₁.homologyπ ≫ F.map (ShortComplex.homologyMap φ) := by
          rw [← F.map_comp, ← F.map_comp, ShortComplex.homologyπ_naturality]
    _ = ((cyclesPreservesIso F S₁).hom ≫ (F.mapShortComplex.obj S₁).homologyπ ≫
          edge2ShortComplex F S₁) ≫ F.map (ShortComplex.homologyMap φ) := by
          rw [cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex]
    _ = (cyclesPreservesIso F S₁).hom ≫ (F.mapShortComplex.obj S₁).homologyπ ≫
          edge2ShortComplex F S₁ ≫ F.map (ShortComplex.homologyMap φ) := by
          simp only [Category.assoc]

private def mapShortComplexNatTrans {F F' : B ⥤ C} [F.Additive] [F'.Additive]
    (α : F ⟶ F') (S : ShortComplex B) :
    F.mapShortComplex.obj S ⟶ F'.mapShortComplex.obj S where
  τ₁ := α.app S.X₁
  τ₂ := α.app S.X₂
  τ₃ := α.app S.X₃
  comm₁₂ := (α.naturality S.f).symm
  comm₂₃ := (α.naturality S.g).symm

private lemma edge2ShortComplex_natTrans {F F' : B ⥤ C}
    [F.Additive] [PreservesFiniteLimits F] [F'.Additive] [PreservesFiniteLimits F']
    (α : F ⟶ F') (S : ShortComplex B) :
    edge2ShortComplex F S ≫ α.app S.homology =
      ShortComplex.homologyMap (mapShortComplexNatTrans α S) ≫ edge2ShortComplex F' S := by
  have hcyc : (cyclesPreservesIso F S).hom ≫
      ShortComplex.cyclesMap (mapShortComplexNatTrans α S) =
      α.app S.cycles ≫ (cyclesPreservesIso F' S).hom := by
    apply ShortComplex.cycles_ext
    rw [Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
      cyclesPreservesIso_hom_iCycles, Category.assoc, cyclesPreservesIso_hom_iCycles]
    exact α.naturality S.iCycles
  rw [← cancel_epi (F.mapShortComplex.obj S).homologyπ,
    ← cancel_epi (cyclesPreservesIso F S).hom]
  calc
    (cyclesPreservesIso F S).hom ≫ (F.mapShortComplex.obj S).homologyπ ≫
        edge2ShortComplex F S ≫ α.app S.homology
        = ((cyclesPreservesIso F S).hom ≫ (F.mapShortComplex.obj S).homologyπ ≫
            edge2ShortComplex F S) ≫ α.app S.homology := by
          simp only [Category.assoc]
    _ = F.map S.homologyπ ≫ α.app S.homology := by
          rw [cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex]
    _ = α.app S.cycles ≫ F'.map S.homologyπ := α.naturality S.homologyπ
    _ = α.app S.cycles ≫ ((cyclesPreservesIso F' S).hom ≫
          (F'.mapShortComplex.obj S).homologyπ ≫ edge2ShortComplex F' S) := by
          rw [cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex]
    _ = ((cyclesPreservesIso F S).hom ≫ ShortComplex.cyclesMap (mapShortComplexNatTrans α S)) ≫
          (F'.mapShortComplex.obj S).homologyπ ≫ edge2ShortComplex F' S := by
          rw [← Category.assoc, hcyc]
    _ = (cyclesPreservesIso F S).hom ≫ (F.mapShortComplex.obj S).homologyπ ≫
          ShortComplex.homologyMap (mapShortComplexNatTrans α S) ≫ edge2ShortComplex F' S := by
          rw [Category.assoc, ShortComplex.homologyπ_naturality_assoc]

private noncomputable def edge2Complex (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex B ℕ) (q : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology q ⟶ F.obj (K.homology q) :=
  edge2ShortComplex F (K.sc q)

private lemma edge2Complex_naturality (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    {K L : CochainComplex B ℕ} (ψ : K ⟶ L) (q : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
      edge2Complex F L q =
    edge2Complex F K q ≫ F.map (HomologicalComplex.homologyMap ψ q) :=
  edge2ShortComplex_naturality F
    ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) q).map ψ)

private lemma edge2Complex_natTrans {F F' : B ⥤ C}
    [F.Additive] [PreservesFiniteLimits F] [F'.Additive] [PreservesFiniteLimits F']
    (α : F ⟶ F') (K : CochainComplex B ℕ) (q : ℕ) :
    edge2Complex F K q ≫ α.app (K.homology q) =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) q ≫
        edge2Complex F' K q :=
  edge2ShortComplex_natTrans α (K.sc q)

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]

private noncomputable def edge2App (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (q : ℕ) (X : A) :
    ((G ⋙ F).rightDerived q).obj X ⟶ F.obj ((G.rightDerived q).obj X) :=
  let I := injectiveResolution X
  (isoRD I (G ⋙ F) q).hom ≫
    HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
    edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
    F.map (isoRD I G q).inv

private lemma edge2App_eq_of_resolution (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (q : ℕ) {X : A}
    (I : InjectiveResolution X) :
    edge2App G F q X =
      (isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
        edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
        F.map (isoRD I G q).inv := by
  let I₀ := injectiveResolution X
  let φ : I₀.cocomplex ⟶ I.cocomplex := InjectiveResolution.desc (𝟙 X) I I₀
  have hcomm : I₀.ι.f 0 ≫ φ.f 0 = 𝟙 X ≫ I.ι.f 0 := desc_f_zero (𝟙 X) I I₀
  have hFG := isoRD_hom_naturality (𝟙 X) I₀ I φ hcomm (G ⋙ F) q
  have hG := isoRD_inv_naturality (𝟙 X) I₀ I φ hcomm G q
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hFG
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hG
  have hcomp := compComplexIso_naturality G F φ
  dsimp only [edge2App]
  calc
    (isoRD I₀ (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I₀.cocomplex).hom q ≫
        edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₀.cocomplex) q ≫
        F.map (isoRD I₀ G q).inv
        = (isoRD I₀ (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I₀.cocomplex).hom q ≫
            (edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₀.cocomplex) q ≫
              F.map (HomologicalComplex.homologyMap
                ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q)) ≫
            F.map (isoRD I G q).inv := by
          rw [hG, F.map_comp, Category.assoc]
    _ = (isoRD I₀ (G ⋙ F) q).hom ≫
          (HomologicalComplex.homologyMap (compComplexIso G F I₀.cocomplex).hom q ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
                ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) q) ≫
          edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F.map (isoRD I G q).inv := by
          rw [← edge2Complex_naturality, Category.assoc, Category.assoc]
    _ = ((isoRD I₀ (G ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap
            (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q) ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
          edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F.map (isoRD I G q).inv := by
          rw [← HomologicalComplex.homologyMap_comp, ← hcomp,
            HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc]
    _ = (isoRD I (G ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
          edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F.map (isoRD I G q).inv := by
          rw [← hFG]

private noncomputable def edge2NatTrans (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (q : ℕ) :
    (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F where
  app X := edge2App G F q X
  naturality X Y f := by
    let I := injectiveResolution X
    let J := injectiveResolution Y
    let φ : I.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc f J I
    have hcomm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := desc_f_zero f J I
    have hFG := isoRD_hom_naturality f I J φ hcomm (G ⋙ F) q
    have hG := isoRD_inv_naturality f I J φ hcomm G q
    have hcomp := compComplexIso_naturality G F φ
    dsimp only [Functor.comp_map, edge2App]
    calc
      ((G ⋙ F).rightDerived q).map f ≫
          (isoRD J (G ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F J.cocomplex).hom q ≫
          edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) q ≫
          F.map (isoRD J G q).inv
          = (isoRD I (G ⋙ F) q).hom ≫
              (HomologicalComplex.homologyMap
                (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q ≫
              HomologicalComplex.homologyMap (compComplexIso G F J.cocomplex).hom q) ≫
              edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) q ≫
              F.map (isoRD J G q).inv := by
            rw [← Category.assoc, hFG]
            simp only [Category.assoc]
      _ = (isoRD I (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            (HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
                ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) q ≫
              edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) q) ≫
            F.map (isoRD J G q).inv := by
            rw [← HomologicalComplex.homologyMap_comp, hcomp,
              HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc]
      _ = (isoRD I (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
            F.map (HomologicalComplex.homologyMap
              ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q ≫
              (isoRD J G q).inv) := by
            rw [edge2Complex_naturality, Category.assoc, F.map_comp]
      _ = ((isoRD I (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
            F.map (isoRD I G q).inv) ≫
            F.map ((G.rightDerived q).map f) := by
            rw [← hG, F.map_comp]
            simp only [Category.assoc]

private lemma edge2NatTrans_spec (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (q : ℕ) :
    IsRightDerivedEdge2 G F q (edge2NatTrans G F q) := by
  intro X I
  dsimp only [edge2NatTrans]
  rw [edge2App_eq_of_resolution G F q I]
  have hinv_hom :
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
        (isoRD I (G ⋙ F) q).inv ≫
        (isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q = 𝟙 _ := by
    rw [Iso.inv_hom_id_assoc, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id]
  let S := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q
  change (F.mapShortComplex.obj S).liftCycles (F.map S.iCycles) (map_iCycles_comp_g F S) ≫
      (F.mapShortComplex.obj S).homologyπ ≫
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
      (isoRD I (G ⋙ F) q).inv ≫
      ((isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
        edge2ShortComplex F S ≫
        F.map (isoRD I G q).inv) ≫
      F.map (isoRD I G q).hom =
    F.map S.homologyπ
  rw [← cyclesPreservesIso_hom_eq]
  have h1 :
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
        (isoRD I (G ⋙ F) q).inv ≫
        ((isoRD I (G ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
          edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F.map (isoRD I G q).inv) ≫
        F.map (isoRD I G q).hom =
      edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q := by
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
      Iso.inv_hom_id, HomologicalComplex.homologyMap_id, Category.id_comp,
      ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
  erw [h1]
  exact cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex F S

private lemma edge2_unique (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (q : ℕ)
    {e₂ e₂' : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F}
    (h : IsRightDerivedEdge2 G F q e₂) (h' : IsRightDerivedEdge2 G F q e₂') :
    e₂ = e₂' := by
  ext X
  let I := injectiveResolution X
  let S := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q
  have eq1 := h X I
  have eq2 := h' X I
  have hcomb :
      (cyclesPreservesIso F S).hom ≫
        (F.mapShortComplex.obj S).homologyπ ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
        (isoRD I (G ⋙ F) q).inv ≫
        e₂.app X ≫ F.map (isoRD I G q).hom =
      (cyclesPreservesIso F S).hom ≫
        (F.mapShortComplex.obj S).homologyπ ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
        (isoRD I (G ⋙ F) q).inv ≫
        e₂'.app X ≫ F.map (isoRD I G q).hom := by
    rw [cyclesPreservesIso_hom_eq]
    exact eq1.trans eq2.symm
  have h1 := (cancel_epi (cyclesPreservesIso F S).hom).mp hcomb
  have h2 := (cancel_epi (F.mapShortComplex.obj S).homologyπ).mp h1
  have h3 := (cancel_epi (HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q)).mp h2
  have h4 := (cancel_epi (isoRD I (G ⋙ F) q).inv).mp h3
  exact (cancel_mono (F.map (isoRD I G q).hom)).mp h4

private lemma edge2_zero (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (e₂ : (G ⋙ F).rightDerived 0 ⟶ G.rightDerived 0 ⋙ F)
    (he₂ : IsRightDerivedEdge2 G F 0 e₂) :
    letI : PreservesFiniteLimits (G ⋙ F) := comp_preservesFiniteLimits G F
    e₂ ≫ Functor.whiskerRight G.rightDerivedZeroIsoSelf.hom F =
      (G ⋙ F).rightDerivedZeroIsoSelf.hom := by
  let _ : PreservesFiniteLimits (G ⋙ F) := comp_preservesFiniteLimits G F
  have heq : e₂ = edge2NatTrans G F 0 := edge2_unique G F 0 he₂ (edge2NatTrans_spec G F 0)
  subst heq
  rw [← cancel_epi (G ⋙ F).rightDerivedZeroIsoSelf.inv, Iso.inv_hom_id]
  ext X
  dsimp [Functor.whiskerRight]
  have h1 : (G ⋙ F).rightDerivedZeroIsoSelf.inv.app X = (G ⋙ F).toRightDerivedZero.app X := rfl
  rw [← cancel_mono (F.map (G.rightDerivedZeroIsoSelf.inv.app X)), Category.assoc, Category.assoc,
    ← F.map_comp, Iso.hom_inv_id_app, F.map_id, Category.comp_id, Category.id_comp, h1]
  have hGinv : G.rightDerivedZeroIsoSelf.inv.app X = G.toRightDerivedZero.app X := rfl
  rw [hGinv]
  let I := injectiveResolution X
  rw [I.toRightDerivedZero_eq (G ⋙ F), I.toRightDerivedZero_eq G]
  dsimp only [edge2NatTrans]
  rw [edge2App_eq_of_resolution G F 0 I]
  let S := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc 0
  let SFG := (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc 0
  let φ0 : SFG ⟶ F.mapShortComplex.obj S :=
    (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℕ) 0).map
      (compComplexIso G F I.cocomplex).hom
  let tFG : (G ⋙ F).obj X ⟶ SFG.cycles := I.toRightDerivedZero' (G ⋙ F)
  let tG : G.obj X ⟶ S.cycles := I.toRightDerivedZero' G
  have hcyc : tFG ≫ ShortComplex.cyclesMap φ0 = F.map tG ≫ (cyclesPreservesIso F S).hom := by
    apply ShortComplex.cycles_ext
    rw [Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc]
    have hA : tFG ≫ SFG.iCycles = (G ⋙ F).map (I.ι.f 0) :=
      I.toRightDerivedZero'_comp_iCycles (G ⋙ F)
    have hB : tG ≫ S.iCycles = G.map (I.ι.f 0) :=
      I.toRightDerivedZero'_comp_iCycles G
    rw [hA, Category.assoc, cyclesPreservesIso_hom_iCycles]
    change (G ⋙ F).map (I.ι.f 0) ≫ 𝟙 _ = F.map tG ≫ F.map S.iCycles
    rw [Category.comp_id, ← F.map_comp, hB]
    rfl
  let eFG0 : ((G ⋙ F).rightDerived 0).obj X ≅ SFG.homology := isoRD I (G ⋙ F) 0
  let eG0 : (G.rightDerived 0).obj X ≅ S.homology := isoRD I G 0
  change (tFG ≫ SFG.homologyπ ≫ eFG0.inv) ≫
      (eFG0.hom ≫ ShortComplex.homologyMap φ0 ≫
        edge2ShortComplex F S ≫ F.map eG0.inv) =
    F.map (tG ≫ S.homologyπ ≫ eG0.inv)
  calc
    (tFG ≫ SFG.homologyπ ≫ eFG0.inv) ≫
        (eFG0.hom ≫ ShortComplex.homologyMap φ0 ≫
          edge2ShortComplex F S ≫ F.map eG0.inv)
        = tFG ≫ SFG.homologyπ ≫ (eFG0.inv ≫ eFG0.hom) ≫
            ShortComplex.homologyMap φ0 ≫ edge2ShortComplex F S ≫ F.map eG0.inv := by
          simp only [Category.assoc]
    _ = tFG ≫ (SFG.homologyπ ≫ ShortComplex.homologyMap φ0) ≫
          edge2ShortComplex F S ≫ F.map eG0.inv := by
          rw [eFG0.inv_hom_id, Category.id_comp, Category.assoc]
    _ = (tFG ≫ ShortComplex.cyclesMap φ0) ≫ (F.mapShortComplex.obj S).homologyπ ≫
          edge2ShortComplex F S ≫ F.map eG0.inv := by
          rw [ShortComplex.homologyπ_naturality, Category.assoc, Category.assoc]
    _ = F.map tG ≫ ((cyclesPreservesIso F S).hom ≫ (F.mapShortComplex.obj S).homologyπ ≫
          edge2ShortComplex F S) ≫ F.map eG0.inv := by
          rw [hcyc]; simp only [Category.assoc]
    _ = F.map (tG ≫ S.homologyπ ≫ eG0.inv) := by
          rw [cyclesPreservesIso_hom_comp_homologyπ_comp_edge2ShortComplex]
          simp only [F.map_comp]

private lemma edge2_nat_F (G : A ⥤ B) [G.Additive]
    {F F' : B ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [F'.Additive] [PreservesFiniteLimits F']
    (α : F ⟶ F') (q : ℕ)
    (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F)
    (e₂' : (G ⋙ F').rightDerived q ⟶ G.rightDerived q ⋙ F')
    (he₂ : IsRightDerivedEdge2 G F q e₂) (he₂' : IsRightDerivedEdge2 G F' q e₂') :
    e₂ ≫ Functor.whiskerLeft (G.rightDerived q) α =
      NatTrans.rightDerived (Functor.whiskerLeft G α) q ≫ e₂' := by
  have h1 := edge2_unique G F q he₂ (edge2NatTrans_spec G F q)
  have h2 := edge2_unique G F' q he₂' (edge2NatTrans_spec G F' q)
  subst h1 h2
  ext X
  let I := injectiveResolution X
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, edge2NatTrans]
  rw [edge2App_eq_of_resolution G F q I, edge2App_eq_of_resolution G F' q I,
    natTrans_rightDerived_app (Functor.whiskerLeft G α) I q]
  have hcomp := compComplexIso_whiskerLeft G α I.cocomplex
  calc
    ((isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
        edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
        F.map (isoRD I G q).inv) ≫ α.app ((G.rightDerived q).obj X)
        = (isoRD I (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            (edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
              α.app (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology q)) ≫
            F'.map (isoRD I G q).inv := by
          simp only [Category.assoc]
          rw [α.naturality (isoRD I G q).inv]
    _ = (isoRD I (G ⋙ F) q).hom ≫
          (HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            HomologicalComplex.homologyMap
              ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
                ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) q) ≫
          edge2Complex F' ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F'.map (isoRD I G q).inv := by
          rw [edge2Complex_natTrans, Category.assoc, Category.assoc]
    _ = ((isoRD I (G ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (Functor.whiskerLeft G α) (ComplexShape.up ℕ)).app
              I.cocomplex) q ≫
          (isoRD I (G ⋙ F') q).inv) ≫
          ((isoRD I (G ⋙ F') q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F' I.cocomplex).hom q ≫
            edge2Complex F' ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
            F'.map (isoRD I G q).inv) := by
          rw [← HomologicalComplex.homologyMap_comp, ← hcomp,
            HomologicalComplex.homologyMap_comp]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma edge2_nat_G {G G' : A ⥤ B} [G.Additive] [G'.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (β : G ⟶ G') (q : ℕ)
    (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F)
    (e₂' : (G' ⋙ F).rightDerived q ⟶ G'.rightDerived q ⋙ F)
    (he₂ : IsRightDerivedEdge2 G F q e₂) (he₂' : IsRightDerivedEdge2 G' F q e₂') :
    e₂ ≫ Functor.whiskerRight (NatTrans.rightDerived β q) F =
      NatTrans.rightDerived (Functor.whiskerRight β F) q ≫ e₂' := by
  have h1 := edge2_unique G F q he₂ (edge2NatTrans_spec G F q)
  have h2 := edge2_unique G' F q he₂' (edge2NatTrans_spec G' F q)
  subst h1 h2
  ext X
  let I := injectiveResolution X
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, edge2NatTrans]
  rw [edge2App_eq_of_resolution G F q I, edge2App_eq_of_resolution G' F q I,
    natTrans_rightDerived_app (Functor.whiskerRight β F) I q,
    natTrans_rightDerived_app β I q]
  have hcomp := compComplexIso_whiskerRight β F I.cocomplex
  calc
    ((isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
        edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
        F.map (isoRD I G q).inv) ≫
        F.map ((isoRD I G q).hom ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex) q ≫
          (isoRD I G' q).inv)
        = (isoRD I (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            (edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
              F.map (HomologicalComplex.homologyMap
                ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex) q)) ≫
            F.map (isoRD I G' q).inv := by
          simp only [F.map_comp, Category.assoc]
          rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
    _ = (isoRD I (G ⋙ F) q).hom ≫
          (HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
                ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex)) q) ≫
          edge2Complex F ((G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F.map (isoRD I G' q).inv := by
          rw [← edge2Complex_naturality, Category.assoc, Category.assoc]
    _ = ((isoRD I (G ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (Functor.whiskerRight β F) (ComplexShape.up ℕ)).app
              I.cocomplex) q ≫
          (isoRD I (G' ⋙ F) q).inv) ≫
          ((isoRD I (G' ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G' F I.cocomplex).hom q ≫
            edge2Complex F ((G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
            F.map (isoRD I G' q).inv) := by
          rw [← HomologicalComplex.homologyMap_comp, ← hcomp,
            HomologicalComplex.homologyMap_comp]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma leray_square {A' : Type u} [Category.{v} A'] [Abelian A'] [EnoughInjectives A']
    (U : A' ⥤ A) [U.Additive]
    (G' : A' ⥤ B) [G'.Additive] (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (β : G' ⟶ U ⋙ G) (q : ℕ)
    (e₂' : (G' ⋙ F).rightDerived q ⟶ G'.rightDerived q ⋙ F)
    (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F)
    (he₂' : IsRightDerivedEdge2 G' F q e₂') (he₂ : IsRightDerivedEdge2 G F q e₂)
    (X' : A') (I' : InjectiveResolution X') (I : InjectiveResolution (U.obj X'))
    (u : (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex ⟶ I.cocomplex) :
    let ψ := baseChangeComplexMap U G' G β u
    let βFG : ((G' ⋙ F).rightDerived q).obj X' ⟶ ((G ⋙ F).rightDerived q).obj (U.obj X') :=
      (I'.isoRightDerivedObj (G' ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
        (I.isoRightDerivedObj (G ⋙ F) q).inv
    let βG : (G'.rightDerived q).obj X' ⟶ (G.rightDerived q).obj (U.obj X') :=
      (I'.isoRightDerivedObj G' q).hom ≫
        HomologicalComplex.homologyMap ψ q ≫
        (I.isoRightDerivedObj G q).inv
    βFG ≫ e₂.app (U.obj X') = e₂'.app X' ≫ F.map βG := by
  have h1 := edge2_unique G' F q he₂' (edge2NatTrans_spec G' F q)
  have h2 := edge2_unique G F q he₂ (edge2NatTrans_spec G F q)
  subst h1 h2
  intro ψ βFG βG
  dsimp only [βFG, βG, edge2NatTrans]
  rw [edge2App_eq_of_resolution G' F q I', edge2App_eq_of_resolution G F q I]
  have hinv_hom :
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
        (isoRD I (G ⋙ F) q).inv ≫
        (isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q = 𝟙 _ := by
    rw [Iso.inv_hom_id_assoc, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id]
  change ((isoRD I' (G' ⋙ F) q).hom ≫
      HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
      (isoRD I (G ⋙ F) q).inv) ≫
      ((isoRD I (G ⋙ F) q).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q ≫
        edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
        F.map (isoRD I G q).inv) =
    ((isoRD I' (G' ⋙ F) q).hom ≫
      HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
      edge2Complex F ((G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex) q ≫
      F.map (isoRD I' G' q).inv) ≫
      F.map ((isoRD I' G' q).hom ≫
        HomologicalComplex.homologyMap ψ q ≫
        (isoRD I G q).inv)
  calc
    _ = (isoRD I' (G' ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
          (HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
            (isoRD I (G ⋙ F) q).inv ≫ (isoRD I (G ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom q) ≫
          edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q ≫
          F.map (isoRD I G q).inv := by
          simp only [Category.assoc]
    _ = (isoRD I' (G' ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
            edge2Complex F ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) q) ≫
          F.map (isoRD I G q).inv := by
          rw [hinv_hom, Category.id_comp, Category.assoc]
    _ = (isoRD I' (G' ⋙ F) q).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
          edge2Complex F ((G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex) q ≫
          F.map (HomologicalComplex.homologyMap ψ q) ≫
          F.map (isoRD I G q).inv := by
          rw [edge2Complex_naturality, Category.assoc]
    _ = _ := by
          simp only [F.map_comp, Category.assoc]
          rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

end Edge2



/-! ### Section 2: Comparison Theorem & Pushout Injective Resolution of Complexes (Part 1a) -/

section ComparisonAndPushout

variable {B : Type u} [Category.{v} B] [Abelian B]

/-! #### 2.1 Comparison theorem for lifting from an `InjectiveResolution` to any injective complex -/

private noncomputable def liftToInjFZero {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) [Injective (K.X 0)] (φ : Y ⟶ K.X 0) :
    J.cocomplex.X 0 ⟶ K.X 0 :=
  @Injective.factorThru B _ _ _ _ _ (φ : ((CochainComplex.single₀ B).obj Y).X 0 ⟶ K.X 0)
    (J.ι.f 0) (Limits.mono_of_isLimit_fork J.isLimitKernelFork)

private lemma liftToInjFZero_comm {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) [Injective (K.X 0)] (φ : Y ⟶ K.X 0) :
    J.ι.f 0 ≫ liftToInjFZero J K φ = φ :=
  @Injective.comp_factorThru B _ _ _ _ _ (φ : ((CochainComplex.single₀ B).obj Y).X 0 ⟶ K.X 0)
    (J.ι.f 0) (Limits.mono_of_isLimit_fork J.isLimitKernelFork)

private noncomputable def liftToInjFOne {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) [Injective (K.X 0)] [Injective (K.X 1)]
    (φ : Y ⟶ K.X 0) (hφ : φ ≫ K.d 0 1 = 0) :
    J.cocomplex.X 1 ⟶ K.X 1 :=
  J.exact₀.descToInjective (liftToInjFZero J K φ ≫ K.d 0 1)
    (by dsimp only; rw [← Category.assoc, liftToInjFZero_comm]; exact hφ)

private lemma liftToInjFOne_comm {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) [Injective (K.X 0)] [Injective (K.X 1)]
    (φ : Y ⟶ K.X 0) (hφ : φ ≫ K.d 0 1 = 0) :
    J.cocomplex.d 0 1 ≫ liftToInjFOne J K φ hφ = liftToInjFZero J K φ ≫ K.d 0 1 :=
  J.exact₀.comp_descToInjective _ _

private noncomputable def liftToInjFSucc {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n)) (n : ℕ)
    (g : J.cocomplex.X n ⟶ K.X n) (g' : J.cocomplex.X (n + 1) ⟶ K.X (n + 1))
    (w : J.cocomplex.d n (n + 1) ≫ g' = g ≫ K.d n (n + 1)) :
    Σ' g'' : J.cocomplex.X (n + 2) ⟶ K.X (n + 2),
      J.cocomplex.d (n + 1) (n + 2) ≫ g'' = g' ≫ K.d (n + 1) (n + 2) :=
  letI : Injective (K.X (n + 2)) := hK (n + 2)
  ⟨(J.exact_succ n).descToInjective (g' ≫ K.d (n + 1) (n + 2))
      (by rw [← Category.assoc, w, Category.assoc, K.d_comp_d, comp_zero]),
    (J.exact_succ n).comp_descToInjective _ _⟩

private noncomputable def liftToInjComplex {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n))
    (φ : Y ⟶ K.X 0) (hφ : φ ≫ K.d 0 1 = 0) :
    J.cocomplex ⟶ K :=
  letI : Injective (K.X 0) := hK 0
  letI : Injective (K.X 1) := hK 1
  CochainComplex.mkHom _ _ (liftToInjFZero J K φ) (liftToInjFOne J K φ hφ)
    (liftToInjFOne_comm J K φ hφ).symm
    fun n ⟨g, g', w⟩ =>
      ⟨(liftToInjFSucc J K hK n g g' w.symm).1,
        (liftToInjFSucc J K hK n g g' w.symm).2.symm⟩

private lemma liftToInjComplex_f_zero {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n))
    (φ : Y ⟶ K.X 0) (hφ : φ ≫ K.d 0 1 = 0) :
    J.ι.f 0 ≫ (liftToInjComplex J K hK φ hφ).f 0 = φ := by
  have : Injective (K.X 0) := hK 0
  have : Injective (K.X 1) := hK 1
  exact liftToInjFZero_comm J K φ

private noncomputable def liftToInjHomotopyZero {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n))
    (f : J.cocomplex ⟶ K) (hf : J.ι.f 0 ≫ f.f 0 = 0) :
    Homotopy f 0 :=
  letI : ∀ n, Injective (K.X n) := hK
  let s0 : J.cocomplex.X 1 ⟶ K.X 0 := J.exact₀.descToInjective (f.f 0) hf
  have hs0 : J.cocomplex.d 0 1 ≫ s0 = f.f 0 := J.exact₀.comp_descToInjective _ _
  let s1 : J.cocomplex.X 2 ⟶ K.X 1 :=
    (J.exact_succ 0).descToInjective (f.f 1 - s0 ≫ K.d 0 1)
      (by rw [Preadditive.comp_sub, ← Category.assoc, hs0, f.comm, sub_self])
  have hs1 : J.cocomplex.d 1 2 ≫ s1 = f.f 1 - s0 ≫ K.d 0 1 :=
    (J.exact_succ 0).comp_descToInjective _ _
  Homotopy.mkCoinductive _ s0 (by simp [hs0]) s1 (by simp [hs1])
    fun n ⟨g, g', w⟩ =>
      ⟨(J.exact_succ (n + 1)).descToInjective (f.f (n + 2) - g' ≫ K.d (n + 1) (n + 2))
        (by
          rw [Preadditive.comp_sub, ← f.comm, w, Preadditive.add_comp,
            Category.assoc, Category.assoc, K.d_comp_d, comp_zero, zero_add, sub_self]),
        by
          have h := (J.exact_succ (n + 1)).comp_descToInjective
            (f.f (n + 2) - g' ≫ K.d (n + 1) (n + 2))
            (by
              rw [Preadditive.comp_sub, ← f.comm, w, Preadditive.add_comp,
                Category.assoc, Category.assoc, K.d_comp_d, comp_zero, zero_add, sub_self])
          rw [h, add_sub_cancel]⟩

private noncomputable def liftToInjHomotopy {Y : B} (J : InjectiveResolution Y)
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n))
    {f g : J.cocomplex ⟶ K} (hfg : J.ι.f 0 ≫ f.f 0 = J.ι.f 0 ≫ g.f 0) :
    Homotopy f g :=
  Homotopy.equivSubZero.symm
    (liftToInjHomotopyZero J K hK (f - g)
      (by change J.ι.f 0 ≫ (f.f 0 - g.f 0) = 0; rw [Preadditive.comp_sub, hfg, sub_self]))

/-! #### 2.2 Abelian pushout lemmas for injective resolution of a complex -/

private lemma mono_cokernel_map_of_mono {X P Y : B} (u : X ⟶ P) (j : P ⟶ Y) [Mono j] :
    Mono (cokernel.desc u (j ≫ cokernel.π (u ≫ j))
      (by rw [← Category.assoc, cokernel.condition])) := by
  refine Preadditive.mono_of_cancel_zero _ fun {R} r hr => ?_
  let pb := pullback r (cokernel.π u)
  let fst : pb ⟶ R := pullback.fst r (cokernel.π u)
  let snd : pb ⟶ P := pullback.snd r (cokernel.π u)
  have hsq : fst ≫ r = snd ≫ cokernel.π u := pullback.condition
  have hzero : snd ≫ j ≫ cokernel.π (u ≫ j) = 0 := by
    calc
      snd ≫ j ≫ cokernel.π (u ≫ j)
          = snd ≫ cokernel.π u ≫ cokernel.desc u (j ≫ cokernel.π (u ≫ j))
              (by rw [← Category.assoc, cokernel.condition]) := by
            rw [cokernel.π_desc]
      _ = fst ≫ r ≫ cokernel.desc u (j ≫ cokernel.π (u ≫ j))
              (by rw [← Category.assoc, cokernel.condition]) := by
            rw [← Category.assoc, ← hsq, Category.assoc]
      _ = 0 := by rw [hr, comp_zero]
  let i : Abelian.image u ⟶ P := Abelian.image.ι u
  have hepi : Epi (Abelian.factorThruImage u) := inferInstance
  have hfac : Abelian.factorThruImage u ≫ i = u := Abelian.image.fac u
  have hzero_i : snd ≫ j ≫ cokernel.π (i ≫ j) = 0 := by
    have hdesc : cokernel.π (u ≫ j) ≫
        cokernel.desc (u ≫ j) (cokernel.π (i ≫ j))
          (by calc (u ≫ j) ≫ cokernel.π (i ≫ j) = Abelian.factorThruImage u ≫ (i ≫ j) ≫ cokernel.π (i ≫ j) := by rw [← Category.assoc, ← Category.assoc, hfac]
                _ = 0 := by rw [cokernel.condition, comp_zero]) =
        cokernel.π (i ≫ j) := cokernel.π_desc _ _ _
    rw [← hdesc, ← Category.assoc, ← Category.assoc]
    rw [Category.assoc snd j, hzero, zero_comp]
  have hker := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (i ≫ j))
  obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hker (snd ≫ j) (by simpa [Category.assoc] using hzero_i)
  have hsnd : snd = t ≫ i := (cancel_mono j).mp (by simpa [Category.assoc] using ht.symm)
  have hfr : fst ≫ r = 0 := by
    rw [hsq, hsnd, Category.assoc]
    have hiπ : i ≫ cokernel.π u = 0 := by
      rw [← cancel_epi (Abelian.factorThruImage u), ← Category.assoc, hfac,
        cokernel.condition, comp_zero]
    rw [hiπ, comp_zero]
  exact (cancel_epi fst).mp (by simpa using hfr)

private lemma pushout_kernel_factor {QK QI X Y : B} (m : QK ⟶ QI) [Mono m]
    (δ : QK ⟶ X) (j : pushout m δ ⟶ Y) [Mono j]
    {W : B} (κ : W ⟶ QI) (hκ : κ ≫ pushout.inl m δ ≫ j = 0) :
    ∃ t : W ⟶ QK, t ≫ m = κ ∧ t ≫ δ = 0 := by
  have hκ' : κ ≫ pushout.inl m δ = 0 := (cancel_mono j).mp (by simpa [Category.assoc] using hκ)
  let u : W ⟶ QI ⊞ X := biprod.lift κ 0
  have hu : u ≫ Abelian.BiproductToPushoutIsCokernel.biproductToPushout m δ = 0 := by
    simpa [u] using hκ'
  have hker := Abelian.monoIsKernelOfCokernel _
    (Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout m δ)
  obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hker u hu
  change t ≫ biprod.lift m (-δ) = u at ht
  refine ⟨t, ?_, ?_⟩
  · calc
      t ≫ m = t ≫ biprod.lift m (-δ) ≫ biprod.fst := by rw [biprod.lift_fst]
      _ = u ≫ biprod.fst := by rw [← Category.assoc, ht]
      _ = κ := biprod.lift_fst _ _
  · have hneg : t ≫ (-δ) = 0 := calc
      t ≫ (-δ) = t ≫ biprod.lift m (-δ) ≫ biprod.snd := by rw [biprod.lift_snd]
      _ = u ≫ biprod.snd := by rw [← Category.assoc, ht]
      _ = 0 := biprod.lift_snd _ _
    simpa using hneg

private lemma pushout_cokernel_mono {QK QI X Y : B} (m : QK ⟶ QI) [Mono m]
    (δ : QK ⟶ X) (j : pushout m δ ⟶ Y) [Mono j] :
    Mono (cokernel.desc δ (pushout.inr m δ ≫ j ≫ cokernel.π (pushout.inl m δ ≫ j))
      (by rw [← Category.assoc, ← pushout.condition, Category.assoc,
        ← Category.assoc (pushout.inl m δ), cokernel.condition, comp_zero])) := by
  let e : cokernel δ ≅ cokernel (pushout.inl m δ) :=
    { hom := cokernel.desc δ (pushout.inr m δ ≫ cokernel.π (pushout.inl m δ))
        (by rw [← Category.assoc, ← pushout.condition, Category.assoc, cokernel.condition, comp_zero])
      inv := cokernel.desc (pushout.inl m δ)
        (pushout.desc 0 (cokernel.π δ) (by simp))
        (by rw [pushout.inl_desc])
      hom_inv_id := by
        apply coequalizer.hom_ext
        rw [Category.comp_id, ← Category.assoc, cokernel.π_desc, Category.assoc,
          cokernel.π_desc, pushout.inr_desc]
      inv_hom_id := by
        apply coequalizer.hom_ext
        rw [Category.comp_id, ← Category.assoc, cokernel.π_desc]
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, zero_comp, cokernel.condition]
        · rw [pushout.inr_desc_assoc, cokernel.π_desc] }
  let c : cokernel (pushout.inl m δ) ⟶ cokernel (pushout.inl m δ ≫ j) :=
    cokernel.desc (pushout.inl m δ) (j ≫ cokernel.π (pushout.inl m δ ≫ j))
      (by rw [← Category.assoc, cokernel.condition])
  have hc : Mono c := mono_cokernel_map_of_mono (pushout.inl m δ) j
  have he : Mono e.hom := Preadditive.mono_of_cancel_zero _ fun r hr => by
    rw [← Category.comp_id r, ← e.hom_inv_id, ← Category.assoc, hr, zero_comp]
  have hfac : cokernel.desc δ (pushout.inr m δ ≫ j ≫ cokernel.π (pushout.inl m δ ≫ j))
      (by rw [← Category.assoc, ← pushout.condition, Category.assoc,
        ← Category.assoc (pushout.inl m δ), cokernel.condition, comp_zero]) = e.hom ≫ c := by
    apply coequalizer.hom_ext
    simp only [e, c, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
  rw [hfac]
  exact mono_comp e.hom c

/-! #### 2.3 Inductive pushout construction of an injective resolution `q : K ⟶ I` -/

private structure InjStep (K : CochainComplex B ℕ) (n : ℕ) where
  I : B
  [inj : Injective I]
  q : K.X n ⟶ I
  [mono_q : Mono q]
  QK : B
  QI : B
  πK : K.X n ⟶ QK
  [epi_πK : Epi πK]
  πI : I ⟶ QI
  [epi_πI : Epi πI]
  m : QK ⟶ QI
  [mono_m : Mono m]
  hπ : q ≫ πI = πK ≫ m
  δ : QK ⟶ K.X (n + 1)
  hδ : πK ≫ δ = K.d n (n + 1)



variable [EnoughInjectives B]

private noncomputable def injStepZero (K : CochainComplex B ℕ) : InjStep K 0 where
  I := Injective.under (K.X 0)
  q := Injective.ι (K.X 0)
  QK := K.X 0
  QI := Injective.under (K.X 0)
  πK := 𝟙 (K.X 0)
  πI := 𝟙 (Injective.under (K.X 0))
  m := Injective.ι (K.X 0)
  hπ := by simp
  δ := K.d 0 1
  hδ := by simp

private noncomputable def injStepNext {K : CochainComplex B ℕ} {n : ℕ} (s : InjStep K n) :
    InjStep K (n + 1) :=
  letI := s.mono_m; letI := s.epi_πK; letI := s.epi_πI
  let P := pushout s.m s.δ
  let I' := Injective.under P
  let j : P ⟶ I' := Injective.ι P
  let dI : s.I ⟶ I' := s.πI ≫ pushout.inl s.m s.δ ≫ j
  let q' : K.X (n + 1) ⟶ I' := pushout.inr s.m s.δ ≫ j
  have hcomm : s.q ≫ dI = K.d n (n + 1) ≫ q' := by
    calc
      s.q ≫ dI = (s.q ≫ s.πI) ≫ pushout.inl s.m s.δ ≫ j := by simp only [dI, Category.assoc]
      _ = s.πK ≫ (s.m ≫ pushout.inl s.m s.δ) ≫ j := by rw [s.hπ]; simp only [Category.assoc]
      _ = s.πK ≫ (s.δ ≫ pushout.inr s.m s.δ) ≫ j := by rw [pushout.condition]
      _ = K.d n (n + 1) ≫ q' := by simp only [q', ← Category.assoc, s.hδ]
  let m' : cokernel (K.d n (n + 1)) ⟶ cokernel dI :=
    cokernel.desc (K.d n (n + 1)) (q' ≫ cokernel.π dI)
      (by rw [← Category.assoc, ← hcomm, Category.assoc, cokernel.condition, comp_zero])
  have hm' : Mono m' := by
    let eK : cokernel (K.d n (n + 1)) ≅ cokernel s.δ :=
      { hom := cokernel.desc (K.d n (n + 1)) (cokernel.π s.δ)
          (by rw [← s.hδ, Category.assoc, cokernel.condition, comp_zero])
        inv := cokernel.desc s.δ (cokernel.π (K.d n (n + 1)))
          (by rw [← cancel_epi s.πK, ← Category.assoc, s.hδ, cokernel.condition, comp_zero])
        hom_inv_id := by apply coequalizer.hom_ext; simp
        inv_hom_id := by apply coequalizer.hom_ext; simp }
    let eI : cokernel (pushout.inl s.m s.δ ≫ j) ≅ cokernel dI :=
      { hom := cokernel.desc (pushout.inl s.m s.δ ≫ j) (cokernel.π dI)
          (by rw [← cancel_epi s.πI, ← Category.assoc, comp_zero]; exact cokernel.condition dI)
        inv := cokernel.desc dI (cokernel.π (pushout.inl s.m s.δ ≫ j))
          (by dsimp only [dI]; rw [Category.assoc, cokernel.condition, comp_zero])
        hom_inv_id := by apply coequalizer.hom_ext; simp
        inv_hom_id := by apply coequalizer.hom_ext; simp }
    let mid := cokernel.desc s.δ (pushout.inr s.m s.δ ≫ j ≫ cokernel.π (pushout.inl s.m s.δ ≫ j))
      (by rw [← Category.assoc, ← pushout.condition, Category.assoc,
        ← Category.assoc (pushout.inl s.m s.δ), cokernel.condition, comp_zero])
    have hfac : m' = eK.hom ≫ mid ≫ eI.hom := by
      apply coequalizer.hom_ext
      simp only [m', eK, eI, mid, q', cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
    rw [hfac]
    have h1 : Mono mid := pushout_cokernel_mono s.m s.δ j
    have heK : Mono eK.hom := Preadditive.mono_of_cancel_zero _ fun r hr => by
      rw [← Category.comp_id r, ← eK.hom_inv_id, ← Category.assoc, hr, zero_comp]
    have heI : Mono eI.hom := Preadditive.mono_of_cancel_zero _ fun r hr => by
      rw [← Category.comp_id r, ← eI.hom_inv_id, ← Category.assoc, hr, zero_comp]
    have h2 : Mono (mid ≫ eI.hom) := mono_comp mid eI.hom
    exact mono_comp eK.hom (mid ≫ eI.hom)
  { I := I'
    q := q'
    mono_q := mono_comp (pushout.inr s.m s.δ) j
    QK := cokernel (K.d n (n + 1))
    QI := cokernel dI
    πK := cokernel.π (K.d n (n + 1))
    πI := cokernel.π dI
    m := m'
    mono_m := hm'
    hπ := by simp [m']
    δ := cokernel.desc (K.d n (n + 1)) (K.d (n + 1) (n + 2)) (K.d_comp_d n (n + 1) (n + 2))
    hδ := by simp }

private noncomputable def injStep (K : CochainComplex B ℕ) : (n : ℕ) → InjStep K n
  | 0 => injStepZero K
  | n + 1 => injStepNext (injStep K n)

private noncomputable def injStepD (K : CochainComplex B ℕ) (n : ℕ) :
    (injStep K n).I ⟶ (injStep K (n + 1)).I :=
  (injStep K n).πI ≫ pushout.inl (injStep K n).m (injStep K n).δ ≫
    Injective.ι (pushout (injStep K n).m (injStep K n).δ)

private lemma injStepD_comp_d (K : CochainComplex B ℕ) (n : ℕ) :
    injStepD K n ≫ injStepD K (n + 1) = 0 := by
  let f : cokernel (injStepD K n) ⟶ (injStep K (n + 2)).I :=
    pushout.inl (injStep K (n + 1)).m (injStep K (n + 1)).δ ≫
      Injective.ι (pushout (injStep K (n + 1)).m (injStep K (n + 1)).δ)
  have h1 : injStepD K (n + 1) = cokernel.π (injStepD K n) ≫ f := rfl
  rw [h1, ← Category.assoc, cokernel.condition, zero_comp]

private lemma injStep_q_comm (K : CochainComplex B ℕ) (n : ℕ) :
    (injStep K n).q ≫ injStepD K n = K.d n (n + 1) ≫ (injStep K (n + 1)).q := by
  dsimp only [injStepD, injStep, injStepNext]
  calc
    (injStep K n).q ≫ (injStep K n).πI ≫ pushout.inl (injStep K n).m (injStep K n).δ ≫
        Injective.ι (pushout (injStep K n).m (injStep K n).δ)
        = (injStep K n).πK ≫ ((injStep K n).m ≫ pushout.inl (injStep K n).m (injStep K n).δ) ≫
            Injective.ι _ := by
          rw [← Category.assoc, (injStep K n).hπ]; simp only [Category.assoc]
    _ = (injStep K n).πK ≫ ((injStep K n).δ ≫ pushout.inr (injStep K n).m (injStep K n).δ) ≫
          Injective.ι _ := by
          rw [pushout.condition]
    _ = K.d n (n + 1) ≫ pushout.inr (injStep K n).m (injStep K n).δ ≫ Injective.ι _ := by
          simp only [← Category.assoc, (injStep K n).hδ]

private noncomputable def injResComplex (K : CochainComplex B ℕ) : CochainComplex B ℕ :=
  CochainComplex.of (fun n => (injStep K n).I) (injStepD K) (injStepD_comp_d K)

private noncomputable def injResComplexHom (K : CochainComplex B ℕ) : K ⟶ injResComplex K where
  f n := (injStep K n).q
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    simpa [injResComplex] using injStep_q_comm K i

private lemma injResComplex_injective (K : CochainComplex B ℕ) (n : ℕ) :
    Injective ((injResComplex K).X n) :=
  (injStep K n).inj

private noncomputable def injStepOpcyclesK (K : CochainComplex B ℕ) :
    (n : ℕ) → ((K.sc' (n - 1) n (n + 1)).opcycles ≅ (injStep K n).QK)
  | 0 =>
    let SK := K.sc' 0 0 1
    have h0 : SK.f ≫ 𝟙 SK.X₂ = 0 := by
      change K.d 0 0 ≫ 𝟙 (K.X 0) = 0
      rw [K.shape 0 0 (by simp), zero_comp]
    { hom := SK.descOpcycles (𝟙 SK.X₂) h0
      inv := SK.pOpcycles
      hom_inv_id := by
        apply (cancel_epi SK.pOpcycles).mp
        erw [← Category.assoc, ShortComplex.p_descOpcycles, Category.id_comp, Category.comp_id]
      inv_hom_id := ShortComplex.p_descOpcycles SK _ _ }
  | m + 1 =>
    let SK := K.sc' m (m + 1) (m + 2)
    { hom := SK.descOpcycles (cokernel.π (K.d m (m + 1))) (cokernel.condition (K.d m (m + 1)))
      inv := cokernel.desc (K.d m (m + 1)) SK.pOpcycles
        (by change SK.f ≫ SK.pOpcycles = 0; simp)
      hom_inv_id := by
        apply (cancel_epi SK.pOpcycles).mp
        erw [Category.comp_id, ← Category.assoc, ShortComplex.p_descOpcycles, cokernel.π_desc]
      inv_hom_id := by
        apply coequalizer.hom_ext
        erw [Category.comp_id, ← Category.assoc, cokernel.π_desc, ShortComplex.p_descOpcycles] }

private lemma injStepOpcyclesK_p (K : CochainComplex B ℕ) (n : ℕ) :
    (K.sc' (n - 1) n (n + 1)).pOpcycles ≫ (injStepOpcyclesK K n).hom = (injStep K n).πK := by
  cases n with
  | zero => exact ShortComplex.p_descOpcycles _ _ _
  | succ m => exact ShortComplex.p_descOpcycles _ _ _

private noncomputable def injStepOpcyclesI (K : CochainComplex B ℕ) :
    (n : ℕ) → (((injResComplex K).sc' (n - 1) n (n + 1)).opcycles ≅ (injStep K n).QI)
  | 0 =>
    let SI := (injResComplex K).sc' 0 0 1
    have h0 : SI.f ≫ 𝟙 SI.X₂ = 0 := by
      change (injResComplex K).d 0 0 ≫ 𝟙 ((injResComplex K).X 0) = 0
      rw [(injResComplex K).shape 0 0 (by simp), zero_comp]
    { hom := SI.descOpcycles (𝟙 SI.X₂) h0
      inv := SI.pOpcycles
      hom_inv_id := by
        apply (cancel_epi SI.pOpcycles).mp
        erw [← Category.assoc, ShortComplex.p_descOpcycles, Category.id_comp, Category.comp_id]
      inv_hom_id := ShortComplex.p_descOpcycles SI _ _ }
  | m + 1 =>
    let SI := (injResComplex K).sc' m (m + 1) (m + 2)
    { hom := SI.descOpcycles (cokernel.π (injStepD K m))
        (by
          have hd : SI.f = injStepD K m :=
            CochainComplex.of_d (fun k => (injStep K k).I) (injStepD K) m
          rw [hd]
          exact cokernel.condition (injStepD K m))
      inv := cokernel.desc (injStepD K m) SI.pOpcycles
        (by
          have hd : SI.f = injStepD K m :=
            CochainComplex.of_d (fun k => (injStep K k).I) (injStepD K) m
          have h0 : SI.f ≫ SI.pOpcycles = 0 := by simp
          rw [hd] at h0
          exact h0)
      hom_inv_id := by
        apply (cancel_epi SI.pOpcycles).mp
        erw [Category.comp_id, ← Category.assoc, ShortComplex.p_descOpcycles, cokernel.π_desc]
      inv_hom_id := by
        apply coequalizer.hom_ext
        erw [Category.comp_id, ← Category.assoc, cokernel.π_desc, ShortComplex.p_descOpcycles]; rfl }

private lemma injStepOpcyclesI_p (K : CochainComplex B ℕ) (n : ℕ) :
    ((injResComplex K).sc' (n - 1) n (n + 1)).pOpcycles ≫ (injStepOpcyclesI K n).hom =
      (injStep K n).πI := by
  cases n with
  | zero => exact ShortComplex.p_descOpcycles _ _ _
  | succ m => exact ShortComplex.p_descOpcycles _ _ _

private lemma injResComplex_isQuasiIso (K : CochainComplex B ℕ) :
    IsQuasiIso (injResComplexHom K) := by
  intro n
  let i : ℕ := n - 1
  let SK := K.sc' i n (n + 1)
  let SI := (injResComplex K).sc' i n (n + 1)
  let φ' : SK ⟶ SI :=
    (HomologicalComplex.shortComplexFunctor' B (ComplexShape.up ℕ) i n (n + 1)).map
      (injResComplexHom K)
  let eNat : HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n ≅
      HomologicalComplex.shortComplexFunctor' B (ComplexShape.up ℕ) i n (n + 1) := by
    cases n with
    | zero => exact HomologicalComplex.natIsoSc' B (ComplexShape.up ℕ) 0 0 1 (by simp) (by simp)
    | succ m =>
      exact HomologicalComplex.natIsoSc' B (ComplexShape.up ℕ) m (m + 1) (m + 2) (by simp) (by simp)
  have hnat : (HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n).map
        (injResComplexHom K) ≫ (eNat.app (injResComplex K)).hom =
        (eNat.app K).hom ≫ φ' :=
    eNat.hom.naturality (injResComplexHom K)
  suffices hφ' : IsIso (ShortComplex.homologyMap φ') by
    change IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n).map (injResComplexHom K)))
    have hH : ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n).map (injResComplexHom K)) =
        ShortComplex.homologyMap (eNat.app K).hom ≫ ShortComplex.homologyMap φ' ≫
          ShortComplex.homologyMap (eNat.app (injResComplex K)).inv := by
      rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, ← Category.assoc,
        ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hH]
    infer_instance
  let s := injStep K n
  have := s.mono_m
  let eK_op : SK.opcycles ≅ s.QK := injStepOpcyclesK K n
  let eI_op : SI.opcycles ≅ s.QI := injStepOpcyclesI K n
  have hpK : SK.pOpcycles ≫ eK_op.hom = (s.πK : SK.X₂ ⟶ s.QK) := injStepOpcyclesK_p K n
  have hpI : SI.pOpcycles ≫ eI_op.hom = (s.πI : SI.X₂ ⟶ s.QI) := injStepOpcyclesI_p K n
  have hop_m : ShortComplex.opcyclesMap φ' ≫ eI_op.hom = eK_op.hom ≫ s.m := by
    apply (cancel_epi SK.pOpcycles).mp
    rw [← Category.assoc, ShortComplex.p_opcyclesMap, Category.assoc, hpI,
      ← Category.assoc, hpK]
    exact s.hπ
  let δK : s.QK ⟶ SK.X₃ := s.δ
  have hfromK : eK_op.hom ≫ δK = SK.fromOpcycles := by
    apply (cancel_epi SK.pOpcycles).mp
    rw [← Category.assoc, hpK, ShortComplex.p_fromOpcycles]
    exact s.hδ
  let gI : s.QI ⟶ SI.X₃ := pushout.inl s.m s.δ ≫ Injective.ι (pushout s.m s.δ)
  have hfromI : eI_op.hom ≫ gI = SI.fromOpcycles := by
    apply (cancel_epi SI.pOpcycles).mp
    rw [← Category.assoc, hpI, ShortComplex.p_fromOpcycles]
    exact (CochainComplex.of_d (fun k => (injStep K k).I) (injStepD K) n).symm
  have hκ : (SI.homologyι ≫ eI_op.hom) ≫
      pushout.inl s.m s.δ ≫ Injective.ι (pushout s.m s.δ) = 0 := by
    change (SI.homologyι ≫ eI_op.hom) ≫ gI = 0
    rw [Category.assoc, hfromI, ShortComplex.homologyι_comp_fromOpcycles]
  obtain ⟨t, ht_m, ht_δ⟩ := pushout_kernel_factor s.m s.δ (Injective.ι (pushout s.m s.δ))
    (SI.homologyι ≫ eI_op.hom) hκ
  let invH : SI.homology ⟶ SK.homology :=
    SK.liftHomology (t ≫ eK_op.inv)
      (by
        rw [Category.assoc, ← hfromK, Iso.inv_hom_id_assoc]
        exact ht_δ)
  have heK_mono : Mono eK_op.hom := Preadditive.mono_of_cancel_zero _ fun r hr => by
    rw [← Category.comp_id r, ← eK_op.hom_inv_id, ← Category.assoc, hr, zero_comp]
  have heI_mono : Mono eI_op.hom := Preadditive.mono_of_cancel_zero _ fun r hr => by
    rw [← Category.comp_id r, ← eI_op.hom_inv_id, ← Category.assoc, hr, zero_comp]
  refine ⟨⟨invH, ?_, ?_⟩⟩
  · apply (cancel_mono SK.homologyι).mp
    rw [Category.assoc, ShortComplex.liftHomology_ι, Category.id_comp]
    apply (cancel_mono eK_op.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono s.m).mp
    rw [Category.assoc, ht_m, ← Category.assoc, ShortComplex.homologyι_naturality,
      Category.assoc, hop_m, ← Category.assoc]
  · apply (cancel_mono SI.homologyι).mp
    rw [Category.assoc, ShortComplex.homologyι_naturality, Category.id_comp,
      ShortComplex.liftHomology_ι_assoc]
    apply (cancel_mono eI_op.hom).mp
    rw [Category.assoc, Category.assoc, hop_m, Iso.inv_hom_id_assoc, ht_m]

private structure ExtendStep (K L : CochainComplex B ℕ) (h : K ⟶ L) (n : ℕ) where
  w : (injStep K n).I ⟶ L.X n
  hw : (injStep K n).q ≫ w = h.f n
  v : (injStep K n).QI ⟶ L.X (n + 1)
  hv : (injStep K n).πI ≫ v = w ≫ L.d n (n + 1)

private lemma ExtendStep.hpush {K L : CochainComplex B ℕ} {h : K ⟶ L} {n : ℕ}
    (e : ExtendStep K L h n) :
    (injStep K n).m ≫ e.v = (injStep K n).δ ≫ h.f (n + 1) := by
  have := (injStep K n).epi_πK
  rw [← cancel_epi (injStep K n).πK, ← Category.assoc, ← (injStep K n).hπ,
    Category.assoc, e.hv, ← Category.assoc, e.hw, h.comm, ← Category.assoc, (injStep K n).hδ]

private noncomputable def extendStepBuild (K L : CochainComplex B ℕ)
    (hL : ∀ n, Injective (L.X n)) (h : K ⟶ L) : (n : ℕ) → ExtendStep K L h n
  | 0 =>
    letI : Injective (L.X 0) := hL 0
    letI := (injStep K 0).mono_q
    let w0 := Injective.factorThru (h.f 0) (injStep K 0).q
    { w := w0
      hw := Injective.comp_factorThru _ _
      v := w0 ≫ L.d 0 1
      hv := by simp [injStep, injStepZero] }
  | n + 1 =>
    letI : Injective (L.X (n + 1)) := hL (n + 1)
    let prev := extendStepBuild K L hL h n
    let s := injStep K n
    let pd : pushout s.m s.δ ⟶ L.X (n + 1) := pushout.desc prev.v (h.f (n + 1)) prev.hpush
    let w0 : Injective.under (pushout s.m s.δ) ⟶ L.X (n + 1) :=
      Injective.factorThru pd (Injective.ι (pushout s.m s.δ))
    let w' : (injStep K (n + 1)).I ⟶ L.X (n + 1) := w0
    have hw_comm : injStepD K n ≫ w' = prev.w ≫ L.d n (n + 1) := by
      have h1 : (s.πI ≫ pushout.inl s.m s.δ ≫ Injective.ι (pushout s.m s.δ)) ≫ w0 =
          prev.w ≫ L.d n (n + 1) := by
        rw [Category.assoc, Category.assoc, Injective.comp_factorThru, pushout.inl_desc, prev.hv]
      exact h1
    { w := w'
      hw := by
        have h1 : (pushout.inr s.m s.δ ≫ Injective.ι (pushout s.m s.δ)) ≫ w0 = h.f (n + 1) := by
          rw [Category.assoc, Injective.comp_factorThru, pushout.inr_desc]
        exact h1
      v := cokernel.desc (injStepD K n) (w' ≫ L.d (n + 1) (n + 2))
        (by rw [← Category.assoc, hw_comm, Category.assoc, L.d_comp_d, comp_zero])
      hv := by
        change cokernel.π (injStepD K n) ≫ cokernel.desc (injStepD K n) _ _ = _
        rw [cokernel.π_desc] }

private lemma extendStepBuild_comm (K L : CochainComplex B ℕ)
    (hL : ∀ n, Injective (L.X n)) (h : K ⟶ L) (i : ℕ) :
    injStepD K i ≫ (extendStepBuild K L hL h (i + 1)).w =
      (extendStepBuild K L hL h i).w ≫ L.d i (i + 1) := by
  have : Injective (L.X (i + 1)) := hL (i + 1)
  let prev := extendStepBuild K L hL h i
  let s := injStep K i
  let pd : pushout s.m s.δ ⟶ L.X (i + 1) := pushout.desc prev.v (h.f (i + 1)) prev.hpush
  let w0 : Injective.under (pushout s.m s.δ) ⟶ L.X (i + 1) :=
    Injective.factorThru pd (Injective.ι (pushout s.m s.δ))
  have h1 : (s.πI ≫ pushout.inl s.m s.δ ≫ Injective.ι (pushout s.m s.δ)) ≫ w0 =
      prev.w ≫ L.d i (i + 1) := by
    rw [Category.assoc, Category.assoc, Injective.comp_factorThru, pushout.inl_desc, prev.hv]
  exact h1

private lemma injResComplex_extend (K L : CochainComplex B ℕ)
    (hL : ∀ n, Injective (L.X n)) (h : K ⟶ L) :
    ∃ w : injResComplex K ⟶ L, injResComplexHom K ≫ w = h := by
  let w : injResComplex K ⟶ L :=
    { f := fun n => (extendStepBuild K L hL h n).w
      comm' := fun i j hij => by
        obtain rfl : j = i + 1 := hij.symm
        have hd : (injResComplex K).d i (i + 1) = injStepD K i :=
          CochainComplex.of_d (fun k => (injStep K k).I) (injStepD K) i
        change (extendStepBuild K L hL h i).w ≫ L.d i (i + 1) =
          (injResComplex K).d i (i + 1) ≫ (extendStepBuild K L hL h (i + 1)).w
        rw [hd]
        exact (extendStepBuild_comm K L hL h i).symm }
  refine ⟨w, ?_⟩
  ext n
  exact (extendStepBuild K L hL h n).hw

end ComparisonAndPushout



/-! ### Section 3: Horseshoe Lemma, Acyclic Complexes & Acyclic Resolution Lemma (Part 1b) -/

section AcyclicResolution

variable {B C : Type u} [Category.{v} B] [Category.{v} C] [Abelian B] [Abelian C]

/-! #### 3.1 Basic acyclic closure, degreewise split short-exactness & Horseshoe Lemma -/

private noncomputable def biprodSplitting {D : Type u} [Category.{v} D] [Abelian D] (X Y : D) :
    ShortComplex.Splitting
      (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp)) where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.inl_fst
  s_g := biprod.inr_snd
  id := biprod.total

private noncomputable def biprodSplitting' {D : Type u} [Category.{v} D] [Abelian D] (X Y : D) :
    ShortComplex.Splitting
      (ShortComplex.mk (biprod.inr : Y ⟶ X ⊞ Y) (biprod.fst : X ⊞ Y ⟶ X) (by simp)) where
  r := biprod.snd
  s := biprod.inl
  f_r := biprod.inr_snd
  s_g := biprod.inl_fst
  id := by rw [add_comm]; exact biprod.total

private lemma shortExact_of_degreewise_splitting {D : Type u} [Category.{v} D] [Abelian D]
    (S : ShortComplex (CochainComplex D ℕ))
    (sp : ∀ n, ShortComplex.Splitting
      (ShortComplex.mk (S.f.f n) (S.g.f n)
        (congrArg (fun k => HomologicalComplex.Hom.f k n) S.zero))) :
    S.ShortExact := by
  have hmono : Mono S.f := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} r hr => ?_
    ext n
    have := (sp n).shortExact.mono_f
    exact (cancel_mono (S.f.f n)).mp (by
      simpa using congrArg (fun k => HomologicalComplex.Hom.f k n) hr)
  have hepi : Epi S.g := by
    refine Preadditive.epi_of_cancel_zero _ fun {T} r hr => ?_
    ext n
    have := (sp n).shortExact.epi_g
    exact (cancel_epi (S.g.f n)).mp (by
      simpa using congrArg (fun k => HomologicalComplex.Hom.f k n) hr)
  have hlift_eq : ∀ {T : CochainComplex D ℕ} (k : T ⟶ S.X₂) (_ : k ≫ S.g = 0) (n : ℕ),
      (k.f n ≫ (sp n).r) ≫ S.f.f n = k.f n := fun {T} k hk n => by
    have hkg : k.f n ≫ S.g.f n = 0 := by
      simpa using congrArg (fun m => HomologicalComplex.Hom.f m n) hk
    have hid : (sp n).r ≫ S.f.f n + S.g.f n ≫ (sp n).s = 𝟙 (S.X₂.X n) := (sp n).id
    calc (k.f n ≫ (sp n).r) ≫ S.f.f n
        = (k.f n ≫ (sp n).r) ≫ S.f.f n + 0 := (add_zero _).symm
      _ = k.f n ≫ (sp n).r ≫ S.f.f n + (k.f n ≫ S.g.f n) ≫ (sp n).s := by
            rw [Category.assoc, hkg, zero_comp]
      _ = k.f n ≫ ((sp n).r ≫ S.f.f n + S.g.f n ≫ (sp n).s) := by
            rw [Preadditive.comp_add, Category.assoc]
      _ = k.f n := by rw [hid, Category.comp_id]
  have hdesc_eq : ∀ {T : CochainComplex D ℕ} (k : S.X₂ ⟶ T) (_ : S.f ≫ k = 0) (n : ℕ),
      S.g.f n ≫ ((sp n).s ≫ k.f n) = k.f n := fun {T} k hk n => by
    have hfk : S.f.f n ≫ k.f n = 0 := by
      simpa using congrArg (fun m => HomologicalComplex.Hom.f m n) hk
    have hid : (sp n).r ≫ S.f.f n + S.g.f n ≫ (sp n).s = 𝟙 (S.X₂.X n) := (sp n).id
    calc S.g.f n ≫ ((sp n).s ≫ k.f n)
        = 0 + S.g.f n ≫ (sp n).s ≫ k.f n := (zero_add _).symm
      _ = (sp n).r ≫ (S.f.f n ≫ k.f n) + S.g.f n ≫ (sp n).s ≫ k.f n := by
            rw [hfk, comp_zero]
      _ = ((sp n).r ≫ S.f.f n + S.g.f n ≫ (sp n).s) ≫ k.f n := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = k.f n := by rw [hid, Category.id_comp]
  have hlim : IsLimit (KernelFork.ofι S.f S.zero) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {T} k hk =>
        { f := fun n => k.f n ≫ (sp n).r
          comm' := fun i j _ => by
            have := (sp j).shortExact.mono_f
            apply (cancel_mono (S.f.f j)).mp
            calc ((k.f i ≫ (sp i).r) ≫ S.X₁.d i j) ≫ S.f.f j
                = (k.f i ≫ (sp i).r) ≫ (S.X₁.d i j ≫ S.f.f j) := Category.assoc _ _ _
              _ = (k.f i ≫ (sp i).r) ≫ (S.f.f i ≫ S.X₂.d i j) := by rw [S.f.comm i j]
              _ = ((k.f i ≫ (sp i).r) ≫ S.f.f i) ≫ S.X₂.d i j := (Category.assoc _ _ _).symm
              _ = k.f i ≫ S.X₂.d i j := by rw [hlift_eq k hk i]
              _ = T.d i j ≫ k.f j := k.comm i j
              _ = T.d i j ≫ ((k.f j ≫ (sp j).r) ≫ S.f.f j) := by rw [hlift_eq k hk j]
              _ = (T.d i j ≫ (k.f j ≫ (sp j).r)) ≫ S.f.f j := (Category.assoc _ _ _).symm })
      (fun {T} k hk => by ext n; exact hlift_eq k hk n)
      (fun {T} k hk m hm => by
        apply (cancel_mono S.f).mp
        rw [hm]
        ext n
        exact (hlift_eq k hk n).symm)
  have hcolim : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun {T} k hk =>
        { f := fun n => (sp n).s ≫ k.f n
          comm' := fun i j _ => by
            have := (sp i).shortExact.epi_g
            apply (cancel_epi (S.g.f i)).mp
            calc S.g.f i ≫ (((sp i).s ≫ k.f i) ≫ T.d i j)
                = (S.g.f i ≫ ((sp i).s ≫ k.f i)) ≫ T.d i j := (Category.assoc _ _ _).symm
              _ = k.f i ≫ T.d i j := by rw [hdesc_eq k hk i]
              _ = S.X₂.d i j ≫ k.f j := k.comm i j
              _ = S.X₂.d i j ≫ (S.g.f j ≫ ((sp j).s ≫ k.f j)) := by rw [hdesc_eq k hk j]
              _ = (S.X₂.d i j ≫ S.g.f j) ≫ ((sp j).s ≫ k.f j) := (Category.assoc _ _ _).symm
              _ = (S.g.f i ≫ S.X₃.d i j) ≫ ((sp j).s ≫ k.f j) := by rw [S.g.comm i j]
              _ = S.g.f i ≫ (S.X₃.d i j ≫ ((sp j).s ≫ k.f j)) := Category.assoc _ _ _ })
      (fun {T} k hk => by ext n; exact hdesc_eq k hk n)
      (fun {T} k hk m hm => by
        apply (cancel_epi S.g).mp
        rw [hm]
        ext n
        exact (hdesc_eq k hk n).symm)
  let hLeft : S.LeftHomologyData :=
    { K := S.X₁
      H := 0
      i := S.f
      π := 0
      wi := S.zero
      hi := hlim
      wπ := by simp
      hπ := CokernelCofork.IsColimit.ofπ _ _
        (fun {T} _ _ => 0)
        (fun {T} k hk => by
          have hf' : hlim.lift (KernelFork.ofι S.f S.zero) = 𝟙 S.X₁ := by
            apply (cancel_mono S.f).mp
            simp
          have h1 : 𝟙 S.X₁ ≫ k = 0 := by
            change hlim.lift (KernelFork.ofι S.f S.zero) ≫ k = 0 at hk
            rwa [hf'] at hk
          simpa using h1.symm)
        (fun {T} _ _ _ _ => (isZero_zero (CochainComplex D ℕ)).eq_of_src _ _) }
  let hRight : S.RightHomologyData :=
    { Q := S.X₃
      H := 0
      p := S.g
      ι := 0
      wp := S.zero
      hp := hcolim
      wι := by simp
      hι := KernelFork.IsLimit.ofι _ _
        (fun {T} _ _ => 0)
        (fun {T} k hk => by
          have hg' : hcolim.desc (CokernelCofork.ofπ S.g S.zero) = 𝟙 S.X₃ := by
            apply (cancel_epi S.g).mp
            simp
          have h1 : k ≫ 𝟙 S.X₃ = 0 := by
            change k ≫ hcolim.desc (CokernelCofork.ofπ S.g S.zero) = 0 at hk
            rwa [hg'] at hk
          simpa using h1.symm)
        (fun {T} _ _ _ _ => (isZero_zero (CochainComplex D ℕ)).eq_of_tgt _ _) }
  have _ : S.HasHomology :=
    ShortComplex.HasHomology.mk'
      { left := hLeft
        right := hRight
        iso := Iso.refl (0 : CochainComplex D ℕ)
        comm := by simp [hLeft, hRight, S.zero] }
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S hlim) hmono hepi

private lemma isFAcyclic_zero [EnoughInjectives B] (F : B ⥤ C) [F.Additive] :
    IsFAcyclic F (0 : B) := by
  intro p hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have _ : Injective (0 : B) :=
    ⟨fun _ _ _ => ⟨0, (isZero_zero B).eq_of_tgt _ _⟩⟩
  exact Functor.isZero_rightDerived_obj_injective_succ F m (0 : B)

/-- One step of the Horseshoe Lemma for a short exact sequence `S` in `B`. -/
private structure HorseStep (S : ShortComplex B) where
  I₁ : B
  [inj₁ : Injective I₁]
  I₃ : B
  [inj₃ : Injective I₃]
  ι₁ : S.X₁ ⟶ I₁
  [mono₁ : Mono ι₁]
  ι₃ : S.X₃ ⟶ I₃
  [mono₃ : Mono ι₃]
  α : S.X₂ ⟶ I₁
  hα : S.f ≫ α = ι₁
  ι₂ : S.X₂ ⟶ I₁ ⊞ I₃
  hι₂ : ι₂ = biprod.lift α (S.g ≫ ι₃)
  [mono₂ : Mono ι₂]
  hsq₁ : S.f ≫ ι₂ = ι₁ ≫ biprod.inl
  hsq₂ : ι₂ ≫ biprod.snd = S.g ≫ ι₃
  C : ShortComplex B
  hC : C.ShortExact
  π₁ : I₁ ⟶ C.X₁
  π₂ : I₁ ⊞ I₃ ⟶ C.X₂
  π₃ : I₃ ⟶ C.X₃
  hπ₁ : ι₁ ≫ π₁ = 0
  hπ₂ : ι₂ ≫ π₂ = 0
  hπ₃ : ι₃ ≫ π₃ = 0
  hcomm₁ : biprod.inl ≫ π₂ = π₁ ≫ C.f
  hcomm₂ : π₂ ≫ C.g = biprod.snd ≫ π₃
  hex₁ : (ShortComplex.mk ι₁ π₁ hπ₁).ShortExact
  hex₂ : (ShortComplex.mk ι₂ π₂ hπ₂).ShortExact
  hex₃ : (ShortComplex.mk ι₃ π₃ hπ₃).ShortExact

private lemma mono_horse_lift (S : ShortComplex B) (hS : S.ShortExact)
    {I₁ I₃ : B} (ι₁ : S.X₁ ⟶ I₁) [Mono ι₁] (ι₃ : S.X₃ ⟶ I₃) [Mono ι₃]
    (α : S.X₂ ⟶ I₁) (hα : S.f ≫ α = ι₁) :
    Mono (biprod.lift α (S.g ≫ ι₃)) := by
  have := hS.mono_f
  refine Preadditive.mono_of_cancel_zero _ fun {R} r hr => ?_
  have hr1 : r ≫ α = 0 := by
    calc r ≫ α = r ≫ biprod.lift α (S.g ≫ ι₃) ≫ biprod.fst := by rw [biprod.lift_fst]
      _ = (r ≫ biprod.lift α (S.g ≫ ι₃)) ≫ biprod.fst := by rw [Category.assoc]
      _ = 0 := by rw [hr, zero_comp]
  have hr2 : r ≫ S.g ≫ ι₃ = 0 := by
    calc r ≫ S.g ≫ ι₃ = r ≫ biprod.lift α (S.g ≫ ι₃) ≫ biprod.snd := by rw [biprod.lift_snd]
      _ = (r ≫ biprod.lift α (S.g ≫ ι₃)) ≫ biprod.snd := by rw [Category.assoc]
      _ = 0 := by rw [hr, zero_comp]
  have hrg : r ≫ S.g = 0 := (cancel_mono ι₃).mp (by simpa [Category.assoc] using hr2)
  obtain ⟨t, ht⟩ := hS.exact.lift' r hrg
  have ht0 : t ≫ ι₁ = 0 := by rw [← hα, ← Category.assoc, ht, hr1]
  have ht' : t = 0 := (cancel_mono ι₁).mp (by simpa using ht0)
  rw [← ht, ht', zero_comp]

private lemma shortExact_cokernel {X Y : B} (ι : X ⟶ Y) [Mono ι] :
    (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι))
      (Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ (cokernel.π ι) (cokernel.condition ι))
        (cokernelIsCokernel ι)))
    inferInstance inferInstance

private noncomputable def buildHorseStep [EnoughInjectives B]
    (S : ShortComplex B) (hS : S.ShortExact) : HorseStep S := by
  have := hS.mono_f
  have := hS.epi_g
  let I₁ := Injective.under S.X₁
  let I₃ := Injective.under S.X₃
  let ι₁ : S.X₁ ⟶ I₁ := Injective.ι S.X₁
  let ι₃ : S.X₃ ⟶ I₃ := Injective.ι S.X₃
  let α : S.X₂ ⟶ I₁ := Injective.factorThru ι₁ S.f
  have hα : S.f ≫ α = ι₁ := Injective.comp_factorThru ι₁ S.f
  let ι₂ : S.X₂ ⟶ I₁ ⊞ I₃ := biprod.lift α (S.g ≫ ι₃)
  have hmono₂ : Mono ι₂ := mono_horse_lift S hS ι₁ ι₃ α hα
  have hsq1 : S.f ≫ ι₂ = ι₁ ≫ biprod.inl := by
    apply biprod.hom_ext
    · simp [ι₂, hα]
    · simp [ι₂, S.zero_assoc]
  have hsq2 : ι₂ ≫ biprod.snd = S.g ≫ ι₃ := by simp [ι₂]
  let C₁ := cokernel ι₁
  let C₂ := cokernel ι₂
  let C₃ := cokernel ι₃
  let fC : C₁ ⟶ C₂ := cokernel.desc ι₁ (biprod.inl ≫ cokernel.π ι₂)
    (by rw [← Category.assoc, ← hsq1, Category.assoc, cokernel.condition, comp_zero])
  let gC : C₂ ⟶ C₃ := cokernel.desc ι₂ (biprod.snd ≫ cokernel.π ι₃)
    (by rw [← Category.assoc, hsq2, Category.assoc, cokernel.condition, comp_zero])
  have hfgC : fC ≫ gC = 0 := by
    apply coequalizer.hom_ext
    simp [fC, gC]
  let SC : ShortComplex B := ShortComplex.mk fC gC hfgC
  let SI : ShortComplex B :=
    ShortComplex.mk (biprod.inl : I₁ ⟶ I₁ ⊞ I₃) (biprod.snd : I₁ ⊞ I₃ ⟶ I₃) (by simp)
  have hSI_se : SI.ShortExact := (biprodSplitting I₁ I₃).shortExact
  let L₀ : ShortComplex B := ShortComplex.mk (0 : (0 : B) ⟶ 0) (0 : (0 : B) ⟶ 0) (by simp)
  let v₀₁ : L₀ ⟶ S := { τ₁ := 0, τ₂ := 0, τ₃ := 0 }
  let v₁₂ : S ⟶ SI := { τ₁ := ι₁, τ₂ := ι₂, τ₃ := ι₃, comm₁₂ := hsq1.symm, comm₂₃ := hsq2 }
  let v₂₃ : SI ⟶ SC :=
    { τ₁ := cokernel.π ι₁, τ₂ := cokernel.π ι₂, τ₃ := cokernel.π ι₃
      comm₁₂ := cokernel.π_desc _ _ _
      comm₂₃ := cokernel.π_desc _ _ _ }
  have hw₀₂ : v₀₁ ≫ v₁₂ = 0 := by ext
  have hw₁₃ : v₁₂ ≫ v₂₃ = 0 := by ext <;> simp [v₁₂, v₂₃]
  have h₀ : IsLimit (KernelFork.ofι v₀₁ hw₀₂) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {T} _ _ => 0)
      (fun {T} k hk => by
        have h1 : k.τ₁ ≫ ι₁ = 0 := congrArg ShortComplex.Hom.τ₁ hk
        have h2 : k.τ₂ ≫ ι₂ = 0 := congrArg ShortComplex.Hom.τ₂ hk
        have h3 : k.τ₃ ≫ ι₃ = 0 := congrArg ShortComplex.Hom.τ₃ hk
        ext
        · exact ((cancel_mono ι₁).mp (by simpa using h1)).symm
        · exact ((cancel_mono ι₂).mp (by simpa using h2)).symm
        · exact ((cancel_mono ι₃).mp (by simpa using h3)).symm)
      (fun {T} _ _ _ _ => by ext)
  have h₃ : IsColimit (CokernelCofork.ofπ v₂₃ hw₁₃) := by
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun {T} k hk =>
        { τ₁ := cokernel.desc ι₁ k.τ₁ (congrArg ShortComplex.Hom.τ₁ hk)
          τ₂ := cokernel.desc ι₂ k.τ₂ (congrArg ShortComplex.Hom.τ₂ hk)
          τ₃ := cokernel.desc ι₃ k.τ₃ (congrArg ShortComplex.Hom.τ₃ hk)
          comm₁₂ := by
            apply coequalizer.hom_ext
            dsimp only [SC, fC]
            erw [cokernel.π_desc_assoc, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
            exact k.comm₁₂
          comm₂₃ := by
            apply coequalizer.hom_ext
            dsimp only [SC, gC]
            erw [cokernel.π_desc_assoc, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
            exact k.comm₂₃ })
      (fun {T} k hk => by
        refine ShortComplex.Hom.ext ?_ ?_ ?_ <;> exact cokernel.π_desc _ _ _)
      (fun {T} k hk m hm => by
        refine ShortComplex.Hom.ext ?_ ?_ ?_
        · apply coequalizer.hom_ext
          simpa [v₂₃] using (congrArg ShortComplex.Hom.τ₁ hm).trans (cokernel.π_desc _ _ _).symm
        · apply coequalizer.hom_ext
          simpa [v₂₃] using (congrArg ShortComplex.Hom.τ₂ hm).trans (cokernel.π_desc _ _ _).symm
        · apply coequalizer.hom_ext
          simpa [v₂₃] using (congrArg ShortComplex.Hom.τ₃ hm).trans (cokernel.π_desc _ _ _).symm)
  let sn : ShortComplex.SnakeInput B :=
    { L₀ := L₀, L₁ := S, L₂ := SI, L₃ := SC
      v₀₁ := v₀₁, v₁₂ := v₁₂, v₂₃ := v₂₃
      w₀₂ := hw₀₂, w₁₃ := hw₁₃
      h₀ := h₀, h₃ := h₃
      L₁_exact := hS.exact, epi_L₁_g := hS.epi_g
      L₂_exact := hSI_se.exact, mono_L₂_f := hSI_se.mono_f }
  have hSC_exact : SC.Exact := sn.L₃_exact
  have hSC_epi : Epi SC.g := sn.epi_L₃_g
  have hSC_mono : Mono SC.f := by
    have hL2' : sn.L₂'.Exact := sn.L₂'_exact
    exact hL2'.mono_g ((isZero_zero B).eq_of_src _ _)
  exact
    { I₁ := I₁, I₃ := I₃, ι₁ := ι₁, ι₃ := ι₃, α := α, hα := hα
      ι₂ := ι₂, hι₂ := rfl, mono₂ := hmono₂
      hsq₁ := hsq1, hsq₂ := hsq2
      C := SC, hC := ShortComplex.ShortExact.mk' hSC_exact hSC_mono hSC_epi
      π₁ := cokernel.π ι₁, π₂ := cokernel.π ι₂, π₃ := cokernel.π ι₃
      hπ₁ := cokernel.condition ι₁, hπ₂ := cokernel.condition ι₂, hπ₃ := cokernel.condition ι₃
      hcomm₁ := (cokernel.π_desc _ _ _).symm
      hcomm₂ := cokernel.π_desc _ _ _
      hex₁ := shortExact_cokernel ι₁
      hex₂ := shortExact_cokernel ι₂
      hex₃ := shortExact_cokernel ι₃ }

private noncomputable def horseIter [EnoughInjectives B] (S : ShortComplex B) (hS : S.ShortExact) :
    (n : ℕ) → Σ' (T : ShortComplex B) (_ : T.ShortExact), HorseStep T
  | 0 => ⟨S, hS, buildHorseStep S hS⟩
  | n + 1 =>
    let prev := horseIter S hS n
    ⟨prev.2.2.C, prev.2.2.hC, buildHorseStep prev.2.2.C prev.2.2.hC⟩

/-- Build an `InjectiveResolution` from a sequence of short exact steps `0 → C_n → I_n → C_{n+1} → 0`. -/
private noncomputable def mkInjResFromSteps
    (X : B) (Cobj Iobj : ℕ → B) (hC0 : Cobj 0 = X)
    (hInj : ∀ n, Injective (Iobj n))
    (ι : ∀ n, Cobj n ⟶ Iobj n) (π : ∀ n, Iobj n ⟶ Cobj (n + 1))
    (hπ : ∀ n, ι n ≫ π n = 0)
    (hex : ∀ n, (ShortComplex.mk (ι n) (π n) (hπ n)).ShortExact) :
    InjectiveResolution X := by
  have hd_sq : ∀ n, (π n ≫ ι (n + 1)) ≫ (π (n + 1) ≫ ι (n + 2)) = 0 := fun n => by
    rw [Category.assoc, ← Category.assoc (ι (n + 1)), hπ (n + 1), zero_comp, comp_zero]
  let K := CochainComplex.of Iobj (fun n => π n ≫ ι (n + 1)) hd_sq
  have hι0_d : (eqToHom hC0.symm ≫ ι 0 : X ⟶ K.X 0) ≫ K.d 0 1 = 0 := by
    have hd : K.d 0 1 = π 0 ≫ ι 1 := CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) 0
    rw [hd, Category.assoc, ← Category.assoc (ι 0), hπ 0, zero_comp, comp_zero]
  let ιMap : (CochainComplex.single₀ B).obj X ⟶ K :=
    (CochainComplex.fromSingle₀Equiv K X).symm ⟨(eqToHom hC0.symm ≫ ι 0 : X ⟶ K.X 0), hι0_d⟩
  have hqi : QuasiIso ιMap := by
    refine ⟨fun n => ⟨(ShortComplex.quasiIso_iff _).mpr ?_⟩⟩
    cases n with
    | zero =>
      have hse0 := hex 0
      have hmono0 := hse0.mono_f
      have hmono1 := (hex 1).mono_f
      have hlim : IsLimit (KernelFork.ofι (eqToHom hC0.symm ≫ ι 0 : X ⟶ K.X 0) hι0_d) := by
        refine KernelFork.IsLimit.ofι _ _
          (fun {T} k hk => by
            have hd : K.d 0 1 = π 0 ≫ ι 1 :=
              CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) 0
            rw [hd, ← Category.assoc] at hk
            have hk' : k ≫ π 0 = 0 := (cancel_mono (ι 1)).mp (by simpa using hk)
            exact (hse0.exact.lift' k hk').choose ≫ eqToHom hC0)
          (fun {T} k hk => by
            have hd : K.d 0 1 = π 0 ≫ ι 1 :=
              CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) 0
            have hk' : k ≫ π 0 = 0 := (cancel_mono (ι 1)).mp (by
              rw [hd, ← Category.assoc] at hk; simpa using hk)
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact (hse0.exact.lift' k hk').choose_spec)
          (fun {T} k hk m hm => by
            have hd : K.d 0 1 = π 0 ≫ ι 1 :=
              CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) 0
            have hk' : k ≫ π 0 = 0 := (cancel_mono (ι 1)).mp (by
              rw [hd, ← Category.assoc] at hk; simpa using hk)
            apply (cancel_mono (eqToHom hC0.symm ≫ ι 0)).mp
            rw [hm, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact (hse0.exact.lift' k hk').choose_spec.symm)
      let hcyc_iso : X ≅ K.cycles 0 :=
        IsLimit.conePointUniqueUpToIso hlim (K.cyclesIsKernel 0 1 (by simp))
      have hi0 : hcyc_iso.hom ≫ K.iCycles 0 = (eqToHom hC0.symm ≫ ι 0 : X ⟶ K.X 0) := by
        simpa [hcyc_iso] using
          IsLimit.conePointUniqueUpToIso_hom_comp hlim (K.cyclesIsKernel 0 1 (by simp))
            WalkingParallelPair.zero
      have hcyc_map : HomologicalComplex.cyclesMap ιMap 0 =
          (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 X).hom ≫
            hcyc_iso.hom := by
        apply (cancel_mono (K.iCycles 0)).mp
        rw [HomologicalComplex.cyclesMap_i, Category.assoc, hi0]
        have hf0 : ιMap.f 0 = (eqToHom hC0.symm ≫ ι 0 : X ⟶ K.X 0) :=
          CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (X := X)
            (eqToHom hC0.symm ≫ ι 0 : X ⟶ K.X 0) hι0_d
        erw [hf0]
        congr 1
        simp only [HomologicalComplex.singleObjCyclesSelfIso, HomologicalComplex.iCyclesIso,
          Iso.trans_hom, asIso_hom]
        erw [Category.comp_id]
      have hfac : HomologicalComplex.homologyMap ιMap 0 =
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).hom ≫
            hcyc_iso.hom ≫ K.homologyπ 0 := by
        apply (cancel_epi (((CochainComplex.single₀ B).obj X).homologyπ 0)).mp
        rw [HomologicalComplex.homologyπ_naturality, hcyc_map, Category.assoc,
          ← Category.assoc (((CochainComplex.single₀ B).obj X).homologyπ 0)]
        have hπ_single :
            ((CochainComplex.single₀ B).obj X).homologyπ 0 ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).hom =
            (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 X).hom := by
          simp [HomologicalComplex.singleObjHomologySelfIso]
        rw [hπ_single]
      change IsIso (HomologicalComplex.homologyMap ιMap 0)
      rw [hfac]
      have : IsIso (K.homologyπ 0) := inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ K).hom)
      infer_instance
    | succ m =>
      have hsrc : IsZero (((CochainComplex.single₀ B).obj X).homology (m + 1)) := by
        apply (ShortComplex.exact_iff_isZero_homology _).mp
        apply ShortComplex.exact_of_isZero_X₂
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 X (m + 1) (by simp)
      have htgt : IsZero (K.homology (m + 1)) := by
        apply (ShortComplex.exact_iff_isZero_homology _).mp
        have hsc_iso := K.isoSc' m (m + 1) (m + 2) (by simp) (by simp)
        rw [ShortComplex.exact_iff_of_iso hsc_iso]
        have hd1 : K.d m (m + 1) = π m ≫ ι (m + 1) :=
          CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) m
        have hd2 : K.d (m + 1) (m + 2) = π (m + 1) ≫ ι (m + 2) :=
          CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) (m + 1)
        have hse := hex (m + 1)
        have hepi := (hex m).epi_g
        have hmono := (hex (m + 2)).mono_f
        have hmid_zero : ι (m + 1) ≫ K.d (m + 1) (m + 2) = 0 := by
          rw [hd2, ← Category.assoc, hπ (m + 1), zero_comp]
        let Smid : ShortComplex B := ShortComplex.mk (ι (m + 1)) (K.d (m + 1) (m + 2)) hmid_zero
        let S_mid := ShortComplex.mk (ι (m + 1)) (π (m + 1)) (hπ (m + 1))
        have hSmid_ex : Smid.Exact := by
          let φ₂ : S_mid ⟶ Smid :=
            { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := ι (m + 2)
              comm₁₂ := by
                change 𝟙 _ ≫ ι (m + 1) = ι (m + 1) ≫ 𝟙 _
                rw [Category.id_comp, Category.comp_id]
              comm₂₃ := by
                change 𝟙 _ ≫ K.d (m + 1) (m + 2) = π (m + 1) ≫ ι (m + 2)
                rw [Category.id_comp, hd2] }
          have : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 _))
          have : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 _))
          have : Mono φ₂.τ₃ := hmono
          exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).mp hse.exact
        let φ₁ : K.sc' m (m + 1) (m + 2) ⟶ Smid :=
          { τ₁ := π m, τ₂ := 𝟙 _, τ₃ := 𝟙 _
            comm₁₂ := by
              change π m ≫ ι (m + 1) = K.d m (m + 1) ≫ 𝟙 _
              rw [Category.comp_id, hd1]
            comm₂₃ := by
              change 𝟙 _ ≫ K.d (m + 1) (m + 2) = K.d (m + 1) (m + 2) ≫ 𝟙 _
              rw [Category.id_comp, Category.comp_id] }
        have : Epi φ₁.τ₁ := hepi
        have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 _))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).mpr hSmid_ex
      exact ⟨⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩⟩
  exact
    { cocomplex := K
      injective := hInj
      ι := ιMap
      quasiIso := hqi }

private lemma mkInjResFromSteps_d
    (X : B) (Cobj Iobj : ℕ → B) (hC0 : Cobj 0 = X)
    (hInj : ∀ n, Injective (Iobj n))
    (ι : ∀ n, Cobj n ⟶ Iobj n) (π : ∀ n, Iobj n ⟶ Cobj (n + 1))
    (hπ : ∀ n, ι n ≫ π n = 0)
    (hex : ∀ n, (ShortComplex.mk (ι n) (π n) (hπ n)).ShortExact) (i : ℕ) :
    (mkInjResFromSteps X Cobj Iobj hC0 hInj ι π hπ hex).cocomplex.d i (i + 1) =
      π i ≫ ι (i + 1) :=
  CochainComplex.of_d Iobj (fun n => π n ≫ ι (n + 1)) i

private lemma mkInjResFromSteps_ι_f_zero
    (X : B) (Cobj Iobj : ℕ → B) (hC0 : Cobj 0 = X)
    (hInj : ∀ n, Injective (Iobj n))
    (ι : ∀ n, Cobj n ⟶ Iobj n) (π : ∀ n, Iobj n ⟶ Cobj (n + 1))
    (hπ : ∀ n, ι n ≫ π n = 0)
    (hex : ∀ n, (ShortComplex.mk (ι n) (π n) (hπ n)).ShortExact) :
    (mkInjResFromSteps X Cobj Iobj hC0 hInj ι π hπ hex).ι.f 0 =
      (eqToHom hC0.symm ≫ ι 0) := by
  dsimp only [mkInjResFromSteps]
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (X := X) _ _

/-- From a short exact sequence `S` in `B`, build the Horseshoe short exact sequence of
injective resolutions `0 → I₁ → I₂ → I₃ → 0` which splits degreewise. -/
private noncomputable def horseShortExact [EnoughInjectives B]
    (S : ShortComplex B) (hS : S.ShortExact) :
    Σ' (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
       (I₃ : InjectiveResolution S.X₃)
       (f : I₁.cocomplex ⟶ I₂.cocomplex) (g : I₂.cocomplex ⟶ I₃.cocomplex)
       (hfg : f ≫ g = 0),
       (ShortComplex.mk f g hfg).ShortExact ∧
       (∀ n, ∃ _ : ShortComplex.Splitting
         (ShortComplex.mk (f.f n) (g.f n) (congrArg (fun k => HomologicalComplex.Hom.f k n) hfg)), True) ∧
       (I₁.ι.f 0 ≫ f.f 0 = S.f ≫ I₂.ι.f 0) ∧
       (I₂.ι.f 0 ≫ g.f 0 = S.g ≫ I₃.ι.f 0) := by
  let H := horseIter S hS
  let I₁ : InjectiveResolution S.X₁ :=
    mkInjResFromSteps S.X₁ (fun n => (H n).1.X₁) (fun n => (H n).2.2.I₁) rfl
      (fun n => (H n).2.2.inj₁) (fun n => (H n).2.2.ι₁) (fun n => (H n).2.2.π₁)
      (fun n => (H n).2.2.hπ₁) (fun n => (H n).2.2.hex₁)
  let I₂ : InjectiveResolution S.X₂ :=
    mkInjResFromSteps S.X₂ (fun n => (H n).1.X₂) (fun n => (H n).2.2.I₁ ⊞ (H n).2.2.I₃) rfl
      (fun n => by
        have := (H n).2.2.inj₁; have := (H n).2.2.inj₃; infer_instance)
      (fun n => (H n).2.2.ι₂) (fun n => (H n).2.2.π₂)
      (fun n => (H n).2.2.hπ₂) (fun n => (H n).2.2.hex₂)
  let I₃ : InjectiveResolution S.X₃ :=
    mkInjResFromSteps S.X₃ (fun n => (H n).1.X₃) (fun n => (H n).2.2.I₃) rfl
      (fun n => (H n).2.2.inj₃) (fun n => (H n).2.2.ι₃) (fun n => (H n).2.2.π₃)
      (fun n => (H n).2.2.hπ₃) (fun n => (H n).2.2.hex₃)
  let f : I₁.cocomplex ⟶ I₂.cocomplex :=
    { f := fun n => biprod.inl
      comm' := fun i j hij => by
        obtain rfl : j = i + 1 := hij.symm
        change biprod.inl ≫ I₂.cocomplex.d i (i + 1) = I₁.cocomplex.d i (i + 1) ≫ biprod.inl
        dsimp only [I₁, I₂]
        erw [mkInjResFromSteps_d, mkInjResFromSteps_d]
        dsimp only [H, horseIter]
        erw [← Category.assoc, (horseIter S hS i).2.2.hcomm₁, Category.assoc,
          (buildHorseStep _ _).hsq₁, ← Category.assoc]
        rfl }
  let g : I₂.cocomplex ⟶ I₃.cocomplex :=
    { f := fun n => biprod.snd
      comm' := fun i j hij => by
        obtain rfl : j = i + 1 := hij.symm
        change biprod.snd ≫ I₃.cocomplex.d i (i + 1) = I₂.cocomplex.d i (i + 1) ≫ biprod.snd
        dsimp only [I₂, I₃]
        erw [mkInjResFromSteps_d, mkInjResFromSteps_d]
        dsimp only [H, horseIter]
        erw [Category.assoc, (buildHorseStep _ _).hsq₂, ← Category.assoc,
          ← (horseIter S hS i).2.2.hcomm₂, Category.assoc]
        rfl }
  have hfg : f ≫ g = 0 := by ext n; exact biprod.inl_snd
  have hse : (ShortComplex.mk f g hfg).ShortExact :=
    shortExact_of_degreewise_splitting (ShortComplex.mk f g hfg) fun n =>
      biprodSplitting (H n).2.2.I₁ (H n).2.2.I₃
  refine ⟨I₁, I₂, I₃, f, g, hfg, hse, fun n => ⟨biprodSplitting _ _, trivial⟩, ?_, ?_⟩
  · change I₁.ι.f 0 ≫ biprod.inl = S.f ≫ I₂.ι.f 0
    dsimp only [I₁, I₂]
    erw [mkInjResFromSteps_ι_f_zero, mkInjResFromSteps_ι_f_zero,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    exact (H 0).2.2.hsq₁.symm
  · change I₂.ι.f 0 ≫ biprod.snd = S.g ≫ I₃.ι.f 0
    dsimp only [I₂, I₃]
    erw [mkInjResFromSteps_ι_f_zero, mkInjResFromSteps_ι_f_zero,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    exact (H 0).2.2.hsq₂

private lemma isFAcyclic_biprod [EnoughInjectives B] (F : B ⥤ C) [F.Additive]
    {X Y : B} (hX : IsFAcyclic F X) (hY : IsFAcyclic F Y) :
    IsFAcyclic F (X ⊞ Y) := by
  intro p hp
  let S : ShortComplex B :=
    ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp)
  have hS : S.ShortExact := (biprodSplitting X Y).shortExact
  obtain ⟨I₁, I₂, I₃, f, g, hfg, _, hsplit, _, _⟩ := horseShortExact S hS
  let Ff := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map f
  let Fg := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  have hFfg : Ff ≫ Fg = 0 := by rw [← Functor.map_comp, hfg, Functor.map_zero]
  let FS := ShortComplex.mk Ff Fg hFfg
  have hFS_se : FS.ShortExact :=
    shortExact_of_degreewise_splitting FS fun n => (hsplit n).choose.map F
  have hH1_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₁.cocomplex).homology p) :=
    IsZero.of_iso (hX p hp) (I₁.isoRightDerivedObj F p).symm
  have hH3_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₃.cocomplex).homology p) :=
    IsZero.of_iso (hY p hp) (I₃.isoRightDerivedObj F p).symm
  have hex2 := hFS_se.homology_exact₂ p
  have hH2_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₂.cocomplex).homology p) :=
    hex2.isZero_X₂ (hH1_zero.eq_of_src _ _) (hH3_zero.eq_of_tgt _ _)
  exact IsZero.of_iso hH2_zero (I₂.isoRightDerivedObj F p)

private lemma mapShortComplex_shortExact_of_acyclic [EnoughInjectives B]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) (hS : S.ShortExact) (h1 : IsFAcyclic F S.X₁) :
    (F.mapShortComplex.obj S).ShortExact := by
  have := hS.mono_f
  have hF_exact : (F.mapShortComplex.obj S).Exact :=
    ShortComplex.exact_of_f_is_kernel (F.mapShortComplex.obj S)
      (KernelFork.mapIsLimit _ hS.fIsKernel F)
  have hF_mono : Mono (F.map S.f) := inferInstance
  obtain ⟨I₁, I₂, I₃, f, g, hfg, _, hsplit, _, hcomm₂⟩ := horseShortExact S hS
  let Ff := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map f
  let Fg := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  have hFfg : Ff ≫ Fg = 0 := by rw [← Functor.map_comp, hfg, Functor.map_zero]
  let FS := ShortComplex.mk Ff Fg hFfg
  have hFS_se : FS.ShortExact :=
    shortExact_of_degreewise_splitting FS fun n => (hsplit n).choose.map F
  have hH1_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₁.cocomplex).homology 1) :=
    IsZero.of_iso (h1 1 (by simp)) (I₁.isoRightDerivedObj F 1).symm
  have hex3 := hFS_se.homology_exact₃ 0 1 (by simp)
  have hepi_Fg0 : Epi (HomologicalComplex.homologyMap Fg 0) :=
    hex3.epi_f (hH1_zero.eq_of_tgt _ _)
  have hnat_g : (F.rightDerived 0).map S.g ≫ (I₃.isoRightDerivedObj F 0).hom =
      (I₂.isoRightDerivedObj F 0).hom ≫ HomologicalComplex.homologyMap Fg 0 :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality S.g I₂ I₃ g hcomm₂ F 0
  have hepi_R0g : Epi ((F.rightDerived 0).map S.g) := by
    refine Preadditive.epi_of_cancel_zero _ fun {T} r hr => ?_
    have h1 : (I₂.isoRightDerivedObj F 0).hom ≫
        (HomologicalComplex.homologyMap Fg 0 ≫ ((I₃.isoRightDerivedObj F 0).inv ≫ r)) = 0 := by
      erw [← Category.assoc, ← hnat_g, Category.assoc, Iso.hom_inv_id_assoc, hr]
    have h2 : HomologicalComplex.homologyMap Fg 0 ≫ ((I₃.isoRightDerivedObj F 0).inv ≫ r) = 0 :=
      (cancel_epi (I₂.isoRightDerivedObj F 0).hom).mp (by erw [comp_zero]; exact h1)
    have h3 : (I₃.isoRightDerivedObj F 0).inv ≫ r = 0 :=
      (cancel_epi (HomologicalComplex.homologyMap Fg 0)).mp (by erw [comp_zero]; exact h2)
    exact (cancel_epi (I₃.isoRightDerivedObj F 0).inv).mp (by erw [comp_zero]; exact h3)
  have hnat0 := F.rightDerivedZeroIsoSelf.hom.naturality S.g
  have hepi_Fg : Epi (F.map S.g) := by
    have : F.map S.g = F.rightDerivedZeroIsoSelf.inv.app S.X₂ ≫
        (F.rightDerived 0).map S.g ≫ F.rightDerivedZeroIsoSelf.hom.app S.X₃ := by
      rw [hnat0, Iso.inv_hom_id_app_assoc]
    rw [this]
    infer_instance
  exact ShortComplex.ShortExact.mk' hF_exact hF_mono hepi_Fg

private lemma isFAcyclic_X₃_of_shortExact [EnoughInjectives B]
    (F : B ⥤ C) [F.Additive]
    (S : ShortComplex B) (hS : S.ShortExact)
    (h1 : IsFAcyclic F S.X₁) (h2 : IsFAcyclic F S.X₂) :
    IsFAcyclic F S.X₃ := by
  intro p hp
  obtain ⟨I₁, I₂, I₃, f, g, hfg, _, hsplit, _, _⟩ := horseShortExact S hS
  let Ff := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map f
  let Fg := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  have hFfg : Ff ≫ Fg = 0 := by rw [← Functor.map_comp, hfg, Functor.map_zero]
  let FS := ShortComplex.mk Ff Fg hFfg
  have hFS_se : FS.ShortExact :=
    shortExact_of_degreewise_splitting FS fun n => (hsplit n).choose.map F
  have hH2_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₂.cocomplex).homology p) :=
    IsZero.of_iso (h2 p hp) (I₂.isoRightDerivedObj F p).symm
  have hH1_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₁.cocomplex).homology (p + 1)) :=
    IsZero.of_iso (h1 (p + 1) (Nat.succ_ne_zero p)) (I₁.isoRightDerivedObj F (p + 1)).symm
  have hex3 := hFS_se.homology_exact₃ p (p + 1) (by simp)
  have hH3_zero : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₃.cocomplex).homology p) :=
    hex3.isZero_X₂ (hH2_zero.eq_of_src _ _) (hH1_zero.eq_of_tgt _ _)
  exact IsZero.of_iso hH3_zero (I₃.isoRightDerivedObj F p)

/-! #### 3.2 Exact `ℕ`-indexed complex of `F`-acyclic objects stays exact under `F` -/

private structure AcyclicExactStep [EnoughInjectives B] (F : B ⥤ C) [F.Additive]
    (D : CochainComplex B ℕ) (n : ℕ) where
  Z : B
  hZ : IsFAcyclic F Z
  ι : Z ⟶ D.X (n + 1)
  [mono_ι : Mono ι]
  hι_d : ι ≫ D.d (n + 1) (n + 2) = 0
  hex_ι : (ShortComplex.mk ι (D.d (n + 1) (n + 2)) hι_d).Exact

private lemma mono_d0_of_exact0 (D : CochainComplex B ℕ) (h0 : IsZero (D.homology 0)) :
    Mono (D.d 0 1) := by
  have hcyc : IsZero (D.cycles 0) := IsZero.of_iso h0 (CochainComplex.isoHomologyπ₀ D)
  refine Preadditive.mono_of_cancel_zero _ fun {R} r hr => ?_
  have hlift := D.liftCycles_i r 1 (by simp) hr
  rw [← hlift, hcyc.eq_of_tgt (D.liftCycles r 1 (by simp) hr) 0, zero_comp]

private noncomputable def acyclicExactStepBuild [EnoughInjectives B]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (D : CochainComplex B ℕ) (hD_ac : ∀ n, IsFAcyclic F (D.X n))
    (hD_ex : ∀ n, IsZero (D.homology n)) :
    (n : ℕ) → AcyclicExactStep F D n
  | 0 =>
    have hmono : Mono (D.d 0 1) := mono_d0_of_exact0 D (hD_ex 0)
    have hsc1 : (D.sc' 0 1 2).Exact := by
      rw [← ShortComplex.exact_iff_of_iso (D.isoSc' 0 1 2 (by simp) (by simp))]
      exact (ShortComplex.exact_iff_isZero_homology _).mpr (hD_ex 1)
    { Z := D.X 0
      hZ := hD_ac 0
      ι := D.d 0 1
      mono_ι := hmono
      hι_d := D.d_comp_d 0 1 2
      hex_ι := hsc1 }
  | n + 1 =>
    let prev := acyclicExactStepBuild F D hD_ac hD_ex n
    have := prev.mono_ι
    let S : ShortComplex B := ShortComplex.mk prev.ι (cokernel.π prev.ι) (cokernel.condition prev.ι)
    have hS_se : S.ShortExact := shortExact_cokernel prev.ι
    have hZ' : IsFAcyclic F (cokernel prev.ι) :=
      isFAcyclic_X₃_of_shortExact F S hS_se prev.hZ (hD_ac (n + 1))
    let ι' : cokernel prev.ι ⟶ D.X (n + 2) :=
      cokernel.desc prev.ι (D.d (n + 1) (n + 2)) prev.hι_d
    have hmono' : Mono ι' := by
      refine Preadditive.mono_of_cancel_zero _ fun {R} r hr => ?_
      have hsq : pullback.fst r (cokernel.π prev.ι) ≫ r =
          pullback.snd r (cokernel.π prev.ι) ≫ cokernel.π prev.ι := pullback.condition
      have h0 : pullback.snd r (cokernel.π prev.ι) ≫ D.d (n + 1) (n + 2) = 0 := by
        rw [← cokernel.π_desc prev.ι (D.d (n + 1) (n + 2)) prev.hι_d, ← Category.assoc,
          ← hsq, Category.assoc, hr, comp_zero]
      obtain ⟨t, ht⟩ := prev.hex_ι.lift' (pullback.snd r (cokernel.π prev.ι)) h0
      have hfr : pullback.fst r (cokernel.π prev.ι) ≫ r = 0 := by
        rw [hsq, ← ht, Category.assoc, cokernel.condition, comp_zero]
      exact (cancel_epi (pullback.fst r (cokernel.π prev.ι))).mp (by simpa using hfr)
    have hι'_d : ι' ≫ D.d (n + 2) (n + 3) = 0 := by
      apply coequalizer.hom_ext
      simp [ι', D.d_comp_d]
    have hsc2 : (D.sc' (n + 1) (n + 2) (n + 3)).Exact := by
      rw [← ShortComplex.exact_iff_of_iso (D.isoSc' (n + 1) (n + 2) (n + 3) (by simp) (by simp))]
      exact (ShortComplex.exact_iff_isZero_homology _).mpr (hD_ex (n + 2))
    have hex' : (ShortComplex.mk ι' (D.d (n + 2) (n + 3)) hι'_d).Exact := by
      let φ : D.sc' (n + 1) (n + 2) (n + 3) ⟶ ShortComplex.mk ι' (D.d (n + 2) (n + 3)) hι'_d :=
        { τ₁ := cokernel.π prev.ι, τ₂ := 𝟙 _, τ₃ := 𝟙 _
          comm₁₂ := by
            change cokernel.π prev.ι ≫ ι' = D.d (n + 1) (n + 2) ≫ 𝟙 _
            rw [Category.comp_id]; exact cokernel.π_desc _ _ _
          comm₂₃ := by
            change 𝟙 _ ≫ D.d (n + 2) (n + 3) = D.d (n + 2) (n + 3) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id] }
      have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π prev.ι))
      have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hsc2
    { Z := cokernel prev.ι
      hZ := hZ'
      ι := ι'
      mono_ι := hmono'
      hι_d := hι'_d
      hex_ι := hex' }

private lemma exact_map_of_exact_acyclic [EnoughInjectives B]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (D : CochainComplex B ℕ) (hD_ac : ∀ n, IsFAcyclic F (D.X n))
    (hD_ex : ∀ n, IsZero (D.homology n)) :
    ∀ n, IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj D).homology n) := by
  intro n
  let FD := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj D
  cases n with
  | zero =>
    have hmono : Mono (D.d 0 1) := mono_d0_of_exact0 D (hD_ex 0)
    have hFmono : Mono (FD.d 0 1) := inferInstanceAs (Mono (F.map (D.d 0 1)))
    have hcyc : IsZero (FD.cycles 0) := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_mono (FD.iCycles 0)).mp
      apply (cancel_mono (FD.d 0 1)).mp
      simp
    exact IsZero.of_iso hcyc (CochainComplex.isoHomologyπ₀ FD).symm
  | succ m =>
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    rw [ShortComplex.exact_iff_of_iso (FD.isoSc' m (m + 1) (m + 2) (by simp) (by simp))]
    let s := acyclicExactStepBuild F D hD_ac hD_ex m
    let s' := acyclicExactStepBuild F D hD_ac hD_ex (m + 1)
    have := s.mono_ι
    have := s'.mono_ι
    let S : ShortComplex B := ShortComplex.mk s.ι (cokernel.π s.ι) (cokernel.condition s.ι)
    have hS_se : S.ShortExact := shortExact_cokernel s.ι
    have hFS_se : (F.mapShortComplex.obj S).ShortExact :=
      mapShortComplex_shortExact_of_acyclic F S hS_se s.hZ
    have hd_next : D.d (m + 1) (m + 2) = cokernel.π s.ι ≫ s'.ι := by
      change D.d (m + 1) (m + 2) = cokernel.π s.ι ≫ cokernel.desc s.ι (D.d (m + 1) (m + 2)) s.hι_d
      rw [cokernel.π_desc]
    have hFmono' : Mono (F.map s'.ι) := inferInstance
    have hmid_zero : F.map s.ι ≫ FD.d (m + 1) (m + 2) = 0 := by
      change F.map s.ι ≫ F.map (D.d (m + 1) (m + 2)) = 0
      rw [← F.map_comp, s.hι_d, F.map_zero]
    let Smid : ShortComplex C := ShortComplex.mk (F.map s.ι) (FD.d (m + 1) (m + 2)) hmid_zero
    have hSmid_ex : Smid.Exact := by
      let φ₂ : F.mapShortComplex.obj S ⟶ Smid :=
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map s'.ι
          comm₁₂ := by
            change 𝟙 _ ≫ F.map s.ι = F.map s.ι ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
          comm₂₃ := by
            change 𝟙 _ ≫ F.map (D.d (m + 1) (m + 2)) = F.map (cokernel.π s.ι) ≫ F.map s'.ι
            erw [Category.id_comp, ← F.map_comp, ← hd_next] }
      have : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 _))
      have : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono φ₂.τ₃ := hFmono'
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).mp hFS_se.exact
    cases m with
    | zero =>
      let φ₁ : FD.sc' 0 1 2 ⟶ Smid :=
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _
          comm₁₂ := by
            change 𝟙 _ ≫ F.map (D.d 0 1) = F.map (D.d 0 1) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
          comm₂₃ := by
            change 𝟙 _ ≫ FD.d 1 2 = FD.d 1 2 ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id] }
      have : Epi φ₁.τ₁ := inferInstanceAs (Epi (𝟙 _))
      have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 _))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).mpr hSmid_ex
    | succ k =>
      let prev := acyclicExactStepBuild F D hD_ac hD_ex k
      have := prev.mono_ι
      let Sprev : ShortComplex B := ShortComplex.mk prev.ι (cokernel.π prev.ι) (cokernel.condition prev.ι)
      have hFSprev_se : (F.mapShortComplex.obj Sprev).ShortExact :=
        mapShortComplex_shortExact_of_acyclic F Sprev (shortExact_cokernel prev.ι) prev.hZ
      have hd_prev : D.d (k + 1) (k + 2) = cokernel.π prev.ι ≫ s.ι := by
        change D.d (k + 1) (k + 2) = cokernel.π prev.ι ≫ cokernel.desc prev.ι (D.d (k + 1) (k + 2)) prev.hι_d
        rw [cokernel.π_desc]
      let φ₁ : FD.sc' (k + 1) (k + 2) (k + 3) ⟶ Smid :=
        { τ₁ := F.map (cokernel.π prev.ι), τ₂ := 𝟙 _, τ₃ := 𝟙 _
          comm₁₂ := by
            change F.map (cokernel.π prev.ι) ≫ F.map s.ι = F.map (D.d (k + 1) (k + 2)) ≫ 𝟙 _
            erw [Category.comp_id, ← F.map_comp, ← hd_prev]
          comm₂₃ := by
            change 𝟙 _ ≫ FD.d (k + 2) (k + 3) = FD.d (k + 2) (k + 3) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id] }
      have : Epi φ₁.τ₁ := hFSprev_se.epi_g
      have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 _))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).mpr hSmid_ex

/-! #### 3.3 Shifted Mapping Cone in `CochainComplex _ ℕ` & Acyclic Resolution Lemma -/

private noncomputable def shiftRightObj {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) : ℕ → D
  | 0 => 0
  | m + 1 => L.X m

private noncomputable def shiftRightDiff {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) : ∀ n, shiftRightObj L n ⟶ shiftRightObj L (n + 1)
  | 0 => 0
  | m + 1 => -L.d m (m + 1)

private noncomputable def shiftRight {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) : CochainComplex D ℕ :=
  CochainComplex.of (shiftRightObj L) (shiftRightDiff L) (fun n => by
    cases n with
    | zero => simp [shiftRightDiff]; exact zero_comp
    | succ m =>
      dsimp only [shiftRightDiff]
      erw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, L.d_comp_d]; rfl)

private lemma shiftRight_d_zero {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) : (shiftRight L).d 0 1 = 0 :=
  CochainComplex.of_d (shiftRightObj L) (shiftRightDiff L) 0

private lemma shiftRight_d_succ {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) (m : ℕ) :
    (shiftRight L).d (m + 1) (m + 2) = -L.d m (m + 1) :=
  CochainComplex.of_d (shiftRightObj L) (shiftRightDiff L) (m + 1)

private lemma shiftRight_isIso_homologyπ_one {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) : IsIso ((shiftRight L).homologyπ 1) :=
  (shiftRight L).isIso_homologyπ 0 1 (by simp) (shiftRight_d_zero L)

private noncomputable def shiftRightScIso {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) (m : ℕ) :
    (shiftRight L).sc' (m + 1) (m + 2) (m + 3) ≅ L.sc' m (m + 1) (m + 2) :=
  { hom :=
      { τ₁ := -𝟙 (L.X m), τ₂ := 𝟙 (L.X (m + 1)), τ₃ := -𝟙 (L.X (m + 2))
        comm₁₂ := by
          change (-𝟙 (L.X m)) ≫ L.d m (m + 1) = (shiftRight L).d (m + 1) (m + 2) ≫ 𝟙 (L.X (m + 1))
          rw [shiftRight_d_succ L m]
          erw [Preadditive.neg_comp, Category.id_comp, Category.comp_id]
        comm₂₃ := by
          change 𝟙 (L.X (m + 1)) ≫ L.d (m + 1) (m + 2) =
            (shiftRight L).d (m + 2) (m + 3) ≫ (-𝟙 (L.X (m + 2)))
          rw [shiftRight_d_succ L (m + 1)]
          erw [Category.id_comp, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
            Category.comp_id] }
    inv :=
      { τ₁ := -𝟙 (L.X m), τ₂ := 𝟙 (L.X (m + 1)), τ₃ := -𝟙 (L.X (m + 2))
        comm₁₂ := by
          change (-𝟙 (L.X m)) ≫ (shiftRight L).d (m + 1) (m + 2) =
            L.d m (m + 1) ≫ 𝟙 (L.X (m + 1))
          rw [shiftRight_d_succ L m]
          erw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp,
            Category.comp_id]
        comm₂₃ := by
          change 𝟙 (L.X (m + 1)) ≫ (shiftRight L).d (m + 2) (m + 3) =
            L.d (m + 1) (m + 2) ≫ (-𝟙 (L.X (m + 2)))
          rw [shiftRight_d_succ L (m + 1)]
          erw [Category.id_comp, Preadditive.comp_neg, Category.comp_id] }
    hom_inv_id := by
      ext
      · change (-𝟙 (L.X m)) ≫ (-𝟙 (L.X m)) = 𝟙 (L.X m); simp
      · change 𝟙 (L.X (m + 1)) ≫ 𝟙 (L.X (m + 1)) = 𝟙 (L.X (m + 1)); simp
      · change (-𝟙 (L.X (m + 2))) ≫ (-𝟙 (L.X (m + 2))) = 𝟙 (L.X (m + 2)); simp
    inv_hom_id := by
      ext
      · change (-𝟙 (L.X m)) ≫ (-𝟙 (L.X m)) = 𝟙 (L.X m); simp
      · change 𝟙 (L.X (m + 1)) ≫ 𝟙 (L.X (m + 1)) = 𝟙 (L.X (m + 1)); simp
      · change (-𝟙 (L.X (m + 2))) ≫ (-𝟙 (L.X (m + 2))) = 𝟙 (L.X (m + 2)); simp }

/-- Canonical isomorphism `H^{n+1}(shiftRight L) ≅ H^n(L)` induced by `𝟙 (L.X n)` on cycles. -/
private noncomputable def shiftRightHomologyIso {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) (n : ℕ) :
    (shiftRight L).homology (n + 1) ≅ L.homology n := by
  cases n with
  | zero =>
    have hπ1 : IsIso ((shiftRight L).homologyπ 1) := shiftRight_isIso_homologyπ_one L
    have hcyc : (shiftRight L).cycles 1 ≅ L.cycles 0 := by
      have hlim1 : IsLimit (KernelFork.ofι ((shiftRight L).iCycles 1 : _ ⟶ L.X 0) (by
          have h := (shiftRight L).iCycles_d 1 2
          rw [shiftRight_d_succ L 0] at h
          have h' : ((shiftRight L).iCycles 1 : (shiftRight L).cycles 1 ⟶ L.X 0) ≫ (-L.d 0 1) = 0 := h
          erw [Preadditive.comp_neg, neg_eq_zero] at h'
          exact h')) := by
        refine KernelFork.IsLimit.ofι _ _
          (fun {T} k hk => (shiftRight L).liftCycles (k : T ⟶ (shiftRight L).X 1) 2 (by simp) (by
            rw [shiftRight_d_succ L 0]
            have h' : k ≫ (-L.d 0 1) = 0 := by erw [Preadditive.comp_neg, hk, neg_zero]
            exact h'))
          (fun {T} k hk => (shiftRight L).liftCycles_i (k : T ⟶ (shiftRight L).X 1) 2 (by simp) _)
          (fun {T} k hk m hm => by
            apply (cancel_mono ((shiftRight L).iCycles 1)).mp
            rw [hm, (shiftRight L).liftCycles_i])
      exact IsLimit.conePointUniqueUpToIso hlim1 (L.cyclesIsKernel 0 1 (by simp))
    exact (asIso ((shiftRight L).homologyπ 1)).symm ≪≫ hcyc ≪≫ CochainComplex.isoHomologyπ₀ L
  | succ m =>
    exact ShortComplex.homologyMapIso
      ((shiftRight L).isoSc' (m + 1) (m + 2) (m + 3) (by simp) (by simp) ≪≫
        shiftRightScIso L m ≪≫
        (L.isoSc' m (m + 1) (m + 2) (by simp) (by simp)).symm)

private lemma shiftRightHomologyIso_comp {D : Type u} [Category.{v} D] [Abelian D]
    (L : CochainComplex D ℕ) (n : ℕ) {R : D} (x : R ⟶ L.X n) (hx : x ≫ L.d n (n + 1) = 0) :
    (shiftRight L).liftCycles (x : R ⟶ (shiftRight L).X (n + 1)) (n + 2) (by simp) (by
        rw [shiftRight_d_succ L n]
        have h' : x ≫ (-L.d n (n + 1)) = 0 := by rw [Preadditive.comp_neg, hx, neg_zero]
        exact h') ≫
      (shiftRight L).homologyπ (n + 1) ≫ (shiftRightHomologyIso L n).hom =
    L.liftCycles x (n + 1) (by simp) hx ≫ L.homologyπ n := by
  cases n with
  | zero =>
    have := shiftRight_isIso_homologyπ_one L
    dsimp [shiftRightHomologyIso]
    rw [← Category.assoc]
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc]
    change (_ ≫ _) ≫ L.homologyπ 0 = L.liftCycles x 1 (by simp) hx ≫ L.homologyπ 0
    congr 1
    apply (cancel_mono (L.iCycles 0)).mp
    erw [Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
  | succ m =>
    dsimp only [shiftRightHomologyIso]
    let e := (shiftRight L).isoSc' (m + 1) (m + 2) (m + 3) (by simp) (by simp) ≪≫
      shiftRightScIso L m ≪≫
      (L.isoSc' m (m + 1) (m + 2) (by simp) (by simp)).symm
    have hnat : ((shiftRight L).sc (m + 2)).homologyπ ≫ ShortComplex.homologyMap e.hom =
        ShortComplex.cyclesMap e.hom ≫ (L.sc (m + 1)).homologyπ :=
      ShortComplex.homologyπ_naturality e.hom
    erw [hnat, ← Category.assoc]
    congr 1
    apply (cancel_mono (L.iCycles (m + 1))).mp
    erw [Category.assoc]
    change (shiftRight L).liftCycles (x : R ⟶ (shiftRight L).X (m + 2)) (m + 3) (by simp) _ ≫
        ShortComplex.cyclesMap e.hom ≫ (L.sc (m + 1)).iCycles =
      L.liftCycles x (m + 2) (by simp) hx ≫ L.iCycles (m + 1)
    erw [ShortComplex.cyclesMap_i, HomologicalComplex.liftCycles_i]
    have hτ2 : e.hom.τ₂ = 𝟙 (L.X (m + 1)) := by
      change ((shiftRight L).isoSc' (m + 1) (m + 2) (m + 3) (by simp) (by simp)).hom.τ₂ ≫
          (shiftRightScIso L m).hom.τ₂ ≫
          ((L.isoSc' m (m + 1) (m + 2) (by simp) (by simp)).symm).hom.τ₂ = 𝟙 (L.X (m + 1))
      simp [shiftRightScIso, HomologicalComplex.isoSc']
      erw [Category.id_comp, Category.id_comp]
    change (shiftRight L).liftCycles (x : R ⟶ (shiftRight L).X (m + 2)) (m + 3) (by simp) _ ≫
        (shiftRight L).iCycles (m + 2) ≫ e.hom.τ₂ = x
    erw [hτ2, Category.comp_id, HomologicalComplex.liftCycles_i]

/-- Shifted mapping cone `Cone(q)[-1]` in `CochainComplex D ℕ`: degree `n` is `K.X n ⊞ (shiftRight L).X n`. -/
private noncomputable def shiftedConeObj {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (_ : K ⟶ L) (n : ℕ) : D :=
  K.X n ⊞ (shiftRight L).X n

private noncomputable def shiftedConeDiff {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) (n : ℕ) :
    shiftedConeObj q n ⟶ shiftedConeObj q (n + 1) :=
  biprod.desc
    (biprod.lift (K.d n (n + 1)) (q.f n : K.X n ⟶ (shiftRight L).X (n + 1)))
    (biprod.lift 0 ((shiftRight L).d n (n + 1)))

private noncomputable def shiftedCone {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) : CochainComplex D ℕ :=
  CochainComplex.of (shiftedConeObj q) (shiftedConeDiff q) (fun n => by
    dsimp only [shiftedConeDiff, shiftedConeObj]
    apply biprod.hom_ext'
    · erw [biprod.inl_desc_assoc, biprod.lift_desc, comp_zero]
      apply biprod.hom_ext
      · erw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.lift_fst, biprod.lift_fst,
          K.d_comp_d, comp_zero, add_zero, zero_comp]
      · erw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.lift_snd, biprod.lift_snd,
          zero_comp]
        rw [shiftRight_d_succ L n]
        have h : K.d n (n + 1) ≫ q.f (n + 1) + q.f n ≫ (-L.d n (n + 1)) = 0 := by
          rw [Preadditive.comp_neg, q.comm n (n + 1), add_neg_cancel]
        exact h
    · erw [biprod.inr_desc_assoc, biprod.lift_desc, zero_comp, zero_add, comp_zero]
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, comp_zero, zero_comp]
      · rw [Category.assoc, biprod.lift_snd, zero_comp]
        exact (shiftRight L).d_comp_d n (n + 1) (n + 2))

private lemma shiftedCone_d {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) (n : ℕ) :
    (shiftedCone q).d n (n + 1) = shiftedConeDiff q n :=
  CochainComplex.of_d (shiftedConeObj q) (shiftedConeDiff q) n

private noncomputable def shiftedConeInl {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) : shiftRight L ⟶ shiftedCone q where
  f n := biprod.inr
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    change (biprod.inr : (shiftRight L).X i ⟶ shiftedConeObj q i) ≫ (shiftedCone q).d i (i + 1) =
      (shiftRight L).d i (i + 1) ≫ (biprod.inr : (shiftRight L).X (i + 1) ⟶ shiftedConeObj q (i + 1))
    rw [shiftedCone_d q i]
    dsimp only [shiftedConeDiff, shiftedConeObj]
    apply biprod.hom_ext
    · erw [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.assoc, biprod.inr_fst,
        comp_zero]
    · erw [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.assoc, biprod.inr_snd,
        Category.comp_id]

private noncomputable def shiftedConeProj {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) : shiftedCone q ⟶ K where
  f n := biprod.fst
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    change (biprod.fst : shiftedConeObj q i ⟶ K.X i) ≫ K.d i (i + 1) =
      (shiftedCone q).d i (i + 1) ≫ (biprod.fst : shiftedConeObj q (i + 1) ⟶ K.X (i + 1))
    rw [shiftedCone_d q i]
    dsimp only [shiftedConeDiff, shiftedConeObj]
    apply biprod.hom_ext'
    · erw [biprod.inl_fst_assoc, biprod.inl_desc_assoc, biprod.lift_fst]
    · erw [biprod.inr_fst_assoc, zero_comp, biprod.inr_desc_assoc, biprod.lift_fst]

private lemma shiftedCone_inl_proj {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) :
    shiftedConeInl q ≫ shiftedConeProj q = 0 := by
  ext n; exact biprod.inr_fst

private noncomputable def shiftedConeShortComplex {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) : ShortComplex (CochainComplex D ℕ) :=
  ShortComplex.mk (shiftedConeInl q) (shiftedConeProj q) (shiftedCone_inl_proj q)

private lemma shiftedCone_shortExact {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) :
    (shiftedConeShortComplex q).ShortExact :=
  shortExact_of_degreewise_splitting (shiftedConeShortComplex q) fun n =>
    biprodSplitting' (K.X n) ((shiftRight L).X n)

/-- Connecting homomorphism of `0 → shiftRight L → shiftedCone q → K → 0` equals `H^n(q)` up to `shiftRightHomologyIso`. -/
private lemma shiftedCone_δ_eq {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) (n : ℕ) :
    ((shiftedCone_shortExact q).δ n (n + 1) (by simp) :
        K.homology n ⟶ (shiftRight L).homology (n + 1)) ≫
      (shiftRightHomologyIso L n).hom =
      HomologicalComplex.homologyMap q n := by
  apply (cancel_epi (K.homologyπ n)).mp
  erw [← Category.assoc]
  have hδ := (shiftedCone_shortExact q).δ_eq n (n + 1) (by simp)
    (K.iCycles n) (K.iCycles_d n (n + 1))
    (K.iCycles n ≫ (biprod.inl : K.X n ⟶ shiftedConeObj q n))
    (by erw [Category.assoc, biprod.inl_fst, Category.comp_id])
    (K.iCycles n ≫ (q.f n : K.X n ⟶ (shiftRight L).X (n + 1))) (by
      change (K.iCycles n ≫ (q.f n : K.X n ⟶ (shiftRight L).X (n + 1))) ≫
          (biprod.inr : (shiftRight L).X (n + 1) ⟶ shiftedConeObj q (n + 1)) =
        (K.iCycles n ≫ (biprod.inl : K.X n ⟶ shiftedConeObj q n)) ≫ (shiftedCone q).d n (n + 1)
      rw [shiftedCone_d q n]
      dsimp only [shiftedConeDiff, shiftedConeObj]
      erw [Category.assoc, Category.assoc, biprod.inl_desc]
      apply biprod.hom_ext
      · erw [Category.assoc, Category.assoc, biprod.inr_fst, comp_zero, comp_zero,
          Category.assoc, biprod.lift_fst, K.iCycles_d n (n + 1)]
      · erw [Category.assoc, Category.assoc, biprod.inr_snd, Category.comp_id,
          Category.assoc, biprod.lift_snd])
    (n + 2) (by simp)
  have hlift_id : K.liftCycles (K.iCycles n) (n + 1) (by simp) (K.iCycles_d n (n + 1)) =
      𝟙 (K.cycles n) := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [HomologicalComplex.liftCycles_i, Category.id_comp]
  dsimp only [shiftedConeShortComplex] at hδ
  rw [hlift_id, Category.id_comp] at hδ
  erw [hδ, Category.assoc]
  have hq_d : (K.iCycles n ≫ q.f n) ≫ L.d n (n + 1) = 0 := by
    rw [Category.assoc, q.comm n (n + 1), ← Category.assoc, K.iCycles_d n (n + 1), zero_comp]
  erw [shiftRightHomologyIso_comp L n (K.iCycles n ≫ q.f n) hq_d]
  rw [HomologicalComplex.homologyπ_naturality]
  congr 1

/-- If `q : K ⟶ L` is a quasi-isomorphism, then `shiftedCone q` is exact (acyclic) in all degrees. -/
private lemma shiftedCone_exact_of_quasiIso {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℕ} (q : K ⟶ L) (hq : IsQuasiIso q) :
    ∀ n, IsZero ((shiftedCone q).homology n) := by
  intro n
  have hδ_iso : ∀ k, IsIso ((shiftedCone_shortExact q).δ k (k + 1) (by simp)) := fun k => by
    have hq_k : IsIso (HomologicalComplex.homologyMap q k) := hq k
    have h := shiftedCone_δ_eq q k
    have heq : (shiftedCone_shortExact q).δ k (k + 1) (by simp) =
        HomologicalComplex.homologyMap q k ≫ (shiftRightHomologyIso L k).inv := by
      erw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hq_k (Iso.isIso_inv _)
  cases n with
  | zero =>
    have h0_shift : IsZero ((shiftRight L).homology 0) := by
      apply (ShortComplex.exact_iff_isZero_homology _).mp
      apply ShortComplex.exact_of_isZero_X₂
      exact isZero_zero D
    have hδ0 : IsIso ((shiftedCone_shortExact q).δ 0 1 (by simp)) := hδ_iso 0
    have hex2 := (shiftedCone_shortExact q).homology_exact₂ 0
    have hproj0 : HomologicalComplex.homologyMap (shiftedConeShortComplex q).g 0 = 0 :=
      (cancel_mono ((shiftedCone_shortExact q).δ 0 1 (by simp))).mp (by
        rw [zero_comp]; exact (shiftedCone_shortExact q).comp_δ 0 1 (by simp))
    exact hex2.isZero_X₂ (h0_shift.eq_of_src _ _) hproj0
  | succ m =>
    have hδm : IsIso ((shiftedCone_shortExact q).δ m (m + 1) (by simp)) := hδ_iso m
    have hδm1 : IsIso ((shiftedCone_shortExact q).δ (m + 1) (m + 2) (by simp)) := hδ_iso (m + 1)
    have hex2 := (shiftedCone_shortExact q).homology_exact₂ (m + 1)
    have hinl0 : HomologicalComplex.homologyMap (shiftedConeShortComplex q).f (m + 1) = 0 :=
      (cancel_epi ((shiftedCone_shortExact q).δ m (m + 1) (by simp))).mp (by
        rw [comp_zero]; exact (shiftedCone_shortExact q).δ_comp m (m + 1) (by simp))
    have hproj0 : HomologicalComplex.homologyMap (shiftedConeShortComplex q).g (m + 1) = 0 :=
      (cancel_mono ((shiftedCone_shortExact q).δ (m + 1) (m + 2) (by simp))).mp (by
        rw [zero_comp]; exact (shiftedCone_shortExact q).comp_δ (m + 1) (m + 2) (by simp))
    exact hex2.isZero_X₂ hinl0 hproj0

/-- Canonical isomorphism `F(shiftRight L) ≅ shiftRight (F(L))` for any additive functor `F`. -/
private noncomputable def mapShiftRightIso (F : B ⥤ C) [F.Additive]
    (L : CochainComplex B ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftRight L) ≅
      shiftRight ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => match n with
      | 0 => F.mapZeroObject
      | m + 1 => Iso.refl (F.obj (L.X m)))
    (fun i j hij => by
      obtain rfl : j = i + 1 := hij.symm
      cases i with
      | zero =>
        change F.mapZeroObject.hom ≫ (shiftRight ((F.mapHomologicalComplex _).obj L)).d 0 1 =
          F.map ((shiftRight L).d 0 1) ≫ 𝟙 _
        simp [shiftRight_d_zero]; exact comp_zero
      | succ m =>
        change 𝟙 _ ≫ (shiftRight ((F.mapHomologicalComplex _).obj L)).d (m + 1) (m + 2) =
          F.map ((shiftRight L).d (m + 1) (m + 2)) ≫ 𝟙 _
        rw [shiftRight_d_succ, shiftRight_d_succ]
        erw [F.map_neg, Category.id_comp, Category.comp_id]
        rfl)

/-- **Acyclic Resolution Lemma**: A left-exact additive functor `F : B ⥤ C` preserves
quasi-isomorphisms between `ℕ`-indexed cochain complexes of `F`-acyclic objects. -/
private lemma acyclic_quasiIso_preserved [EnoughInjectives B]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    {K L : CochainComplex B ℕ}
    (hK : ∀ n, IsFAcyclic F (K.X n)) (hL : ∀ n, IsFAcyclic F (L.X n))
    (q : K ⟶ L) (hq : IsQuasiIso q) :
    IsQuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) := by
  have hCone_ac : ∀ n, IsFAcyclic F ((shiftedCone q).X n) := fun n => by
    change IsFAcyclic F (K.X n ⊞ (shiftRight L).X n)
    refine isFAcyclic_biprod F (hK n) ?_
    cases n with
    | zero => exact isFAcyclic_zero F
    | succ m => exact hL m
  have hCone_ex : ∀ n, IsZero ((shiftedCone q).homology n) :=
    shiftedCone_exact_of_quasiIso q hq
  have hFCone_ex : ∀ n, IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftedCone q)).homology n) :=
    exact_map_of_exact_acyclic F (shiftedCone q) hCone_ac hCone_ex
  let Ff := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (shiftedConeInl q)
  let Fg := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (shiftedConeProj q)
  have hFfg : Ff ≫ Fg = 0 := by
    rw [← Functor.map_comp, shiftedCone_inl_proj, Functor.map_zero]
  let FS := ShortComplex.mk Ff Fg hFfg
  have hFS_se : FS.ShortExact :=
    shortExact_of_degreewise_splitting FS fun n =>
      (biprodSplitting' (K.X n) ((shiftRight L).X n)).map F
  intro n
  let FK := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let FL := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
  let Fq := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map q
  have hδ_iso : IsIso (hFS_se.δ n (n + 1) (by simp)) := by
    have hex1 := hFS_se.homology_exact₁ n (n + 1) (by simp)
    have hex3 := hFS_se.homology_exact₃ n (n + 1) (by simp)
    have hmono : Mono (hFS_se.δ n (n + 1) (by simp)) :=
      hex3.mono_g ((hFCone_ex n).eq_of_src _ _)
    have hepi : Epi (hFS_se.δ n (n + 1) (by simp)) :=
      hex1.epi_f ((hFCone_ex (n + 1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have hδ_comp :
      hFS_se.δ n (n + 1) (by simp) ≫
        HomologicalComplex.homologyMap (mapShiftRightIso F L).hom (n + 1) ≫
        (shiftRightHomologyIso FL n).hom =
      HomologicalComplex.homologyMap Fq n := by
    apply (cancel_epi (FK.homologyπ n)).mp
    rw [← Category.assoc, ← Category.assoc]
    have hx2 :
        (FK.iCycles n ≫ (F.map (biprod.inl : K.X n ⟶ shiftedConeObj q n) :
          FK.X n ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftedCone q)).X n)) ≫
        Fg.f n = FK.iCycles n := by
      have h1 : F.map (biprod.inl : K.X n ⟶ K.X n ⊞ (shiftRight L).X n) ≫
          F.map (biprod.fst : K.X n ⊞ (shiftRight L).X n ⟶ K.X n) = 𝟙 (F.obj (K.X n)) := by
        rw [← F.map_comp, biprod.inl_fst, F.map_id]
      erw [Category.assoc, h1, Category.comp_id]
    have hx1 :
        (FK.iCycles n ≫ (F.map (q.f n : K.X n ⟶ (shiftRight L).X (n + 1)) :
          FK.X n ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftRight L)).X (n + 1))) ≫
        Ff.f (n + 1) =
        (FK.iCycles n ≫ (F.map (biprod.inl : K.X n ⟶ shiftedConeObj q n) :
          FK.X n ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftedCone q)).X n)) ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftedCone q)).d n (n + 1) := by
      have hstepB : (biprod.inl : K.X n ⟶ shiftedConeObj q n) ≫ (shiftedCone q).d n (n + 1) =
          K.d n (n + 1) ≫ (biprod.inl : K.X (n + 1) ⟶ shiftedConeObj q (n + 1)) +
          (q.f n : K.X n ⟶ (shiftRight L).X (n + 1)) ≫
            (biprod.inr : (shiftRight L).X (n + 1) ⟶ shiftedConeObj q (n + 1)) := by
        rw [shiftedCone_d q n]
        dsimp only [shiftedConeDiff, shiftedConeObj]
        erw [biprod.inl_desc]
        apply biprod.hom_ext
        · erw [biprod.lift_fst, Preadditive.add_comp, Category.assoc, biprod.inl_fst,
            Category.comp_id, Category.assoc, biprod.inr_fst, comp_zero, add_zero]
        · erw [biprod.lift_snd, Preadditive.add_comp, Category.assoc, biprod.inl_snd,
            comp_zero, zero_add, Category.assoc, biprod.inr_snd, Category.comp_id]
      have hstep := congrArg F.map hstepB
      erw [F.map_comp, F.map_add, F.map_comp, F.map_comp] at hstep
      change (FK.iCycles n ≫ F.map (q.f n : K.X n ⟶ (shiftRight L).X (n + 1))) ≫
          F.map (biprod.inr : (shiftRight L).X (n + 1) ⟶ shiftedConeObj q (n + 1)) =
        (FK.iCycles n ≫ F.map (biprod.inl : K.X n ⟶ shiftedConeObj q n)) ≫
          F.map ((shiftedCone q).d n (n + 1))
      have h0 : (FK.iCycles n : FK.cycles n ⟶ F.obj (K.X n)) ≫ F.map (K.d n (n + 1)) = 0 :=
        FK.iCycles_d n (n + 1)
      erw [Category.assoc, Category.assoc, hstep, Preadditive.comp_add, ← Category.assoc,
        ← Category.assoc, h0, zero_comp, zero_add]
    have hδ := hFS_se.δ_eq n (n + 1) (by simp)
      (FK.iCycles n) (FK.iCycles_d n (n + 1))
      (FK.iCycles n ≫ (F.map (biprod.inl : K.X n ⟶ shiftedConeObj q n) :
        FK.X n ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftedCone q)).X n)) hx2
      (FK.iCycles n ≫ (F.map (q.f n : K.X n ⟶ (shiftRight L).X (n + 1)) :
        FK.X n ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftRight L)).X (n + 1))) hx1
      (n + 2) (by simp)
    have hlift_id : FK.liftCycles (FK.iCycles n) (n + 1) (by simp) (FK.iCycles_d n (n + 1)) =
        𝟙 (FK.cycles n) := by
      apply (cancel_mono (FK.iCycles n)).mp
      rw [HomologicalComplex.liftCycles_i, Category.id_comp]
    rw [hlift_id, Category.id_comp] at hδ
    rw [hδ, Category.assoc, Category.assoc, HomologicalComplex.homologyπ_naturality_assoc]
    have hFq_d : (FK.iCycles n ≫ Fq.f n) ≫ FL.d n (n + 1) = 0 := by
      rw [Category.assoc, Fq.comm n (n + 1), ← Category.assoc, FK.iCycles_d n (n + 1), zero_comp]
    have hcyc_map :
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftRight L)).liftCycles
            (FK.iCycles n ≫ (F.map (q.f n : K.X n ⟶ (shiftRight L).X (n + 1)) :
              FK.X n ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftRight L)).X (n + 1)))
            (n + 2) (by simp) (by
          change (FK.iCycles n ≫ F.map (q.f n)) ≫ F.map ((shiftRight L).d (n + 1) (n + 2)) = 0
          erw [shiftRight_d_succ L n, F.map_neg, Preadditive.comp_neg]
          exact neg_eq_zero.mpr hFq_d) ≫
          HomologicalComplex.cyclesMap (mapShiftRightIso F L).hom (n + 1) =
        (shiftRight FL).liftCycles
            ((FK.iCycles n ≫ Fq.f n : FK.cycles n ⟶ FL.X n) : FK.cycles n ⟶ (shiftRight FL).X (n + 1))
            (n + 2) (by simp) (by
          rw [shiftRight_d_succ FL n]
          have h : (FK.iCycles n ≫ Fq.f n) ≫ (-FL.d n (n + 1)) = 0 := by
            erw [Preadditive.comp_neg, hFq_d, neg_zero]
          exact h) := by
      apply (cancel_mono ((shiftRight FL).iCycles (n + 1))).mp
      erw [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
        HomologicalComplex.liftCycles_i]
      change (FK.iCycles n ≫ F.map (q.f n)) ≫ 𝟙 _ = FK.iCycles n ≫ F.map (q.f n)
      rw [Category.comp_id]
    erw [← Category.assoc _ (HomologicalComplex.cyclesMap _ _), hcyc_map]
    erw [shiftRightHomologyIso_comp FL n (FK.iCycles n ≫ Fq.f n) hFq_d]
    rw [HomologicalComplex.homologyπ_naturality]
    congr 1
  rw [← hδ_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hδ_iso
    (@IsIso.comp_isIso _ _ _ _ _ _ _
      (inferInstanceAs (IsIso (HomologicalComplex.homologyMapIso (mapShiftRightIso F L) (n + 1)).hom))
      (Iso.isIso_hom _))

end AcyclicResolution


/-! ### Section 4: First Edge Morphism `e₁` and Main Assembly -/

section FirstEdge

variable {A B C : Type u}
  [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Abelian A] [Abelian B] [Abelian C]

private lemma isFAcyclic_of_injective [EnoughInjectives B] (F : B ⥤ C) [F.Additive]
    (Y : B) [Injective Y] : IsFAcyclic F Y := by
  intro p hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  exact Functor.isZero_rightDerived_obj_injective_succ F m Y

private lemma isIso_homologyMap_F_q [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hGF : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
    {X : A} (I : InjectiveResolution X)
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n))
    (q : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ K)
    (hq : IsQuasiIso q) (p : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) :=
  acyclic_quasiIso_preserved F
    (fun n => by
      have : Injective (I.cocomplex.X n) := I.injective n
      exact hGF (I.cocomplex.X n))
    (fun n => by
      have : Injective (K.X n) := hK n
      exact isFAcyclic_of_injective F (K.X n))
    q hq p

private lemma gResMap_d0 (G : A ⥤ B) [G.Additive] {X : A} (I : InjectiveResolution X)
    {K : CochainComplex B ℕ}
    (q : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ K) :
    (G.map (I.ι.f 0) ≫ q.f 0) ≫ K.d 0 1 = 0 := by
  erw [Category.assoc, q.comm 0 1]
  change G.map (I.ι.f 0) ≫ G.map (I.cocomplex.d 0 1) ≫ q.f 1 = 0
  erw [← Category.assoc, ← G.map_comp]
  have h0 : I.ι.f 0 ≫ I.cocomplex.d 0 1 = 0 := by
    have hc := I.ι.comm 0 1
    simp at hc
    exact hc.trans zero_comp
  erw [h0, G.map_zero, zero_comp]

private lemma isIso_homologyMap_F_q_zero
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    {M N : CochainComplex B ℕ} (q : M ⟶ N) (hq : IsQuasiIso q) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) 0) := by
  let SM := M.sc 0
  let SN := N.sc 0
  let φ : SM ⟶ SN := (HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) 0).map q
  have hq0 : IsIso (ShortComplex.homologyMap φ) := hq 0
  have hMπ : IsIso SM.homologyπ := inferInstanceAs (IsIso M.isoHomologyπ₀.hom)
  have hNπ : IsIso SN.homologyπ := inferInstanceAs (IsIso N.isoHomologyπ₀.hom)
  have hcyc_q : IsIso (ShortComplex.cyclesMap φ) := by
    have hnat : SM.homologyπ ≫ ShortComplex.homologyMap φ =
        ShortComplex.cyclesMap φ ≫ SN.homologyπ := ShortComplex.homologyπ_naturality φ
    have heq : ShortComplex.cyclesMap φ =
        SM.homologyπ ≫ ShortComplex.homologyMap φ ≫ inv SN.homologyπ := by
      rw [← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hMπ
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hq0 (IsIso.inv_isIso))
  have hFcyc_nat : (cyclesPreservesIso F SM).hom ≫
      ShortComplex.cyclesMap (F.mapShortComplex.map φ) =
      F.map (ShortComplex.cyclesMap φ) ≫ (cyclesPreservesIso F SN).hom := by
    apply ShortComplex.cycles_ext
    erw [Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
      cyclesPreservesIso_hom_iCycles, Category.assoc, cyclesPreservesIso_hom_iCycles,
      ← F.map_comp, ← F.map_comp, ShortComplex.cyclesMap_i]
  have hFcyc_iso : IsIso (ShortComplex.cyclesMap (F.mapShortComplex.map φ)) := by
    have heq : ShortComplex.cyclesMap (F.mapShortComplex.map φ) =
        (cyclesPreservesIso F SM).inv ≫ F.map (ShortComplex.cyclesMap φ) ≫
          (cyclesPreservesIso F SN).hom := by
      rw [← hFcyc_nat, Iso.inv_hom_id_assoc]
    rw [heq]
    have : IsIso (F.map (ShortComplex.cyclesMap φ)) := Functor.map_isIso F _
    infer_instance
  let FM : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj M
  let FN : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj N
  have hFMπ : IsIso (F.mapShortComplex.obj SM).homologyπ :=
    inferInstanceAs (IsIso FM.isoHomologyπ₀.hom)
  have hFNπ : IsIso (F.mapShortComplex.obj SN).homologyπ :=
    inferInstanceAs (IsIso FN.isoHomologyπ₀.hom)
  have hnatF : (F.mapShortComplex.obj SM).homologyπ ≫
      ShortComplex.homologyMap (F.mapShortComplex.map φ) =
      ShortComplex.cyclesMap (F.mapShortComplex.map φ) ≫
      (F.mapShortComplex.obj SN).homologyπ :=
    ShortComplex.homologyπ_naturality (F.mapShortComplex.map φ)
  have heqF : ShortComplex.homologyMap (F.mapShortComplex.map φ) =
      inv (F.mapShortComplex.obj SM).homologyπ ≫
      ShortComplex.cyclesMap (F.mapShortComplex.map φ) ≫
      (F.mapShortComplex.obj SN).homologyπ := by
    rw [← hnatF, IsIso.inv_hom_id_assoc]
  change IsIso (ShortComplex.homologyMap (F.mapShortComplex.map φ))
  rw [heqF]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ IsIso.inv_isIso
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hFcyc_iso hFNπ)

private noncomputable def edge1App [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hGF : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
    (p : ℕ) (X : A) :
    (F.rightDerived p).obj (G.obj X) ⟶ ((G ⋙ F).rightDerived p).obj X :=
  let I := injectiveResolution X
  let J := injectiveResolution (G.obj X)
  let GI := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let K := injResComplex GI
  let q := injResComplexHom GI
  let f := liftToInjComplex J K (injResComplex_injective GI)
    (G.map (I.ι.f 0) ≫ q.f 0) (gResMap_d0 G I q)
  have _ : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) :=
    isIso_homologyMap_F_q G F hGF I K (injResComplex_injective GI) q
      (injResComplex_isQuasiIso GI) p
  (isoRD J F p).hom ≫
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p ≫
    inv (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) ≫
    HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv p ≫
    (isoRD I (G ⋙ F) p).inv

private lemma edge1App_eq_of_data [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hGF : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
    (p : ℕ) (X : A)
    (I : InjectiveResolution X) (J : InjectiveResolution (G.obj X))
    (K : CochainComplex B ℕ) (hK : ∀ n, Injective (K.X n))
    (q : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ K)
    (_hq : IsQuasiIso q) (f : J.cocomplex ⟶ K)
    (hf : J.ι.f 0 ≫ f.f 0 = G.map (I.ι.f 0) ≫ q.f 0) :
    edge1App G F hGF p X ≫ (isoRD I (G ⋙ F) p).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p =
      (isoRD J F p).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p := by
  let I₀ := injectiveResolution X
  let J₀ := injectiveResolution (G.obj X)
  let GI₀ := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₀.cocomplex
  let K₀ := injResComplex GI₀
  let q₀ := injResComplexHom GI₀
  let f₀ := liftToInjComplex J₀ K₀ (injResComplex_injective GI₀)
    (G.map (I₀.ι.f 0) ≫ q₀.f 0) (gResMap_d0 G I₀ q₀)
  have _ : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q₀) p) :=
    isIso_homologyMap_F_q G F hGF I₀ K₀ (injResComplex_injective GI₀) q₀
      (injResComplex_isQuasiIso GI₀) p
  let α : I₀.cocomplex ⟶ I.cocomplex := InjectiveResolution.desc (𝟙 X) I I₀
  have hα : I₀.ι.f 0 ≫ α.f 0 = 𝟙 X ≫ I.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero (𝟙 X) I I₀
  let β : J₀.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc (𝟙 (G.obj X)) J J₀
  have hβ : J₀.ι.f 0 ≫ β.f 0 = 𝟙 (G.obj X) ≫ J.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero (𝟙 (G.obj X)) J J₀
  obtain ⟨w, hw⟩ := injResComplex_extend GI₀ K hK
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α ≫ q)
  have hfw_eq : J₀.ι.f 0 ≫ (f₀ ≫ w).f 0 = J₀.ι.f 0 ≫ (β ≫ f).f 0 := by
    change J₀.ι.f 0 ≫ f₀.f 0 ≫ w.f 0 = J₀.ι.f 0 ≫ β.f 0 ≫ f.f 0
    erw [← Category.assoc, liftToInjComplex_f_zero, Category.assoc]
    have hw0 : q₀.f 0 ≫ w.f 0 = G.map (α.f 0) ≫ q.f 0 :=
      congrArg (fun m => HomologicalComplex.Hom.f m 0) hw
    erw [hw0, ← Category.assoc, ← G.map_comp, hα, Category.id_comp]
    erw [← Category.assoc, hβ, Category.id_comp, hf]; rfl
  have hhom_fw : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (f₀ ≫ w)) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (β ≫ f)) p :=
    (F.mapHomotopy (liftToInjHomotopy J₀ K hK hfw_eq)).homologyMap_eq p
  have hFqw : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q₀) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, hw]
  have hnat_I : (isoRD I₀ (G ⋙ F) p).inv ≫ (isoRD I (G ⋙ F) p).hom =
      HomologicalComplex.homologyMap
        (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map α) p := by
    have hn := isoRD_hom_naturality (𝟙 X) I₀ I α hα (G ⋙ F) p
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hn
    rw [hn, Iso.inv_hom_id_assoc]
  have hnat_J : (isoRD J₀ F p).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) p =
      (isoRD J F p).hom := by
    have hn := isoRD_hom_naturality (𝟙 (G.obj X)) J₀ J β hβ F p
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hn
    exact hn.symm
  have hcomp_nat : HomologicalComplex.homologyMap (compComplexIso G F I₀.cocomplex).inv p ≫
      HomologicalComplex.homologyMap
        (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map α) p ≫
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p := by
    have hn := ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ F))
      (ComplexShape.up ℕ)).symm).hom.naturality α
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    have h1 : (compComplexIso G F I₀.cocomplex).inv ≫
        ((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map α ≫
        (compComplexIso G F I.cocomplex).hom =
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α) := by
      erw [hn]
      exact Iso.inv_hom_id_assoc (compComplexIso G F I₀.cocomplex) _
    rw [h1]
  have hq0_w : inv (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q₀) p) ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p := by
    rw [← hFqw, IsIso.inv_hom_id_assoc]
  have hfw_split : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f₀) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, hhom_fw]
  dsimp only [edge1App]
  change ((isoRD J₀ F p).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f₀) p ≫
      inv (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q₀) p) ≫
      HomologicalComplex.homologyMap (compComplexIso G F I₀.cocomplex).inv p ≫
      (isoRD I₀ (G ⋙ F) p).inv) ≫
      (isoRD I (G ⋙ F) p).hom ≫
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p = _
  calc _
      = (isoRD J₀ F p).hom ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f₀) p ≫
          inv (HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q₀) p) ≫
          (HomologicalComplex.homologyMap (compComplexIso G F I₀.cocomplex).inv p ≫
            ((isoRD I₀ (G ⋙ F) p).inv ≫ (isoRD I (G ⋙ F) p).hom) ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p) ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p := by
            simp only [Category.assoc]
    _ = (isoRD J₀ F p).hom ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f₀) p ≫
          (inv (HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q₀) p) ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
                ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) := by
            rw [hnat_I, hcomp_nat]
    _ = (isoRD J₀ F p).hom ≫
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f₀) p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p) := by
            rw [hq0_w]
    _ = ((isoRD J₀ F p).hom ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) p) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p := by
            rw [hfw_split, ← Category.assoc]
    _ = (isoRD J F p).hom ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p := by
            rw [hnat_J]

private noncomputable def edge1NatTrans [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hGF : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
    (p : ℕ) :
    G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p where
  app X := edge1App G F hGF p X
  naturality X Y u := by
    let I_X := injectiveResolution X
    let I_Y := injectiveResolution Y
    let J_X := injectiveResolution (G.obj X)
    let J_Y := injectiveResolution (G.obj Y)
    let GI_X := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I_X.cocomplex
    let GI_Y := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I_Y.cocomplex
    let K_X := injResComplex GI_X
    let q_X := injResComplexHom GI_X
    let f_X := liftToInjComplex J_X K_X (injResComplex_injective GI_X)
      (G.map (I_X.ι.f 0) ≫ q_X.f 0) (gResMap_d0 G I_X q_X)
    let K_Y := injResComplex GI_Y
    let q_Y := injResComplexHom GI_Y
    let f_Y := liftToInjComplex J_Y K_Y (injResComplex_injective GI_Y)
      (G.map (I_Y.ι.f 0) ≫ q_Y.f 0) (gResMap_d0 G I_Y q_Y)
    have hIso_Y : IsIso (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p) :=
      isIso_homologyMap_F_q G F hGF I_Y K_Y (injResComplex_injective GI_Y) q_Y
        (injResComplex_isQuasiIso GI_Y) p
    let α : I_X.cocomplex ⟶ I_Y.cocomplex := InjectiveResolution.desc u I_Y I_X
    have hα : I_X.ι.f 0 ≫ α.f 0 = u ≫ I_Y.ι.f 0 :=
      InjectiveResolution.desc_commutes_zero u I_Y I_X
    let β : J_X.cocomplex ⟶ J_Y.cocomplex := InjectiveResolution.desc (G.map u) J_Y J_X
    have hβ : J_X.ι.f 0 ≫ β.f 0 = G.map u ≫ J_Y.ι.f 0 :=
      InjectiveResolution.desc_commutes_zero (G.map u) J_Y J_X
    obtain ⟨w, hw⟩ := injResComplex_extend GI_X K_Y (injResComplex_injective GI_Y)
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α ≫ q_Y)
    have hfw_eq : J_X.ι.f 0 ≫ (f_X ≫ w).f 0 = J_X.ι.f 0 ≫ (β ≫ f_Y).f 0 := by
      change J_X.ι.f 0 ≫ f_X.f 0 ≫ w.f 0 = J_X.ι.f 0 ≫ β.f 0 ≫ f_Y.f 0
      erw [← Category.assoc, liftToInjComplex_f_zero, Category.assoc]
      have hw0 : q_X.f 0 ≫ w.f 0 = G.map (α.f 0) ≫ q_Y.f 0 :=
        congrArg (fun m => HomologicalComplex.Hom.f m 0) hw
      erw [hw0, ← Category.assoc, ← G.map_comp, hα, G.map_comp, Category.assoc]
      erw [← Category.assoc (J_X.ι.f 0), hβ, Category.assoc, liftToInjComplex_f_zero]
    have hfw_hom : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f_X) p ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p =
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) p ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f_Y) p := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ← Functor.map_comp, ← Functor.map_comp]
      exact (F.mapHomotopy (liftToInjHomotopy J_X K_Y (injResComplex_injective GI_Y) hfw_eq)).homologyMap_eq p
    have hqw_hom : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_X) p ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p =
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ← Functor.map_comp, ← Functor.map_comp, hw]
    have hcomp_nat : HomologicalComplex.homologyMap (compComplexIso G F I_X.cocomplex).hom p ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p =
        HomologicalComplex.homologyMap
          (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map α) p ≫
        HomologicalComplex.homologyMap (compComplexIso G F I_Y.cocomplex).hom p := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      congr 1
      exact (((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ F))
        (ComplexShape.up ℕ)).symm).hom.naturality α).symm
    have hspecX := edge1App_eq_of_data G F hGF p X I_X J_X K_X
      (injResComplex_injective GI_X) q_X (injResComplex_isQuasiIso GI_X) f_X
      (liftToInjComplex_f_zero _ _ _ _ _)
    have hspecY := edge1App_eq_of_data G F hGF p Y I_Y J_Y K_Y
      (injResComplex_injective GI_Y) q_Y (injResComplex_isQuasiIso GI_Y) f_Y
      (liftToInjComplex_f_zero _ _ _ _ _)
    apply (cancel_mono (isoRD I_Y (G ⋙ F) p).hom).mp
    apply (cancel_mono (HomologicalComplex.homologyMap
      (compComplexIso G F I_Y.cocomplex).hom p)).mp
    apply (cancel_mono (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p)).mp
    simp only [Category.assoc]
    dsimp only [Functor.comp_map]
    calc (F.rightDerived p).map (G.map u) ≫ edge1App G F hGF p Y ≫
            (isoRD I_Y (G ⋙ F) p).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I_Y.cocomplex).hom p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p
        = (F.rightDerived p).map (G.map u) ≫
            (edge1App G F hGF p Y ≫ (isoRD I_Y (G ⋙ F) p).hom ≫
              HomologicalComplex.homologyMap (compComplexIso G F I_Y.cocomplex).hom p ≫
              HomologicalComplex.homologyMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p) := rfl
      _ = ((F.rightDerived p).map (G.map u) ≫ (isoRD J_Y F p).hom) ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f_Y) p := by
            rw [hspecY, Category.assoc]
      _ = (isoRD J_X F p).hom ≫
            (HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) p ≫
              HomologicalComplex.homologyMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f_Y) p) := by
            rw [isoRD_hom_naturality (G.map u) J_X J_Y β hβ F p, Category.assoc]
      _ = ((isoRD J_X F p).hom ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f_X) p) ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p := by
            rw [← hfw_hom, Category.assoc]
      _ = edge1App G F hGF p X ≫ (isoRD I_X (G ⋙ F) p).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I_X.cocomplex).hom p ≫
            (HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_X) p ≫
              HomologicalComplex.homologyMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p) := by
            rw [← hspecX]; simp only [Category.assoc]
      _ = edge1App G F hGF p X ≫ (isoRD I_X (G ⋙ F) p).hom ≫
            (HomologicalComplex.homologyMap (compComplexIso G F I_X.cocomplex).hom p ≫
              HomologicalComplex.homologyMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
                  ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map α)) p) ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p := by
            rw [hqw_hom]; simp only [Category.assoc]
      _ = edge1App G F hGF p X ≫
            ((isoRD I_X (G ⋙ F) p).hom ≫
              HomologicalComplex.homologyMap
                (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).map α) p) ≫
            HomologicalComplex.homologyMap (compComplexIso G F I_Y.cocomplex).hom p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p := by
            rw [hcomp_nat]; simp only [Category.assoc]
      _ = edge1App G F hGF p X ≫ ((G ⋙ F).rightDerived p).map u ≫
            (isoRD I_Y (G ⋙ F) p).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G F I_Y.cocomplex).hom p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q_Y) p := by
            rw [← isoRD_hom_naturality u I_X I_Y α hα (G ⋙ F) p]; simp only [Category.assoc]

private lemma edge1NatTrans_spec [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hGF : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
    (p : ℕ) :
    IsRightDerivedEdge1 G F p (edge1NatTrans G F hGF p) :=
  fun X I J K hK q hq f hf => edge1App_eq_of_data G F hGF p X I J K hK q hq f hf

private lemma edge1_unique [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hGF : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
    (p : ℕ) {e₁ e₁' : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p}
    (he₁ : IsRightDerivedEdge1 G F p e₁) (he₁' : IsRightDerivedEdge1 G F p e₁') :
    e₁ = e₁' := by
  ext X
  let I := injectiveResolution X
  let J := injectiveResolution (G.obj X)
  let GI := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let K := injResComplex GI
  let q := injResComplexHom GI
  let f := liftToInjComplex J K (injResComplex_injective GI)
    (G.map (I.ι.f 0) ≫ q.f 0) (gResMap_d0 G I q)
  have _ : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) :=
    isIso_homologyMap_F_q G F hGF I K (injResComplex_injective GI) q
      (injResComplex_isQuasiIso GI) p
  have h1 := he₁ X I J K (injResComplex_injective GI) q (injResComplex_isQuasiIso GI) f
    (liftToInjComplex_f_zero _ _ _ _ _)
  have h2 := he₁' X I J K (injResComplex_injective GI) q (injResComplex_isQuasiIso GI) f
    (liftToInjComplex_f_zero _ _ _ _ _)
  apply (cancel_mono (isoRD I (G ⋙ F) p).hom).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    (compComplexIso G F I.cocomplex).hom p)).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p)).mp
  simp only [Category.assoc]
  exact h1.trans h2.symm

private lemma edge1_zero [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (e₁ : G ⋙ F.rightDerived 0 ⟶ (G ⋙ F).rightDerived 0)
    (he₁ : IsRightDerivedEdge1 G F 0 e₁) :
    letI : PreservesFiniteLimits (G ⋙ F) := comp_preservesFiniteLimits G F
    e₁ ≫ (G ⋙ F).rightDerivedZeroIsoSelf.hom =
      Functor.whiskerLeft G F.rightDerivedZeroIsoSelf.hom := by
  let _ : PreservesFiniteLimits (G ⋙ F) := comp_preservesFiniteLimits G F
  ext X
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  apply (cancel_epi (F.rightDerivedZeroIsoSelf.inv.app (G.obj X))).mp
  apply (cancel_mono ((G ⋙ F).rightDerivedZeroIsoSelf.inv.app X)).mp
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
    Iso.inv_hom_id_app, Category.id_comp]
  have hFinv : F.rightDerivedZeroIsoSelf.inv.app (G.obj X) = F.toRightDerivedZero.app (G.obj X) :=
    rfl
  have hFGinv : (G ⋙ F).rightDerivedZeroIsoSelf.inv.app X = (G ⋙ F).toRightDerivedZero.app X :=
    rfl
  rw [hFinv, hFGinv]
  let I := injectiveResolution X
  let J := injectiveResolution (G.obj X)
  let GI := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let K := injResComplex GI
  let q := injResComplexHom GI
  let f := liftToInjComplex J K (injResComplex_injective GI)
    (G.map (I.ι.f 0) ≫ q.f 0) (gResMap_d0 G I q)
  have _ : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) 0) :=
    isIso_homologyMap_F_q_zero F q (injResComplex_isQuasiIso GI)
  apply (cancel_mono (isoRD I (G ⋙ F) 0).hom).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    (compComplexIso G F I.cocomplex).hom 0)).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) 0)).mp
  simp only [Category.assoc]
  have hspec := he₁ X I J K (injResComplex_injective GI) q (injResComplex_isQuasiIso GI) f
    (liftToInjComplex_f_zero _ _ _ _ _)
  erw [hspec, I.toRightDerivedZero_eq (G ⋙ F), J.toRightDerivedZero_eq F]
  change (J.toRightDerivedZero' F ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homologyπ 0 ≫
      (isoRD J F 0).inv) ≫ (isoRD J F 0).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) 0 =
    (I.toRightDerivedZero' (G ⋙ F) ≫
      (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyπ 0 ≫
      (isoRD I (G ⋙ F) 0).inv) ≫ (isoRD I (G ⋙ F) 0).hom ≫
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom 0 ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) 0
  simp only [Category.assoc]
  rw [(isoRD J F 0).inv_hom_id_assoc, (isoRD I (G ⋙ F) 0).inv_hom_id_assoc]
  rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles 0)).mp
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
  have hJ : J.toRightDerivedZero' F ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).iCycles 0 =
      F.map (J.ι.f 0) := J.toRightDerivedZero'_comp_iCycles F
  have hI : I.toRightDerivedZero' (G ⋙ F) ≫
      (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).iCycles 0 =
      (G ⋙ F).map (I.ι.f 0) := I.toRightDerivedZero'_comp_iCycles (G ⋙ F)
  rw [← Category.assoc (J.toRightDerivedZero' F), hJ,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
    ← Category.assoc (I.toRightDerivedZero' (G ⋙ F)), hI]
  change F.map (J.ι.f 0) ≫ F.map (f.f 0) = F.map (G.map (I.ι.f 0)) ≫ 𝟙 _ ≫ F.map (q.f 0)
  have hf0 : J.ι.f 0 ≫ f.f 0 = G.map (I.ι.f 0) ≫ q.f 0 := liftToInjComplex_f_zero _ _ _ _ _
  rw [Category.id_comp, ← F.map_comp, hf0]
  exact F.map_comp _ _

private lemma edge1_nat_F [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) [G.Additive]
    {F F' : B ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [F'.Additive] [PreservesFiniteLimits F']
    (hGF' : ∀ (I : A) [Injective I], IsFAcyclic F' (G.obj I))
    (α : F ⟶ F') (p : ℕ)
    (e₁ : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p)
    (e₁' : G ⋙ F'.rightDerived p ⟶ (G ⋙ F').rightDerived p)
    (he₁ : IsRightDerivedEdge1 G F p e₁) (he₁' : IsRightDerivedEdge1 G F' p e₁') :
    e₁ ≫ NatTrans.rightDerived (Functor.whiskerLeft G α) p =
      Functor.whiskerLeft G (NatTrans.rightDerived α p) ≫ e₁' := by
  ext X
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  let I := injectiveResolution X
  let J := injectiveResolution (G.obj X)
  let GI := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let K := injResComplex GI
  let q := injResComplexHom GI
  let f := liftToInjComplex J K (injResComplex_injective GI)
    (G.map (I.ι.f 0) ≫ q.f 0) (gResMap_d0 G I q)
  have _ : IsIso (HomologicalComplex.homologyMap
      ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) :=
    isIso_homologyMap_F_q G F' hGF' I K (injResComplex_injective GI) q
      (injResComplex_isQuasiIso GI) p
  apply (cancel_mono (isoRD I (G ⋙ F') p).hom).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    (compComplexIso G F' I.cocomplex).hom p)).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p)).mp
  simp only [Category.assoc]
  have h1 := he₁ X I J K (injResComplex_injective GI) q (injResComplex_isQuasiIso GI) f
    (liftToInjComplex_f_zero _ _ _ _ _)
  have h2 := he₁' X I J K (injResComplex_injective GI) q (injResComplex_isQuasiIso GI) f
    (liftToInjComplex_f_zero _ _ _ _ _)
  have hα_q : HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app GI) p ≫
      HomologicalComplex.homologyMap
        ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) p := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).naturality q).symm
  have hα_f : HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app J.cocomplex) p ≫
      HomologicalComplex.homologyMap
        ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) p := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).naturality f).symm
  have hcomp := compComplexIso_whiskerLeft G α I.cocomplex
  calc e₁.app X ≫ (NatTrans.rightDerived (Functor.whiskerLeft G α) p).app X ≫
          (isoRD I (G ⋙ F') p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F' I.cocomplex).hom p ≫
          HomologicalComplex.homologyMap
            ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p
      = e₁.app X ≫ (isoRD I (G ⋙ F) p).hom ≫
          (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (Functor.whiskerLeft G α) (ComplexShape.up ℕ)).app
              I.cocomplex) p ≫
            HomologicalComplex.homologyMap (compComplexIso G F' I.cocomplex).hom p) ≫
          HomologicalComplex.homologyMap
            ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p := by
          rw [natTrans_rightDerived_app (Functor.whiskerLeft G α) I p]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = e₁.app X ≫ (isoRD I (G ⋙ F) p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
          (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app GI) p ≫
            HomologicalComplex.homologyMap
              ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp, HomologicalComplex.homologyMap_comp]
          simp only [Category.assoc]
          rfl
    _ = (e₁.app X ≫ (isoRD I (G ⋙ F) p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) p := by
          rw [hα_q]; simp only [Category.assoc]
    _ = (isoRD J F p).hom ≫
          (HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p ≫
            HomologicalComplex.homologyMap
              ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) p) := by
          erw [h1, Category.assoc]; rfl
    _ = ((isoRD J F p).hom ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app J.cocomplex) p ≫
          (isoRD J F' p).inv) ≫
          ((isoRD J F' p).hom ≫
            HomologicalComplex.homologyMap
              ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p) := by
          rw [← hα_f]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (NatTrans.rightDerived α p).app (G.obj X) ≫ e₁'.app X ≫
          (isoRD I (G ⋙ F') p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F' I.cocomplex).hom p ≫
          HomologicalComplex.homologyMap
            ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p := by
          erw [← natTrans_rightDerived_app α J p, ← h2]; rfl

private lemma edge1_nat_G [EnoughInjectives A] [EnoughInjectives B]
    {G G' : A ⥤ B} [G.Additive] [G'.Additive]
    (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (hG'F : ∀ (I : A) [Injective I], IsFAcyclic F (G'.obj I))
    (β : G ⟶ G') (p : ℕ)
    (e₁ : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p)
    (e₁' : G' ⋙ F.rightDerived p ⟶ (G' ⋙ F).rightDerived p)
    (he₁ : IsRightDerivedEdge1 G F p e₁) (he₁' : IsRightDerivedEdge1 G' F p e₁') :
    e₁ ≫ NatTrans.rightDerived (Functor.whiskerRight β F) p =
      Functor.whiskerRight β (F.rightDerived p) ≫ e₁' := by
  ext X
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app]
  let I := injectiveResolution X
  let J := injectiveResolution (G.obj X)
  let J' := injectiveResolution (G'.obj X)
  let GI := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let G'I := (G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let K := injResComplex GI
  let q := injResComplexHom GI
  let f := liftToInjComplex J K (injResComplex_injective GI)
    (G.map (I.ι.f 0) ≫ q.f 0) (gResMap_d0 G I q)
  let K' := injResComplex G'I
  let q' := injResComplexHom G'I
  let f' := liftToInjComplex J' K' (injResComplex_injective G'I)
    (G'.map (I.ι.f 0) ≫ q'.f 0) (gResMap_d0 G' I q')
  have _ : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p) :=
    isIso_homologyMap_F_q G' F hG'F I K' (injResComplex_injective G'I) q'
      (injResComplex_isQuasiIso G'I) p
  let βI : GI ⟶ G'I := (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex
  obtain ⟨w, hw⟩ := injResComplex_extend GI K' (injResComplex_injective G'I) (βI ≫ q')
  let b : J.cocomplex ⟶ J'.cocomplex := InjectiveResolution.desc (β.app X) J' J
  have hb : J.ι.f 0 ≫ b.f 0 = β.app X ≫ J'.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero (β.app X) J' J
  have hfw_eq : J.ι.f 0 ≫ (f ≫ w).f 0 = J.ι.f 0 ≫ (b ≫ f').f 0 := by
    change J.ι.f 0 ≫ f.f 0 ≫ w.f 0 = J.ι.f 0 ≫ b.f 0 ≫ f'.f 0
    erw [← Category.assoc, liftToInjComplex_f_zero, Category.assoc]
    have hw0 : q.f 0 ≫ w.f 0 = β.app (I.cocomplex.X 0) ≫ q'.f 0 :=
      congrArg (fun m => HomologicalComplex.Hom.f m 0) hw
    erw [hw0, ← Category.assoc, β.naturality (I.ι.f 0), Category.assoc]
    erw [← Category.assoc (J.ι.f 0), hb, Category.assoc, liftToInjComplex_f_zero]; rfl
  have hfw_hom : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map b) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f') p := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    exact (F.mapHomotopy (liftToInjHomotopy J K' (injResComplex_injective G'I) hfw_eq)).homologyMap_eq p
  have hqw_hom : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map βI) p ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, hw]
  have h1 := he₁ X I J K (injResComplex_injective GI) q (injResComplex_isQuasiIso GI) f
    (liftToInjComplex_f_zero _ _ _ _ _)
  have h2 := he₁' X I J' K' (injResComplex_injective G'I) q' (injResComplex_isQuasiIso G'I) f'
    (liftToInjComplex_f_zero _ _ _ _ _)
  have hcomp := compComplexIso_whiskerRight β F I.cocomplex
  apply (cancel_mono (isoRD I (G' ⋙ F) p).hom).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    (compComplexIso G' F I.cocomplex).hom p)).mp
  apply (cancel_mono (HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p)).mp
  simp only [Category.assoc]
  calc e₁.app X ≫ (NatTrans.rightDerived (Functor.whiskerRight β F) p).app X ≫
          (isoRD I (G' ⋙ F) p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G' F I.cocomplex).hom p ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p
      = e₁.app X ≫ (isoRD I (G ⋙ F) p).hom ≫
          (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (Functor.whiskerRight β F) (ComplexShape.up ℕ)).app
              I.cocomplex) p ≫
            HomologicalComplex.homologyMap (compComplexIso G' F I.cocomplex).hom p) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p := by
          rw [natTrans_rightDerived_app (Functor.whiskerRight β F) I p]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = e₁.app X ≫ (isoRD I (G ⋙ F) p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
          (HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map βI) p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p) := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp, HomologicalComplex.homologyMap_comp]
          simp only [Category.assoc]
          rfl
    _ = (e₁.app X ≫ (isoRD I (G ⋙ F) p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p := by
          rw [← hqw_hom]; simp only [Category.assoc]
    _ = (isoRD J F p).hom ≫
          (HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map w) p) := by
          erw [h1, Category.assoc]; rfl
    _ = ((isoRD J F p).hom ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map b) p) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f') p := by
          rw [hfw_hom, Category.assoc]
    _ = ((F.rightDerived p).map (β.app X) ≫ (isoRD J' F p).hom) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f') p := by
          rw [← isoRD_hom_naturality (β.app X) J J' b hb F p]
    _ = (F.rightDerived p).map (β.app X) ≫ e₁'.app X ≫
          (isoRD I (G' ⋙ F) p).hom ≫
          HomologicalComplex.homologyMap (compComplexIso G' F I.cocomplex).hom p ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q') p := by
          erw [Category.assoc, ← h2]; rfl

end FirstEdge

end OMA.P_mo_28827

theorem OMA.solution : type_of% @OMA.S_mo_28827.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B C _ _ _ _ _ F _ _
    exact ⟨fun K => ⟨OMA.P_mo_28827.injResComplex K,
        OMA.P_mo_28827.injResComplexHom K,
        OMA.P_mo_28827.injResComplex_injective K,
        OMA.P_mo_28827.injResComplex_isQuasiIso K⟩,
      fun K L q hK hL hq => OMA.P_mo_28827.acyclic_quasiIso_preserved F hK hL q hq⟩
  · intro A B C _ _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro G _ _ F _ _ hGF p
      exact ⟨OMA.P_mo_28827.edge1NatTrans G F hGF p,
        OMA.P_mo_28827.edge1NatTrans_spec G F hGF p,
        fun e₁ he₁ => OMA.P_mo_28827.edge1_unique G F hGF p he₁
          (OMA.P_mo_28827.edge1NatTrans_spec G F hGF p)⟩
    · intro G _ _ F _ _ e₁ he₁
      exact OMA.P_mo_28827.edge1_zero G F e₁ he₁
    · intro G _ _ F F' _ _ _ _ _ hGF' α p e₁ e₁' he₁ he₁'
      exact OMA.P_mo_28827.edge1_nat_F G hGF' α p e₁ e₁' he₁ he₁'
    · intro G G' _ _ _ _ F _ _ _ hG'F β p e₁ e₁' he₁ he₁'
      exact OMA.P_mo_28827.edge1_nat_G F hG'F β p e₁ e₁' he₁ he₁'
  · intro A B C _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro G _ _ F _ _ q
      exact ⟨OMA.P_mo_28827.edge2NatTrans G F q,
        OMA.P_mo_28827.edge2NatTrans_spec G F q,
        fun e₂ he₂ => OMA.P_mo_28827.edge2_unique G F q he₂
          (OMA.P_mo_28827.edge2NatTrans_spec G F q)⟩
    · intro G _ _ F _ _ e₂ he₂
      exact OMA.P_mo_28827.edge2_zero G F e₂ he₂
    · intro G _ _ F F' _ _ _ _ α q e₂ e₂' he₂ he₂'
      exact OMA.P_mo_28827.edge2_nat_F G α q e₂ e₂' he₂ he₂'
    · intro G G' _ _ _ _ F _ _ β q e₂ e₂' he₂ he₂'
      exact OMA.P_mo_28827.edge2_nat_G F β q e₂ e₂' he₂ he₂'
  · intro A' A B C _ _ _ _ _ _ _ _ _ _ U _ _ _ G' _ _ G _ _ F _ _ β q e₂' e₂ he₂' he₂
      X' I' I u hu
    exact OMA.P_mo_28827.leray_square U G' G F β q e₂' e₂ he₂' he₂ X' I' I u
