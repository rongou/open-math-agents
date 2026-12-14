import OMAStatements.S_mo_350850

/- Crux (central_projector_rectangle). For every universe u, take Z = Spec(F₂)
   with the field lifted to u, Y = W = Z ⊔ Z, and X the four copies of Z
   indexed by pairs of labels, with p and q the projections and f and g the
   folds. Let r be the global section of Z ⊔ Z equal to one on the first
   component and zero on the second. For every P : DerivedPullback p,
   Q : DerivedPullback q, F : DerivedPullback f, G : DerivedPullback g,
   e : F.functor ⋙ P.functor ≅ G.functor ⋙ Q.functor, and K : D Z, let
   E be (restrictSquare P Q F G e).app K. If a is the image under P.restrict
   of multiplication by r on F.restrict.obj K, and b is the image under
   Q.restrict of multiplication by r on G.restrict.obj K, then
   a ≫ E.hom ≫ b ≫ E.inv = (E.hom ≫ b ≫ E.inv) ≫ a. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open OMA.S_mo_350850
universe u

private theorem transportCommute {T : Type (u + 1)} [Category.{u + 1} T]
    {L R X Y : T} (l : L ≅ X) (r : R ≅ Y) (t : X ≅ Y) (s : L ≅ R)
    (a : L ⟶ L) (b : R ⟶ R) (a' : X ⟶ X) (b' : Y ⟶ Y)
    (hl : a ≫ l.hom = l.hom ≫ a') (hr : b ≫ r.hom = r.hom ≫ b')
    (hs : l.hom ≫ t.hom = s.hom ≫ r.hom)
    (hc : a' ≫ t.hom ≫ b' ≫ t.inv = (t.hom ≫ b' ≫ t.inv) ≫ a') :
    a ≫ s.hom ≫ b ≫ s.inv = (s.hom ≫ b ≫ s.inv) ≫ a := by
  have hl' : l.hom ≫ a' ≫ l.inv = a := by rw [← Category.assoc, ← hl]; simp
  have hr' : r.inv ≫ b ≫ r.hom = b' := by rw [hr]; simp
  have hs' : s.hom = l.hom ≫ t.hom ≫ r.inv := by
    rw [← Category.assoc, hs]; simp
  have hs'' : s.inv = r.hom ≫ t.inv ≫ l.inv := by
    apply (cancel_mono s.hom).mp
    rw [s.inv_hom_id, hs']
    simp
  have hli : l.inv ≫ a = a' ≫ l.inv := by
    apply (cancel_epi l.hom).mp
    simp [← Category.assoc, hl']
  have hca : a' ≫ t.hom ≫ b' ≫ t.inv ≫ l.inv =
      t.hom ≫ b' ≫ t.inv ≫ a' ≫ l.inv := by
    simpa only [Category.assoc] using congrArg (fun m => m ≫ l.inv) hc
  simp only [hs', hs'', Category.assoc, reassoc_of% hr, Iso.inv_hom_id_assoc,
    hli, reassoc_of% hl, hca]


-- Commutation is invariant under isomorphisms of cocones.
private theorem coconeCommute {A B C E : Type (u + 1)}
    [Category.{u + 1} A] [Category.{u + 1} B] [Category.{u + 1} C] [Category.{u + 1} E]
    {f : A ⥤ B} {g : A ⥤ C} {p : B ⥤ E} {q : C ⥤ E}
    (e : f ⋙ p ≅ g ⋙ q) {T : Type (u + 1)} [Category.{u + 1} T]
    (L : B ⥤ T) (R : C ⥤ T) (s : f ⋙ L ≅ g ⋙ R)
    (K : A) (a : f.obj K ⟶ f.obj K) (b : g.obj K ⟶ g.obj K)
    (hc : p.map a ≫ e.hom.app K ≫ q.map b ≫ e.inv.app K =
      (e.hom.app K ≫ q.map b ≫ e.inv.app K) ≫ p.map a)
    [ (restrictCocone e T).EssSurj ] :
    L.map a ≫ s.hom.app K ≫ R.map b ≫ s.inv.app K =
      (s.hom.app K ≫ R.map b ≫ s.inv.app K) ≫ L.map a := by
  let J : (coconeProperty f g T).FullSubcategory :=
    ⟨⟨L, R, s.hom⟩, s.isIso_hom⟩
  let H := (restrictCocone e T).objPreimage J
  let I := (coconeProperty f g T).ι.mapIso ((restrictCocone e T).objObjPreimageIso J).symm
  let l : L ≅ p ⋙ H := Comma.leftIso I
  let r : R ≅ q ⋙ H := Comma.rightIso I
  apply transportCommute (l.app _) (r.app _) (H.mapIso (e.app K)) (s.app K)
    (L.map a) (R.map b) (H.map (p.map a)) (H.map (q.map b))
  · exact l.hom.naturality a
  · exact r.hom.naturality b
  · exact NatTrans.congr_app I.hom.w K
  · change H.map (p.map a) ≫ H.map (e.hom.app K) ≫ H.map (q.map b) ≫ H.map (e.inv.app K) =
      (H.map (e.hom.app K) ≫ H.map (q.map b) ≫ H.map (e.inv.app K)) ≫ H.map (p.map a)
    simpa only [Functor.map_comp] using congrArg (fun m => H.map m) hc

private noncomputable abbrev copies (Z : Scheme.{u}) (I : Type u) := ∐ (fun _ : I => Z)

private noncomputable abbrev incl (Z : Scheme.{u}) {I : Type u} (i : I) : Z ⟶ copies Z I :=
  Sigma.ι (fun _ : I => Z) i

private noncomputable def fold (Z : Scheme.{u}) (I : Type u) : copies Z I ⟶ Z :=
  Sigma.desc (fun _ : I => 𝟙 Z)

private noncomputable def copyMap (Z : Scheme.{u}) {I J : Type u} (f : I → J) :
    copies Z I ⟶ copies Z J := Sigma.desc (fun i => incl Z (f i))

private theorem incl_fold (Z : Scheme.{u}) {I : Type u} (i : I) :
    incl Z i ≫ fold Z I = 𝟙 Z := Sigma.ι_desc _ _

private theorem incl_copyMap (Z : Scheme.{u}) {I J : Type u} (f : I → J) (i : I) :
    incl Z i ≫ copyMap Z f = incl Z (f i) := Sigma.ι_desc _ _

private abbrev Label := ULift.{u} Bool

private theorem rectangle (Z : Scheme.{u}) :
    IsPullback (copyMap Z (Prod.fst : Label.{u} × Label.{u} → Label.{u}))
      (copyMap Z (Prod.snd : Label.{u} × Label.{u} → Label.{u})) (fold Z Label.{u}) (fold Z Label.{u}) := by
  let a := coproductIsCoproduct (fun _ : Label.{u} => Z)
  let d := coproductIsCoproduct (fun _ : Label.{u} × Label.{u} => Z)
  have h : ∀ i j : Label.{u}, IsPullback (𝟙 Z) (𝟙 Z) (𝟙 Z) (𝟙 Z) :=
    fun _ _ => IsPullback.of_horiz_isIso ⟨rfl⟩
  have H := (FinitaryPreExtensive.isUniversal_finiteCoproducts a).isPullback_prod_of_isColimit
    (FinitaryPreExtensive.isUniversal_finiteCoproducts a) (fun _ => 𝟙 Z) (fun _ => 𝟙 Z)
    (fold Z Label.{u}) (fold Z Label.{u}) h _ d (incl_fold Z) (incl_fold Z)
  have hEq (f : Label.{u} × Label.{u} → Label.{u}) :
      copyMap Z f = Cofan.IsColimit.desc d (fun i => 𝟙 Z ≫ (Cofan.mk
        (copies Z Label.{u}) (incl Z)).inj (f i)) := by
    apply Limits.Sigma.hom_ext
    intro i
    rw [incl_copyMap]
    change incl Z (f i) = (Cofan.mk (copies Z (Label.{u} × Label.{u})) (incl Z)).inj i ≫ _
    rw [Cofan.IsColimit.fac d]
    simp
  rw [hEq Prod.fst, hEq Prod.snd]
  exact H

private theorem copiesNoetherian (Z : Scheme.{u}) [IsAffine Z] [IsNoetherian Z]
    (I : Type u) [Finite I] : IsNoetherian (copies Z I) := by
  let c := AlgebraicGeometry.sigmaOpenCover (fun _ : I => Z)
  letI : Finite c.I₀ := inferInstanceAs (Finite I)
  letI : ∀ i : c.I₀, IsAffine (c.X i) := fun _ => inferInstanceAs (IsAffine Z)
  exact (isNoetherian_iff_of_finite_affine_openCover (𝒰 := c)).2
    (fun _ => IsLocallyNoetherian.component_noetherian (X := Z) ⟨⊤, isAffineOpen_top Z⟩)

private noncomputable def stalk (S : Scheme.{u}) (x : S) : S.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf S ⋙ TopCat.Presheaf.stalkFunctor _ x

private theorem stalk_mono {S : Scheme.{u}} {M N : S.Modules} (m : M ⟶ N) [Mono m]
    (x : S) : Mono ((stalk S x).map m) := by
  let F : S.Modules ⥤ TopCat.Sheaf AddCommGrpCat S.toTopCat :=
    SheafOfModules.toSheaf S.ringCatSheaf
  letI : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} S.ringCatSheaf))
  haveI : Mono (F.map m) := F.map_mono m
  exact TopCat.Presheaf.stalk_mono_of_mono (F.map m) x

private theorem mono_of_stalk {S : Scheme.{u}} {M N : S.Modules} (m : M ⟶ N)
    (h : ∀ x : S, Mono ((stalk S x).map m)) : Mono m := by
  let F : S.Modules ⥤ TopCat.Sheaf AddCommGrpCat S.toTopCat :=
    SheafOfModules.toSheaf S.ringCatSheaf
  letI : F.Faithful := inferInstanceAs (SheafOfModules.toSheaf.{u} S.ringCatSheaf).Faithful
  exact F.mono_of_mono_map ((TopCat.Presheaf.mono_iff_stalk_mono (F.map m)).2 h)

private theorem monoOfIso {C V : Type*} [Category C] [Category V]
    {F G : C ⥤ V} (e : F ≅ G) {X Y : C} (m : X ⟶ Y) [Mono (G.map m)] :
    Mono (F.map m) := by
  haveI : Mono (e.hom.app X ≫ G.map m) := inferInstance
  exact mono_of_mono_fac (e.hom.naturality m)

private noncomputable def stalkPullback {S T : Scheme.{u}} (i : S ⟶ T) [IsOpenImmersion i]
    (x : S) : Scheme.Modules.pullback i ⋙ stalk S x ≅ stalk T (i x) :=
  isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback i).symm _ ≪≫
    Scheme.Modules.restrictStalkNatIso i x

private theorem immersionExact {S T : Scheme.{u}} (i : S ⟶ T) [IsOpenImmersion i] :
    (Scheme.Modules.pullback i).PreservesHomology := by
  let F := Scheme.Modules.pullback i
  haveI : F.PreservesMonomorphisms := ⟨fun m _ =>
    mono_of_stalk _ fun x => by
      let e := stalkPullback i x
      haveI := stalk_mono m (i x)
      exact monoOfIso e m⟩
  exact F.preservesHomology_of_preservesMonos_and_cokernels

-- Monomorphisms are detected on the stalks of the coproduct components.
private theorem exactOfComponents {Z T : Scheme.{u}} {I : Type u} (f : copies Z I ⟶ T)
    (hf : ∀ i : I, (Scheme.Modules.pullback (incl Z i ≫ f)).PreservesHomology) :
    (Scheme.Modules.pullback f).PreservesHomology := by
  let F := Scheme.Modules.pullback f
  haveI : F.PreservesMonomorphisms := ⟨fun m _ =>
    mono_of_stalk _ fun x => by
      obtain ⟨⟨i,z⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk (fun _ : I => Z)).surjective x
      rw [AlgebraicGeometry.sigmaMk_mk]
      let e := stalkPullback (incl Z i) z
      let c := isoWhiskerRight (Scheme.Modules.pullbackComp (incl Z i) f) (stalk Z z)
      haveI := hf i
      haveI : Mono ((Scheme.Modules.pullback (incl Z i ≫ f) ⋙ stalk Z z).map m) := by
        change Mono ((stalk Z z).map ((Scheme.Modules.pullback (incl Z i ≫ f)).map m))
        exact stalk_mono _ z
      haveI : Mono (((F ⋙ Scheme.Modules.pullback (incl Z i)) ⋙ stalk Z z).map m) :=
        monoOfIso c m
      haveI : Mono ((Scheme.Modules.pullback (incl Z i) ⋙ stalk Z z).map (F.map m)) :=
        inferInstanceAs (Mono (((F ⋙ Scheme.Modules.pullback (incl Z i)) ⋙ stalk Z z).map m))
      exact monoOfIso e.symm (F.map m)⟩
  exact F.preservesHomology_of_preservesMonos_and_cokernels

private theorem foldExact (Z : Scheme.{u}) (I : Type u) :
    (Scheme.Modules.pullback (fold Z I)).PreservesHomology := by
  apply exactOfComponents
  intro i
  rw [incl_fold]
  exact immersionExact _

private theorem copyMapExact (Z : Scheme.{u}) {I J : Type u} (f : I → J) :
    (Scheme.Modules.pullback (copyMap Z f)).PreservesHomology := by
  apply exactOfComponents
  intro i
  rw [incl_copyMap]
  exact immersionExact _

private theorem invertsQuasiIso {S T : Scheme.{u}} (f : S ⟶ T)
    [(Scheme.Modules.pullback f).PreservesHomology] :
    (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ)).IsInvertedBy
      (pullbackOnComplexes f ⋙ DerivedCategory.Q) := by
  intro K L m hm
  letI : QuasiIso m := hm
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((pullbackOnComplexes f).map m)).2 inferInstance

private noncomputable def comparisonIso {S T : Scheme.{u}} {f : S ⟶ T}
    (F : DerivedPullback f) [(Scheme.Modules.pullback f).PreservesHomology] :
    DerivedCategory.Q ⋙ F.functor ≅ pullbackOnComplexes f ⋙ DerivedCategory.Q := by
  letI := F.isDerived
  haveI : IsIso F.comparison :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts F.functor F.comparison (invertsQuasiIso f)
  exact asIso F.comparison

private noncomputable def pairFunctor {A V : Type*} [Category A] [Category V] [HasZeroMorphisms V]
    [HasBinaryBiproducts V] (L R : A ⥤ V) : A ⥤ V where
  obj X := L.obj X ⊞ R.obj X
  map f := biprod.map (L.map f) (R.map f)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp [Category.assoc]

private noncomputable def pairIso {A V : Type*} [Category A] [Category V] [HasZeroMorphisms V]
    [HasBinaryBiproducts V] {L R L' R' : A ⥤ V} (l : L ≅ L') (r : R ≅ R') :
    pairFunctor L R ≅ pairFunctor L' R' :=
  NatIso.ofComponents (fun X => biprod.mapIso (l.app X) (r.app X)) (by
    intro X Y f
    change biprod.map _ _ ≫ biprod.map _ _ = biprod.map _ _ ≫ biprod.map _ _
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc]
      change biprod.fst ≫ (L.map f ≫ l.hom.app Y) = biprod.fst ≫ (l.hom.app X ≫ L'.map f)
      rw [l.hom.naturality]
    · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc]
      change biprod.snd ≫ (R.map f ≫ r.hom.app Y) = biprod.snd ≫ (r.hom.app X ≫ R'.map f)
      rw [r.hom.naturality])

-- The shear adds the second summand to the first.
private noncomputable def shear {V : Type*} [Category V] [Preadditive V]
    [HasBinaryBiproducts V] (K : V) : (K ⊞ K) ≅ (K ⊞ K) where
  hom := 𝟙 _ + biprod.snd ≫ biprod.inl
  inv := 𝟙 _ - biprod.snd ≫ biprod.inl
  hom_inv_id := by
    simp [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]
  inv_hom_id := by
    simp [Preadditive.sub_comp, Preadditive.comp_add, Category.assoc]

private noncomputable def shearNat {A V : Type*} [Category A] [Category V] [Preadditive V]
    [HasBinaryBiproducts V] (H : A ⥤ V) : pairFunctor H H ≅ pairFunctor H H :=
  NatIso.ofComponents (fun K => shear (H.obj K)) (by
    intro K L f
    change biprod.map _ _ ≫ (shear _).hom = (shear _).hom ≫ biprod.map _ _
    simp [shear, Preadditive.comp_add, Preadditive.add_comp, Category.assoc])

private theorem shearEntries {V : Type*} [Category V] [Preadditive V]
    [HasBinaryBiproducts V] (K : V) :
    let p : (K ⊞ K) ⟶ (K ⊞ K) := biprod.map (𝟙 K) 0
    (biprod.inr ≫ (p ≫ (shear K).hom ≫ p ≫ (shear K).inv) ≫ biprod.fst = 0) ∧
    (biprod.inr ≫ (((shear K).hom ≫ p ≫ (shear K).inv) ≫ p) ≫ biprod.fst = 𝟙 K) := by
  constructor <;>
    simp [shear, biprod.map_eq, Preadditive.comp_add, Preadditive.add_comp,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]

open Opposite

private noncomputable def scalar {S : Scheme.{u}} (r : Γ(S, ⊤)) (M : S.Modules) :
    M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app U := M.smul (S.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r)
      naturality := by
        intro U V f
        let rU : Γ(S, U.unop) := S.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r
        let rV : Γ(S, V.unop) := S.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op r
        have hs : S.presheaf.map f rU = rV := by
          dsimp only [rU, rV]
          rw [← CommRingCat.comp_apply, ← Functor.map_comp]
          rfl
        change M.presheaf.map f ≫ M.smul rV = M.smul rU ≫ M.presheaf.map f
        rw [← hs]
        exact (M.map_comp_smul f.unop rU).symm }
    (fun U c x => by
      let rU : Γ(S, U.unop) := S.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r
      let c' : Γ(S, U.unop) := c
      let x' : Γ(M, U.unop) := x
      change rU • (c' • x') = c' • (rU • x')
      rw [← mul_smul, ← mul_smul, mul_comm])⟩

private theorem scalar_app {S : Scheme.{u}} (r : Γ(S, ⊤)) (M : S.Modules)
    (U : S.Opens) (x : Γ(M, U)) :
    (scalar r M).app U x = S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r • x := rfl

private theorem scalar_naturality {S : Scheme.{u}} (r : Γ(S, ⊤)) {M N : S.Modules}
    (f : M ⟶ N) : f ≫ scalar r N = scalar r M ≫ f := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp [scalar_app]

private theorem scalar_one {S : Scheme.{u}} (M : S.Modules) : scalar 1 M = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp [scalar_app]

private theorem scalar_zero {S : Scheme.{u}} (M : S.Modules) : scalar 0 M = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp [scalar_app]

private theorem pushforward_scalar {S T : Scheme.{u}} (f : S ⟶ T) (r : Γ(T, ⊤))
    (M : S.Modules) : (Scheme.Modules.pushforward f).map (scalar (f.appTop r) M) =
      scalar r ((Scheme.Modules.pushforward f).obj M) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp only [Scheme.Modules.pushforward_map_app, scalar_app]
  have h := f.naturality (homOfLE (le_top : U ≤ ⊤)).op
  have h' := CategoryTheory.congr_fun h r
  change S.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op (f.appTop r) •
    (show Γ(M, f ⁻¹ᵁ U) from x) =
      f.app U (T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) •
        (show Γ(M, f ⁻¹ᵁ U) from x)
  exact congrArg (fun t : Γ(S, f ⁻¹ᵁ U) => t • (show Γ(M, f ⁻¹ᵁ U) from x)) h'.symm

private theorem pullback_scalar {S T : Scheme.{u}} (f : S ⟶ T) (r : Γ(T, ⊤))
    (M : T.Modules) : (Scheme.Modules.pullback f).map (scalar r M) =
      scalar (f.appTop r) ((Scheme.Modules.pullback f).obj M) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_unit, a.homEquiv_unit, pushforward_scalar]
  change a.unit.app M ≫ (Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).map
    (scalar r M) = _
  rw [← a.unit.naturality]
  exact (scalar_naturality r (a.unit.app M)).symm

private noncomputable def complexScalar {S : Scheme.{u}} (r : Γ(S, ⊤))
    (K : CochainComplex S.Modules ℤ) : K ⟶ K where
  f n := scalar r (K.X n)
  comm' i j _ := (scalar_naturality r (K.d i j)).symm

private theorem pullback_complexScalar {S T : Scheme.{u}} (f : S ⟶ T) (r : Γ(T, ⊤))
    (K : CochainComplex T.Modules ℤ) : (pullbackOnComplexes f).map (complexScalar r K) =
      complexScalar (f.appTop r) ((pullbackOnComplexes f).obj K) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact pullback_scalar f r (K.X n)

-- A scalar action on complexes descends to a central action by localization.
private noncomputable def derivedScalar {S : Scheme.{u}} (r : Γ(S, ⊤)) :
    𝟭 (DerivedCategory S.Modules) ⟶ 𝟭 (DerivedCategory S.Modules) :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q (𝟭 _) (𝟭 _)
    { app K := DerivedCategory.Q.map (complexScalar r K)
      naturality := by
        intro K L f
        change DerivedCategory.Q.map f ≫ _ = _ ≫ DerivedCategory.Q.map f
        simp only [← Functor.map_comp]
        congr 1
        apply HomologicalComplex.hom_ext
        intro n
        exact scalar_naturality r (f.f n) }

private theorem derivedScalar_Q {S : Scheme.{u}} (r : Γ(S, ⊤))
    (K : CochainComplex S.Modules ℤ) :
    (derivedScalar r).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (complexScalar r K) := by
  unfold derivedScalar
  rw [Localization.liftNatTrans_app]
  simp [Localization.Lifting.iso]

private theorem derivedScalar_one {S : Scheme.{u}} (K : DerivedCategory S.Modules) :
    (derivedScalar 1).app K = 𝟙 K := by
  let e := DerivedCategory.Q.objObjPreimageIso K
  have h := (derivedScalar (S := S) 1).naturality e.hom
  change e.hom ≫ (derivedScalar (S := S) 1).app K = _ at h
  rw [derivedScalar_Q] at h
  have hC : complexScalar 1 (DerivedCategory.Q.objPreimage K) = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    exact scalar_one _
  simp only [hC, Functor.map_id, Category.id_comp] at h
  exact (cancel_epi e.hom).mp (by simpa using h)

private theorem derivedScalar_zero {S : Scheme.{u}} (K : DerivedCategory S.Modules) :
    (derivedScalar 0).app K = 0 := by
  let e := DerivedCategory.Q.objObjPreimageIso K
  have h := (derivedScalar (S := S) 0).naturality e.hom
  change e.hom ≫ (derivedScalar (S := S) 0).app K = _ at h
  rw [derivedScalar_Q] at h
  have hC : complexScalar 0 (DerivedCategory.Q.objPreimage K) = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    exact scalar_zero _
  simp only [hC, Functor.map_zero, zero_comp] at h
  exact (cancel_epi e.hom).mp (by simpa using h)

private theorem preservesDerivedScalar {S T : Scheme.{u}} {f : S ⟶ T}
    (L : DerivedCategory T.Modules ⥤ DerivedCategory S.Modules)
    (a : DerivedCategory.Q ⋙ L ≅ pullbackOnComplexes f ⋙ DerivedCategory.Q)
    (r : Γ(T, ⊤)) (K : DerivedCategory T.Modules) :
    L.map ((derivedScalar r).app K) = (derivedScalar (f.appTop r)).app (L.obj K) := by
  let K' := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  have h : L.map ((derivedScalar r).app (DerivedCategory.Q.obj K')) =
      (derivedScalar (f.appTop r)).app (L.obj (DerivedCategory.Q.obj K')) := by
    have h₁ := a.hom.naturality (complexScalar r K')
    change L.map (DerivedCategory.Q.map (complexScalar r K')) ≫ a.hom.app K' =
      a.hom.app K' ≫ DerivedCategory.Q.map ((pullbackOnComplexes f).map (complexScalar r K')) at h₁
    rw [pullback_complexScalar] at h₁
    have h₂ := (derivedScalar (f.appTop r)).naturality (a.hom.app K')
    change a.hom.app K' ≫ (derivedScalar (f.appTop r)).app
        (DerivedCategory.Q.obj ((pullbackOnComplexes f).obj K')) = _ ≫ a.hom.app K' at h₂
    rw [derivedScalar_Q] at h₂ ⊢
    exact (cancel_mono (a.hom.app K')).mp (h₁.trans h₂)
  have h₁ := congrArg (fun m => L.map m) ((derivedScalar r).naturality e.hom)
  have h₂ := (derivedScalar (f.appTop r)).naturality (L.map e.hom)
  change L.map (e.hom ≫ _) = L.map (_ ≫ e.hom) at h₁
  change L.map e.hom ≫ _ = _ ≫ L.map e.hom at h₂
  rw [Functor.map_comp, Functor.map_comp, h] at h₁
  exact (cancel_epi (L.map e.hom)).mp (h₁.trans h₂.symm)

private noncomputable def exactPullback {S T : Scheme.{u}} (f : S ⟶ T)
    [(Scheme.Modules.pullback f).PreservesHomology] :
    DerivedCategory T.Modules ⥤ DerivedCategory S.Modules :=
  Localization.lift (pullbackOnComplexes f ⋙ DerivedCategory.Q) (invertsQuasiIso f) DerivedCategory.Q

private noncomputable def exactComparison {S T : Scheme.{u}} (f : S ⟶ T)
    [(Scheme.Modules.pullback f).PreservesHomology] :
    DerivedCategory.Q ⋙ exactPullback f ≅ pullbackOnComplexes f ⋙ DerivedCategory.Q :=
  Localization.fac (pullbackOnComplexes f ⋙ DerivedCategory.Q) (invertsQuasiIso f) DerivedCategory.Q

private noncomputable def compInclFold (Z : Scheme.{u}) (b : Label.{u})
    (F : DerivedPullback (fold Z Label.{u}))
    [(Scheme.Modules.pullback (fold Z Label.{u})).PreservesHomology]
    [(Scheme.Modules.pullback (incl Z b)).PreservesHomology] :
    F.functor ⋙ exactPullback (incl Z b) ≅ 𝟭 (DerivedCategory Z.Modules) := by
  let H := exactPullback (incl Z b)
  let c := ComplexShape.up ℤ
  let e₁ := Scheme.Modules.pullbackComp (incl Z b) (fold Z Label.{u})
  let e₂ := Scheme.Modules.pullbackCongr (incl_fold Z b)
  let e₃ := Scheme.Modules.pullbackId (X := Z)
  let e : pullbackOnComplexes (fold Z Label.{u}) ⋙ pullbackOnComplexes (incl Z b) ≅ 𝟭 _ :=
    Functor.mapHomologicalComplexCompIso e₁ c ≪≫
      NatIso.mapHomologicalComplex e₂ c ≪≫
      NatIso.mapHomologicalComplex e₃ c ≪≫ Functor.mapHomologicalComplexIdIso _ c
  let Q := (DerivedCategory.Q : CochainComplex Z.Modules ℤ ⥤ DerivedCategory Z.Modules)
  let W := HomologicalComplex.quasiIso Z.Modules c
  let a : Q ⋙ (F.functor ⋙ H) ≅ Q :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (comparisonIso F) H ≪≫
      Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (pullbackOnComplexes (fold Z Label.{u})) (exactComparison (incl Z b)) ≪≫
          (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e Q ≪≫ Functor.leftUnitor Q
  exact Localization.liftNatIso Q W _ _ _ _ (a ≪≫ (Functor.rightUnitor Q).symm)

private noncomputable def observe (Z : Scheme.{u}) (b : Label.{u})
    [(Scheme.Modules.pullback (incl Z b)).PreservesHomology] :
    D (copies Z Label.{u}) ⥤ DerivedCategory Z.Modules :=
  (hasQuasicoherentCohomology (copies Z Label.{u})).ι ⋙ exactPullback (incl Z b)

private noncomputable def observeFold (Z : Scheme.{u}) (b : Label.{u})
    (F : DerivedPullback (fold Z Label.{u}))
    [(Scheme.Modules.pullback (fold Z Label.{u})).PreservesHomology]
    [(Scheme.Modules.pullback (incl Z b)).PreservesHomology] :
    F.restrict ⋙ observe Z b ≅ (hasQuasicoherentCohomology Z).ι := by
  let U := (hasQuasicoherentCohomology Z).ι
  let V := (hasQuasicoherentCohomology (copies Z Label.{u})).ι
  let H := exactPullback (incl Z b)
  calc
    F.restrict ⋙ observe Z b ≅ (F.restrict ⋙ V) ⋙ H :=
      (Functor.associator F.restrict V H).symm
    _ ≅ (U ⋙ F.functor) ⋙ H := Iso.refl _
    _ ≅ U ⋙ (F.functor ⋙ H) := Functor.associator U F.functor H
    _ ≅ U ⋙ 𝟭 _ := isoWhiskerLeft U (compInclFold Z b F)
    _ ≅ U := Functor.rightUnitor U

private noncomputable abbrev fieldRing := CommRingCat.of (ULift.{u} (ZMod 2))

private noncomputable abbrev point : Scheme.{u} := Spec fieldRing.{u}

private noncomputable def evalBool (b : Label.{u}) :
    CommRingCat.of (Polynomial (ULift.{u} (ZMod 2))) ⟶ fieldRing.{u} :=
  CommRingCat.ofHom (Polynomial.evalRingHom (if b.down then 0 else 1))

-- Evaluate the polynomial variable at one on the first component and at zero on the second.
private noncomputable def rowSection : Γ(copies point.{u} Label.{u}, ⊤) :=
  (Limits.Sigma.desc (fun b : Label.{u} => Spec.map (evalBool b))).appTop
    ((Scheme.ΓSpecIso _).inv Polynomial.X)

private theorem rowSection_incl (b : Label.{u}) :
    (incl point.{u} b).appTop rowSection = if b.down then 0 else 1 := by
  let m := Limits.Sigma.desc (fun b : Label.{u} => Spec.map (evalBool b))
  change (m.appTop ≫ (incl point.{u} b).appTop) ((Scheme.ΓSpecIso _).inv Polynomial.X) = _
  rw [← Scheme.Hom.comp_appTop, Sigma.ι_desc]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (evalBool b)).appTop) Polynomial.X = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso _).inv (Polynomial.eval (if b.down then 0 else 1) Polynomial.X) = _
  rcases b with ⟨_ | _⟩ <;> simp

private noncomputable def projector (S : Scheme.{u}) (r : Γ(S, ⊤)) (K : D S) : K ⟶ K :=
  ObjectProperty.homMk ((derivedScalar r).app K.obj)

private theorem observe_projector (b : Label.{u}) (K : D (copies point.{u} Label.{u}))
    [(Scheme.Modules.pullback (incl point.{u} b)).PreservesHomology] :
    (observe point.{u} b).map (projector _ rowSection K) = if b.down then 0 else 𝟙 _ := by
  change (exactPullback (incl point.{u} b)).map ((derivedScalar rowSection).app K.obj) = _
  rw [preservesDerivedScalar _ (exactComparison _) rowSection, rowSection_incl]
  rcases b with ⟨_ | _⟩
  · exact derivedScalar_one _
  · exact derivedScalar_zero _

private noncomputable abbrev freeUnit (Z : Scheme.{u}) : Z.Modules :=
  SheafOfModules.free (R := Z.ringCatSheaf) PUnit

private noncomputable def unitFreeIso (Z : Scheme.{u}) :
    SheafOfModules.unit Z.ringCatSheaf ≅ freeUnit Z where
  hom := SheafOfModules.ιFree PUnit.unit
  inv := Limits.Sigma.desc (fun _ : PUnit.{u+1} => 𝟙 _)
  hom_inv_id := Limits.Sigma.ι_desc _ PUnit.unit
  inv_hom_id := by
    apply Limits.Sigma.hom_ext
    intro i
    cases i
    change Limits.Sigma.ι (fun _ : PUnit.{u+1} => SheafOfModules.unit Z.ringCatSheaf) PUnit.unit ≫
        (Limits.Sigma.desc (fun _ : PUnit.{u+1} => 𝟙 (SheafOfModules.unit Z.ringCatSheaf)) ≫
          SheafOfModules.ιFree PUnit.unit) = _
    rw [← Category.assoc, Limits.Sigma.ι_desc, Category.id_comp]
    exact (Category.comp_id (SheafOfModules.ιFree (R := Z.ringCatSheaf) PUnit.unit)).symm

private theorem isZeroFreeEmpty (Z : Scheme.{u}) :
    IsZero (SheafOfModules.free (R := Z.ringCatSheaf) PEmpty) := by
  rw [IsZero.iff_id_eq_zero]
  apply Limits.Sigma.hom_ext
  intro i
  exact i.elim

private theorem isQuasicoherent_of_isZero {Z : Scheme.{u}} {M : Z.Modules} (h : IsZero M) :
    M.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
    ((isZeroFreeEmpty Z).iso h) inferInstance

private noncomputable def singleFree (Z : Scheme.{u}) : D Z := by
  refine ⟨(DerivedCategory.singleFunctor Z.Modules 0).obj (freeUnit Z), ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso Z.Modules 0).app (freeUnit Z)).symm
        (inferInstanceAs (freeUnit Z).IsQuasicoherent)
  · apply isQuasicoherent_of_isZero
    let K := (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj (freeUnit Z)
    change IsZero ((DerivedCategory.homologyFunctor Z.Modules n).obj (DerivedCategory.Q.obj K))
    exact (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hn).of_iso
      ((DerivedCategory.homologyFunctorFactors Z.Modules n).app K)

private theorem unit_nonzero_point : 𝟙 (SheafOfModules.unit point.{u}.ringCatSheaf) ≠ 0 := by
  intro h
  let M : point.{u}.Modules := SheafOfModules.unit point.{u}.ringCatSheaf
  have h' := congrArg (fun (m : M ⟶ M) =>
    Scheme.Modules.Hom.app m (⊤ : point.{u}.Opens) (1 : Γ(point.{u}, ⊤))) h
  change (1 : Γ(point.{u}, ⊤)) = 0 at h'
  have hh := congrArg (fun x : Γ(point.{u}, ⊤) => (Scheme.ΓSpecIso fieldRing.{u}).hom x) h'
  simpa using hh

private theorem singleFree_nonzero_point : 𝟙 (singleFree point.{u}).obj ≠ 0 := by
  intro h
  let F := DerivedCategory.singleFunctor point.{u}.Modules 0
  have hF : F.map (𝟙 (freeUnit point.{u})) = F.map 0 := by
    change 𝟙 (F.obj (freeUnit point.{u})) = 0 at h
    rw [F.map_id, F.map_zero]
    exact h
  have hf : 𝟙 (freeUnit point.{u}) = 0 := F.map_injective hF
  apply unit_nonzero_point
  have h' := congrArg (fun (m : freeUnit point.{u} ⟶ freeUnit point.{u}) =>
    (unitFreeIso point.{u}).hom ≫ m ≫ (unitFreeIso point.{u}).inv) hf
  let e := unitFreeIso point.{u}
  calc
    𝟙 _ = e.hom ≫ e.inv := e.hom_inv_id.symm
    _ = e.hom ≫ 𝟙 (freeUnit point.{u}) ≫ e.inv :=
      congrArg (fun m => e.hom ≫ m) (Category.id_comp e.inv).symm
    _ = e.hom ≫ 0 ≫ e.inv := h'
    _ = e.hom ≫ 0 := congrArg (fun m => e.hom ≫ m) zero_comp
    _ = 0 := comp_zero

private theorem central_projector_rectangle
    {P : DerivedPullback (copyMap point.{u} (Prod.fst : Label.{u} × Label.{u} → Label.{u}))}
    {Q : DerivedPullback (copyMap point.{u} (Prod.snd : Label.{u} × Label.{u} → Label.{u}))}
    {F G : DerivedPullback (fold point.{u} Label.{u})}
    (e : F.functor ⋙ P.functor ≅ G.functor ⋙ Q.functor) (K : D point.{u}) :
    P.restrict.map (projector _ rowSection (F.restrict.obj K)) ≫
        (restrictSquare P Q F G e).hom.app K ≫
          Q.restrict.map (projector _ rowSection (G.restrict.obj K)) ≫
            (restrictSquare P Q F G e).inv.app K =
      ((restrictSquare P Q F G e).hom.app K ≫
          Q.restrict.map (projector _ rowSection (G.restrict.obj K)) ≫
            (restrictSquare P Q F G e).inv.app K) ≫
              P.restrict.map (projector _ rowSection (F.restrict.obj K)) := by
  let p := copyMap point.{u} (Prod.fst : Label.{u} × Label.{u} → Label.{u})
  let q := copyMap point.{u} (Prod.snd : Label.{u} × Label.{u} → Label.{u})
  letI := copyMapExact point.{u} (Prod.fst : Label.{u} × Label.{u} → Label.{u})
  letI := copyMapExact point.{u} (Prod.snd : Label.{u} × Label.{u} → Label.{u})
  apply (hasQuasicoherentCohomology (copies point.{u} (Label.{u} × Label.{u}))).ι.map_injective
  let E := e.app K.obj
  let a := derivedScalar (p.appTop rowSection)
  let b := derivedScalar (q.appTop rowSection)
  change P.functor.map ((derivedScalar rowSection).app (F.functor.obj K.obj)) ≫
      E.hom ≫ Q.functor.map ((derivedScalar rowSection).app (G.functor.obj K.obj)) ≫ E.inv =
    (E.hom ≫ Q.functor.map ((derivedScalar rowSection).app (G.functor.obj K.obj)) ≫ E.inv) ≫
      P.functor.map ((derivedScalar rowSection).app (F.functor.obj K.obj))
  rw [preservesDerivedScalar _ (comparisonIso P), preservesDerivedScalar _ (comparisonIso Q)]
  change a.app _ ≫ E.hom ≫ b.app _ ≫ E.inv = (E.hom ≫ b.app _ ≫ E.inv) ≫ a.app _
  have hb := b.naturality E.hom
  change E.hom ≫ b.app _ = b.app _ ≫ E.hom at hb
  have hb' : E.hom ≫ b.app _ ≫ E.inv = b.app _ := by
    rw [← Category.assoc, hb]
    simp
  rw [hb']
  exact b.naturality (a.app _)

-- Use the direct sum of the two restrictions as the observed functor on both sides.
private theorem rectangle_failure
    (P : DerivedPullback (copyMap point.{u} (Prod.fst : Label.{u} × Label.{u} → Label.{u})))
    (Q : DerivedPullback (copyMap point.{u} (Prod.snd : Label.{u} × Label.{u} → Label.{u})))
    (F G : DerivedPullback (fold point.{u} Label.{u}))
    (e : F.functor ⋙ P.functor ≅ G.functor ⋙ Q.functor)
    {T : Type (u + 1)} [Category.{u + 1} T] (J : DerivedCategory point.{u}.Modules ⥤ T)
    (hJ : J.map (𝟙 (singleFree point.{u}).obj) ≠ J.map 0) :
    ¬ (restrictCocone (restrictSquare P Q F G e) T).EssSurj := by
  intro h
  letI := h
  letI := foldExact point.{u} Label.{u}
  letI := immersionExact (incl point.{u} (ULift.up false))
  letI := immersionExact (incl point.{u} (ULift.up true))
  let U := (hasQuasicoherentCohomology point.{u}).ι
  let L := pairFunctor (observe point.{u} (ULift.up false)) (observe point.{u} (ULift.up true))
  let lF : F.restrict ⋙ L ≅ pairFunctor U U :=
    pairIso (observeFold point.{u} (ULift.up false) F) (observeFold point.{u} (ULift.up true) F)
  let lG : G.restrict ⋙ L ≅ pairFunctor U U :=
    pairIso (observeFold point.{u} (ULift.up false) G) (observeFold point.{u} (ULift.up true) G)
  let s := lF ≪≫ shearNat U ≪≫ lG.symm
  let K := singleFree point.{u}
  let a := projector _ rowSection (F.restrict.obj K)
  let b := projector _ rowSection (G.restrict.obj K)
  have hc' := coconeCommute (restrictSquare P Q F G e) (L ⋙ J) (L ⋙ J)
    (isoWhiskerRight s J) K a b (central_projector_rectangle.{u} e K)
  change J.map (L.map a) ≫ J.map (s.hom.app K) ≫ J.map (L.map b) ≫ J.map (s.inv.app K) =
    (J.map (s.hom.app K) ≫ J.map (L.map b) ≫ J.map (s.inv.app K)) ≫ J.map (L.map a) at hc'
  let m : (K.obj ⊞ K.obj) ⟶ (K.obj ⊞ K.obj) := biprod.map (𝟙 K.obj) 0
  have hL (B : DerivedPullback (fold point.{u} Label.{u})) :
      let lJ : B.restrict ⋙ L ≅ pairFunctor U U :=
        pairIso (observeFold point.{u} (ULift.up false) B) (observeFold point.{u} (ULift.up true) B)
      m ≫ lJ.inv.app K = lJ.inv.app K ≫ L.map (projector _ rowSection (B.restrict.obj K)) := by
    intro lJ
    change biprod.map _ _ ≫ biprod.map _ _ =
      biprod.map _ _ ≫ biprod.map _ _
    have hf := observe_projector (ULift.up false) (B.restrict.obj K)
    have ht := observe_projector (ULift.up true) (B.restrict.obj K)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq] at hf ht
    change biprod.map _ _ ≫ biprod.map _ _ =
      biprod.map _ _ ≫ biprod.map ((observe point.{u} (ULift.up false)).map _) ((observe point.{u} (ULift.up true)).map _)
    rw [hf, ht]
    ext <;> simp [Category.assoc]
  have hs : (lF.app K).inv ≫ (s.app K).hom = (shear K.obj).hom ≫ (lG.app K).inv := by
    simp [s, shearNat]
    rfl
  have hh := transportCommute (J.mapIso (lF.app K).symm) (J.mapIso (lG.app K).symm)
    (J.mapIso (s.app K)) (J.mapIso (shear K.obj)) (J.map m) (J.map m) (J.map (L.map a))
    (J.map (L.map b))
    (by
      change J.map m ≫ J.map (lF.app K).inv = J.map (lF.app K).inv ≫ J.map (L.map a)
      exact (J.map_comp m (lF.app K).inv).symm.trans
        ((congrArg (fun k => J.map k) (hL F)).trans (J.map_comp (lF.app K).inv (L.map a))))
    (by
      change J.map m ≫ J.map (lG.app K).inv = J.map (lG.app K).inv ≫ J.map (L.map b)
      exact (J.map_comp m (lG.app K).inv).symm.trans
        ((congrArg (fun k => J.map k) (hL G)).trans (J.map_comp (lG.app K).inv (L.map b))))
    (by
      change J.map (lF.app K).inv ≫ J.map (s.app K).hom =
        J.map (shear K.obj).hom ≫ J.map (lG.app K).inv
      exact (J.map_comp (lF.app K).inv (s.app K).hom).symm.trans
        ((congrArg (fun k => J.map k) hs).trans (J.map_comp (shear K.obj).hom (lG.app K).inv)))
    hc'
  change J.map m ≫ J.map (shear K.obj).hom ≫ J.map m ≫ J.map (shear K.obj).inv =
    (J.map (shear K.obj).hom ≫ J.map m ≫ J.map (shear K.obj).inv) ≫ J.map m at hh
  simp only [← Functor.map_comp] at hh
  have hh' := congrArg (fun k => J.map (biprod.inr : K.obj ⟶ K.obj ⊞ K.obj) ≫ k ≫
    J.map (biprod.fst : K.obj ⊞ K.obj ⟶ K.obj)) hh
  simp only [← Functor.map_comp] at hh'
  change J.map (biprod.inr ≫ (m ≫ (shear K.obj).hom ≫ m ≫ (shear K.obj).inv) ≫ biprod.fst) =
    J.map (biprod.inr ≫ (((shear K.obj).hom ≫ m ≫ (shear K.obj).inv) ≫ m) ≫ biprod.fst) at hh'
  dsimp only [m] at hh'
  have h₁ := (shearEntries K.obj).1
  have h₂ := (shearEntries K.obj).2
  rw [h₁, h₂] at hh'
  exact hJ hh'.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350850.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, Q, F, G, e, _, he⟩ := @h
    (copies point (Label × Label)) (copies point Label) (copies point Label) point
    (copiesNoetherian point _) (copiesNoetherian point _) (copiesNoetherian point _) inferInstance
    _ _ _ _ (rectangle point)
  letI := he (DerivedCategory point.Modules)
  exact rectangle_failure P Q F G e (𝟭 _) singleFree_nonzero_point inferInstance
