import OMAStatements.S_mo_77800

-- Crux. For every universe u, every (X : Scheme.{u}) with [ConnectedSpace X],
-- every (Ω : Type u) with [Field Ω] and [IsAlgClosed Ω], and every
-- (x : Spec (.of Ω) ⟶ X),
-- ∀ (Y : FiniteEtale X) (a : Over.mk x ⟶ Y.obj),
--   (∀ g : Aut (fiber (Over.mk x)), g.hom.app Y a = a) →
--     ∃! s : Over.mk (𝟙 X) ⟶ Y.obj,
--       Over.homMk x (Category.comp_id x) ≫ s = a.

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open OMA.S_mo_77800
open scoped TensorProduct

universe u

private def identityCover (X : Scheme.{u}) : FiniteEtale X :=
  ⟨Over.mk (𝟙 X), inferInstanceAs (IsFinite (𝟙 X)), inferInstanceAs (Etale (𝟙 X))⟩

private def toIdentity {X : Scheme.{u}} (x : Over X) : x ⟶ Over.mk (𝟙 X) :=
  Over.homMk x.hom (Category.comp_id x.hom)

open TopologicalSpace Topology

private theorem finiteEtaleLimits (X : Scheme.{u}) :
    HasFiniteLimits (FiniteEtale X) ∧ PreservesFiniteLimits ((finiteEtale X).ι) := by
  let P : MorphismProperty Scheme.{u} := @IsFinite ⊓ @Etale
  letI : P.HasOfPostcompProperty P := ⟨fun f g hg hfg => by
    letI : IsFinite g := hg.1
    letI : Etale g := hg.2
    letI : IsFinite (f ≫ g) := hfg.1
    letI : Etale (f ≫ g) := hfg.2
    exact ⟨IsFinite.of_comp f g, Etale.of_comp f g⟩⟩
  letI : P.ContainsIdentities := ⟨fun _ => ⟨inferInstance, inferInstance⟩⟩
  letI : P.IsStableUnderComposition := ⟨fun f g hf hg => by
    letI : IsFinite f := hf.1
    letI : IsFinite g := hg.1
    letI : Etale f := hf.2
    letI : Etale g := hg.2
    exact ⟨inferInstance, inferInstance⟩⟩
  letI : P.RespectsIso := MorphismProperty.respectsIso_of_isStableUnderComposition (P := P) (fun _ _ f hf => by
      letI : IsIso f := hf
      exact ⟨inferInstance, inferInstance⟩)
  letI : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
    (P := @IsFinite) (Q := @Etale)
  letI : (finiteEtale X).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    Over.closedUnderLimitsOfShape_discrete_empty P
  letI : (finiteEtale X).IsClosedUnderLimitsOfShape WalkingCospan :=
    Over.closedUnderLimitsOfShape_pullback P
  exact ⟨hasFiniteLimits_of_hasTerminal_and_pullbacks,
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks _⟩

private noncomputable def pullbackPoints {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : Y ⟶ X) (x : Spec (.of Ω) ⟶ X) :
    (Over.mk x ⟶ Over.mk f) ≃
      {q : Spec (.of Ω) ⟶ pullback f x // q ≫ pullback.snd f x = 𝟙 _} where
  toFun t := ⟨pullback.lift t.left (𝟙 _) ((Over.w t).trans (Category.id_comp x).symm), pullback.lift_snd _ _ _⟩
  invFun t := Over.homMk (t.val ≫ pullback.fst f x) (by
    change (t.val ≫ pullback.fst f x) ≫ f = x
    rw [Category.assoc, pullback.condition, ← Category.assoc, t.property, Category.id_comp])
  left_inv t := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  right_inv t := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans t.property.symm

private theorem finiteGeometricFiber {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : Y ⟶ X) [IsFinite f] (x : Spec (.of Ω) ⟶ X) :
    Finite (Over.mk x ⟶ Over.mk f) := by
  let p := pullback.snd f x
  haveI : IsFinite p := inferInstanceAs (IsFinite (pullback.snd f x))
  let e := (pullbackPoints f x).trans (pointEquivClosedPoint p)
  letI := (p.finite_preimage_singleton (IsLocalRing.closedPoint Ω)).to_subtype
  exact Finite.of_injective
    (fun t => (⟨(e t).val, Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩ :
      p ⁻¹' {IsLocalRing.closedPoint Ω}))
    (fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : p ⁻¹' {IsLocalRing.closedPoint Ω} => z.val) h)))

private theorem liftGeometricPoint {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : Y ⟶ X) [IsFinite f] [Surjective f] (x : Spec (.of Ω) ⟶ X) :
    Nonempty (Over.mk x ⟶ Over.mk f) := by
  let p := pullback.snd f x
  haveI : IsFinite p := inferInstanceAs (IsFinite (pullback.snd f x))
  haveI : Surjective p := ⟨fun z => by
    rw [← Set.mem_range, Scheme.Pullback.range_snd]
    exact f.surjective (x z)⟩
  obtain ⟨y, _⟩ := p.surjective (IsLocalRing.closedPoint Ω)
  haveI : CompactSpace ↥(pullback f x) := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨z, _, hz⟩ := isClosed_univ.exists_closed_singleton (show (Set.univ : Set ↥(pullback f x)).Nonempty from ⟨y, trivial⟩)
  exact ⟨(pullbackPoints f x).symm ((pointEquivClosedPoint p).symm ⟨z, hz⟩)⟩

private theorem finiteEtaleSurj {X Y : Scheme.{u}} [PreconnectedSpace X] [Nonempty Y]
    (f : Y ⟶ X) [IsFinite f] [Etale f] : Surjective f :=
  ⟨Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
      (Set.range_nonempty f))⟩

private theorem openClosedInclusion {Y : Scheme.{u}} (U : Y.Opens)
    (hU : IsClosed (U : Set Y)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion _ (by rwa [Scheme.Opens.range_ι])

private noncomputable def pairCover {X : Scheme.{u}} (Y : FiniteEtale X) : FiniteEtale X := by
  letI : IsFinite Y.obj.hom := Y.property.1
  letI : Etale Y.obj.hom := Y.property.2
  exact ⟨Over.mk (pullback.fst Y.obj.hom Y.obj.hom ≫ Y.obj.hom),
    inferInstanceAs (IsFinite (pullback.fst Y.obj.hom Y.obj.hom ≫ Y.obj.hom)),
    inferInstanceAs (Etale (pullback.fst Y.obj.hom Y.obj.hom ≫ Y.obj.hom))⟩

private noncomputable def offDiagonal {X : Scheme.{u}} (Y : FiniteEtale X) :
    (pairCover Y).obj.left.Opens := by
  letI : IsFinite Y.obj.hom := Y.property.1
  exact ⟨(Set.range (pullback.diagonal Y.obj.hom))ᶜ,
    (pullback.diagonal Y.obj.hom).isClosedMap.isClosed_range.isOpen_compl⟩

private theorem offDiagonalClosed {X : Scheme.{u}} (Y : FiniteEtale X) :
    IsClosed (offDiagonal Y : Set (pairCover Y).obj.left) := by
  letI : Etale Y.obj.hom := Y.property.2
  exact (pullback.diagonal Y.obj.hom).isOpenMap.isOpen_range.isClosed_compl

private noncomputable def offDiagonalCover {X : Scheme.{u}} (Y : FiniteEtale X) : FiniteEtale X := by
  let U := offDiagonal Y
  letI := openClosedInclusion U (offDiagonalClosed Y)
  letI : IsFinite (pairCover Y).obj.hom := (pairCover Y).property.1
  letI : Etale (pairCover Y).obj.hom := (pairCover Y).property.2
  exact ⟨Over.mk (U.ι ≫ (pairCover Y).obj.hom),
    inferInstanceAs (IsFinite (U.ι ≫ (pairCover Y).obj.hom)),
    inferInstanceAs (Etale (U.ι ≫ (pairCover Y).obj.hom))⟩

private noncomputable def offDiagonalFst {X : Scheme.{u}} (Y : FiniteEtale X) :
    offDiagonalCover Y ⟶ Y :=
  ObjectProperty.homMk (Over.homMk ((offDiagonal Y).ι ≫ pullback.fst Y.obj.hom Y.obj.hom)
    (Category.assoc _ _ _))

private noncomputable def offDiagonalSnd {X : Scheme.{u}} (Y : FiniteEtale X) :
    offDiagonalCover Y ⟶ Y :=
  ObjectProperty.homMk (Over.homMk ((offDiagonal Y).ι ≫ pullback.snd Y.obj.hom Y.obj.hom)
    ((Category.assoc _ _ _).trans (congrArg ((offDiagonal Y).ι ≫ ·) pullback.condition.symm)))

private theorem offDiagonalDistinguishes {X : Scheme.{u}} (x : Over X) (Y : FiniteEtale X)
    (q : x ⟶ (offDiagonalCover Y).obj) (z : x.left) :
    q ≫ (offDiagonalFst Y).hom ≠ q ≫ (offDiagonalSnd Y).hom := by
  let d := pullback.diagonal Y.obj.hom
  let h : x.left ⟶ pullback Y.obj.hom Y.obj.hom := q.left ≫ (offDiagonal Y).ι
  intro e
  have e' : h ≫ pullback.fst Y.obj.hom Y.obj.hom = h ≫ pullback.snd Y.obj.hom Y.obj.hom := by
    have he := congrArg Over.Hom.left e
    change q.left ≫ (offDiagonal Y).ι ≫ pullback.fst Y.obj.hom Y.obj.hom =
      q.left ≫ (offDiagonal Y).ι ≫ pullback.snd Y.obj.hom Y.obj.hom at he
    exact (Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm)
  have hd : h ≫ pullback.fst Y.obj.hom Y.obj.hom ≫ d = h := by
    apply pullback.hom_ext
    · simp [d]
    · simpa [d] using e'
  have hmem : h z ∉ Set.range d := (q.left z).property
  exact hmem ⟨(h ≫ pullback.fst Y.obj.hom Y.obj.hom) z, by
    rw [← Scheme.Hom.comp_apply, Category.assoc, hd]⟩

private theorem offDiagonalLift {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ X) (Y : FiniteEtale X) (a b : Over.mk x ⟶ Y.obj) (h : a ≠ b) :
    ∃ q : Over.mk x ⟶ (offDiagonalCover Y).obj,
      q ≫ (offDiagonalFst Y).hom = a ∧ q ≫ (offDiagonalSnd Y).hom = b := by
  let d := pullback.diagonal Y.obj.hom
  let U : (pullback Y.obj.hom Y.obj.hom).Opens := offDiagonal Y
  letI : Etale Y.obj.hom := Y.property.2
  let p : Spec (.of Ω) ⟶ pullback Y.obj.hom Y.obj.hom :=
    pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm)
  have hp : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change p z ∉ Set.range d
    intro hz
    have hd : Set.range p ⊆ Set.range d := by
      rintro _ ⟨w, rfl⟩
      simpa only [Subsingleton.elim w z] using hz
    have hfac := IsOpenImmersion.lift_fac d p hd
    apply h
    apply Over.OverMorphism.ext
    have hfst := congrArg (· ≫ pullback.fst Y.obj.hom Y.obj.hom) hfac
    have hsnd := congrArg (· ≫ pullback.snd Y.obj.hom Y.obj.hom) hfac
    have e₁ : IsOpenImmersion.lift d p hd = a.left := by
      simpa only [Category.assoc, d, pullback.diagonal_fst, Category.comp_id, p, pullback.lift_fst] using hfst
    have e₂ : IsOpenImmersion.lift d p hd = b.left := by
      simpa only [Category.assoc, d, pullback.diagonal_snd, Category.comp_id, p, pullback.lift_snd] using hsnd
    exact e₁.symm.trans e₂
  let q := IsOpenImmersion.lift U.ι p hp
  have hq : q ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have h₁ : q ≫ U.ι ≫ pullback.fst Y.obj.hom Y.obj.hom = a.left := by
    rw [← Category.assoc, hq, pullback.lift_fst]
  have h₂ : q ≫ U.ι ≫ pullback.snd Y.obj.hom Y.obj.hom = b.left := by
    rw [← Category.assoc, hq, pullback.lift_snd]
  refine ⟨Over.homMk q ?_, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩
  change q ≫ U.ι ≫ pullback.fst Y.obj.hom Y.obj.hom ≫ Y.obj.hom = x
  calc
    _ = (q ≫ U.ι ≫ pullback.fst Y.obj.hom Y.obj.hom) ≫ Y.obj.hom := (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ Y.obj.hom) h₁).trans (Over.w a)

private theorem fiberEndoInjective {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ X) (t : fiber (Over.mk x) ⟶ fiber (Over.mk x)) (Y : FiniteEtale X) :
    Function.Injective (t.app Y) := by
  intro a b h
  by_contra hab
  obtain ⟨q, h₁, h₂⟩ := offDiagonalLift x Y a b hab
  have e₁ := ConcreteCategory.congr_hom (t.naturality (offDiagonalFst Y)) q
  have e₂ := ConcreteCategory.congr_hom (t.naturality (offDiagonalSnd Y)) q
  change t.app Y (q ≫ (offDiagonalFst Y).hom) =
    t.app (offDiagonalCover Y) q ≫ (offDiagonalFst Y).hom at e₁
  change t.app Y (q ≫ (offDiagonalSnd Y).hom) =
    t.app (offDiagonalCover Y) q ≫ (offDiagonalSnd Y).hom at e₂
  rw [h₁] at e₁
  rw [h₂] at e₂
  exact offDiagonalDistinguishes _ Y _ (IsLocalRing.closedPoint Ω) (e₁.symm.trans (h.trans e₂))

private theorem singletonFiberIso {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (Y : FiniteEtale X) (a : Over.mk x ⟶ Y.obj)
    (ha : ∀ b : Over.mk x ⟶ Y.obj, b = a) : IsIso Y.obj.hom := by
  letI : IsFinite Y.obj.hom := Y.property.1
  letI : Etale Y.obj.hom := Y.property.2
  haveI : Nonempty Y.obj.left := ⟨a.left (IsLocalRing.closedPoint Ω)⟩
  haveI : Surjective Y.obj.hom := finiteEtaleSurj _
  let C := offDiagonalCover Y
  let d := pullback.diagonal Y.obj.hom
  have hd : Function.Surjective d := by
    intro z
    by_contra hz
    haveI : Nonempty C.obj.left := ⟨⟨z, hz⟩⟩
    letI : IsFinite C.obj.hom := C.property.1
    letI : Etale C.obj.hom := C.property.2
    letI : Surjective C.obj.hom := finiteEtaleSurj _
    obtain ⟨q⟩ := liftGeometricPoint C.obj.hom x
    apply offDiagonalDistinguishes (Over.mk x) Y q (IsLocalRing.closedPoint Ω)
    exact (ha _).trans (ha _).symm
  haveI : Surjective d := ⟨hd⟩
  haveI : IsIso d := (isIso_iff_isOpenImmersion_and_surjective d).2 ⟨inferInstance, inferInstance⟩
  haveI : Mono Y.obj.hom := (pullback.isIso_diagonal_iff _).mp ‹IsIso d›
  exact Flat.isIso_of_surjective_of_mono _

private theorem fixedInSmallImage {C : Type*} [Category C] (F : C ⥤ Type u)
    [IsCofilteredOrEmpty F.Elements] [∀ Y, Finite (F.obj Y)]
    (endoIso : ∀ t : F ⟶ F, IsIso t) (Y : C) (a : F.obj Y)
    (ha : ∀ g : Aut F, g.hom.app Y a = a) :
    ∃ (W : C) (w : F.obj W) (j : W ⟶ Y), F.map j w = a ∧
      ∀ b : F.obj W, F.map j b = a := by
  let G := CategoryOfElements.π F ⋙ F
  let A := F.elementsMk Y a
  haveI : ∀ J, Nonempty (G.obj J) := fun J => ⟨J.2⟩
  haveI : ∀ J, Finite (G.obj J) := fun J => inferInstanceAs (Finite (F.obj J.1))
  have hML : G.IsMittagLeffler :=
    G.isMittagLeffler_of_exists_finite_range fun J => ⟨J, 𝟙 J, Set.toFinite _⟩
  obtain ⟨B, j, hj⟩ := (G.isMittagLeffler_iff_eventualRange.mp hML) A
  refine ⟨B.1, B.2, j.val, j.property, fun b => ?_⟩
  haveI : ∀ J, Nonempty (G.toEventualRanges.obj J) := G.toEventualRanges_nonempty hML
  obtain ⟨s, hs⟩ := G.toEventualRanges.eval_section_surjective_of_surjective
    (fun {_ _} f => G.surjective_toEventualRanges hML f) A ⟨G.map j b, hj.symm ▸ ⟨b, rfl⟩⟩
  -- A compatible section over the category of elements gives an endomorphism
  -- of the fiber functor with the prescribed value at the chosen point.
  let s' := G.toEventualRangesSectionsEquiv s
  let t : F ⟶ F :=
    { app := fun Z => ↾fun z => s'.val (F.elementsMk Z z)
      naturality := fun {Z Z'} f => by
        ext z
        exact (s'.property (CategoryOfElements.homMk (F.elementsMk Z z)
          (F.elementsMk Z' (F.map f z)) f rfl)).symm }
  letI := endoIso t
  exact (congrArg Subtype.val hs).symm.trans (ha (asIso t))

private theorem fixedPointSection {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (Y : FiniteEtale X) (a : Over.mk x ⟶ Y.obj)
    (ha : ∀ g : Aut (fiber (Over.mk x)), g.hom.app Y a = a) :
    ∃! s : Over.mk (𝟙 X) ⟶ Y.obj, toIdentity (Over.mk x) ≫ s = a := by
  let H := fiber (Over.mk x)
  letI := (finiteEtaleLimits X).1
  letI := (finiteEtaleLimits X).2
  letI : PreservesFiniteLimits H := by unfold H fiber; infer_instance
  letI : HasFiniteLimits H.Elements := ⟨fun J _ _ => inferInstance⟩
  letI : IsCofiltered H.Elements := IsCofiltered.of_hasFiniteLimits _
  letI (Z : FiniteEtale X) : Finite (H.obj Z) := by
    letI : IsFinite Z.obj.hom := Z.property.1
    change Finite (Over.mk x ⟶ Z.obj)
    exact finiteGeometricFiber Z.obj.hom x
  have endoIso (t : H ⟶ H) : IsIso t := by
    letI (Z : FiniteEtale X) : IsIso (t.app Z) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ((Finite.injective_iff_bijective).mp (fiberEndoInjective x t Z))
    exact NatIso.isIso_of_isIso_app t
  obtain ⟨W, w, j, hj, hall⟩ := fixedInSmallImage H endoIso Y a ha
  let f := j.hom.left
  letI : IsFinite Y.obj.hom := Y.property.1
  letI : Etale Y.obj.hom := Y.property.2
  letI : IsFinite W.obj.hom := W.property.1
  letI : Etale W.obj.hom := W.property.2
  have hf : f ≫ Y.obj.hom = W.obj.hom := Over.w j.hom
  letI : IsFinite (f ≫ Y.obj.hom) := hf ▸ W.property.1
  letI : Etale (f ≫ Y.obj.hom) := hf ▸ W.property.2
  letI : IsFinite f := IsFinite.of_comp f Y.obj.hom
  letI : Etale f := Etale.of_comp f Y.obj.hom
  -- The open and closed image has a singleton geometric fiber.
  let U : Y.obj.left.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  have hU : IsClosed (U : Set Y.obj.left) := f.isClosedMap.isClosed_range
  letI : IsClosedImmersion U.ι := openClosedInclusion U hU
  let h := IsOpenImmersion.lift U.ι f (by rw [Scheme.Opens.range_ι]; exact fun _ hz => hz)
  have hfac : h ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  letI : IsFinite (h ≫ U.ι) := hfac ▸ (inferInstance : IsFinite f)
  letI : IsFinite h := IsFinite.of_comp h U.ι
  letI : Surjective h := ⟨fun y => by
    obtain ⟨z, hz⟩ : U.ι y ∈ Set.range f := y.property
    refine ⟨z, Subtype.ext ?_⟩
    exact (congrArg (fun q : W.obj.left ⟶ Y.obj.left => q z) hfac).trans hz⟩
  let V : FiniteEtale X := ⟨Over.mk (U.ι ≫ Y.obj.hom),
    inferInstanceAs (IsFinite (U.ι ≫ Y.obj.hom)),
    inferInstanceAs (Etale (U.ι ≫ Y.obj.hom))⟩
  have hc : h ≫ V.obj.hom = W.obj.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.obj.hom) hfac).trans hf)
  let j' : W.obj ⟶ V.obj := Over.homMk h hc
  let m : V.obj ⟶ Y.obj := Over.homMk U.ι rfl
  have hm : j' ≫ m = j.hom := Over.OverMorphism.ext hfac
  let a' : Over.mk x ⟶ V.obj := w ≫ j'
  have ha' : a' ≫ m = a := (Category.assoc _ _ _).trans
    ((congrArg (w ≫ ·) hm).trans hj)
  have uniq (b : Over.mk x ⟶ V.obj) : b = a' := by
    obtain ⟨q⟩ := liftGeometricPoint h b.left
    have hq : q.left ≫ h = b.left := Over.w q
    let q' : Over.mk x ⟶ W.obj := Over.homMk q.left (by
      calc
        _ = q.left ≫ h ≫ V.obj.hom := congrArg (q.left ≫ ·) hc.symm
        _ = b.left ≫ V.obj.hom := (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ V.obj.hom) hq)
        _ = _ := Over.w b)
    have hb : q' ≫ j' = b := Over.OverMorphism.ext hq
    have hba : b ≫ m = a := (congrArg (· ≫ m) hb.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (q' ≫ ·) hm).trans (hall q')))
    apply Over.OverMorphism.ext
    exact (cancel_mono U.ι).mp (congrArg Over.Hom.left (hba.trans ha'.symm))
  haveI : IsIso V.obj.hom := singletonFiberIso x V a' uniq
  let t : Over.mk (𝟙 X) ⟶ V.obj :=
    Over.homMk (inv V.obj.hom) (IsIso.inv_hom_id _)
  refine ⟨t ≫ m, (Category.assoc _ _ _).symm.trans ?_, fun s hs => ?_⟩
  · exact (congrArg (· ≫ m) (uniq (toIdentity (Over.mk x) ≫ t))).trans ha'
  have hsu : Set.range s.left ⊆ Set.range U.ι := by
    have hnonempty : (s.left ⁻¹' (U : Set Y.obj.left)).Nonempty := by
      let z := IsLocalRing.closedPoint Ω
      refine ⟨x z, ?_⟩
      have he : x ≫ s.left = a'.left ≫ U.ι :=
        congrArg Over.Hom.left (hs.trans ha'.symm)
      have hez := congrArg (fun q : Spec (.of Ω) ⟶ Y.obj.left => q z) he
      change s.left (x z) = U.ι (a'.left z) at hez
      change s.left (x z) ∈ (U : Set Y.obj.left)
      rw [hez]
      exact (a'.left z).property
    letI : PreconnectedSpace ↥(Over.mk (𝟙 X)).left := inferInstanceAs (PreconnectedSpace X)
    have hfull := ((show IsClopen (U : Set Y.obj.left) from ⟨hU, U.isOpen⟩).preimage
      s.left.continuous).eq_univ hnonempty
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    show z ∈ s.left ⁻¹' (U : Set Y.obj.left)
    rw [hfull]
    trivial
  let g := IsOpenImmersion.lift U.ι s.left hsu
  have hg : g ≫ U.ι = s.left := IsOpenImmersion.lift_fac _ _ _
  have hgs : g ≫ V.obj.hom = 𝟙 X :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.obj.hom) hg).trans (Over.w s))
  have hgt : g = inv V.obj.hom :=
    (cancel_mono V.obj.hom).mp (hgs.trans (IsIso.inv_hom_id _).symm)
  exact Over.OverMorphism.ext (hg.symm.trans (congrArg (· ≫ U.ι) hgt))

private theorem pointOfSection_fixed {X : Scheme.{u}} (x : Over X)
    (Y : FiniteEtale X) (s : Over.mk (𝟙 X) ⟶ Y.obj) (g : Aut (fiber x)) :
    g.hom.app Y (toIdentity x ≫ s) = toIdentity x ≫ s := by
  let j : identityCover X ⟶ Y := ObjectProperty.homMk s
  have h := ConcreteCategory.congr_hom (g.hom.naturality j) (toIdentity x)
  change g.hom.app Y (toIdentity x ≫ s) =
    g.hom.app (identityCover X) (toIdentity x) ≫ s at h
  have e : g.hom.app (identityCover X) (toIdentity x) = toIdentity x := by
    apply Over.OverMorphism.ext
    have hw := Over.w (g.hom.app (identityCover X) (toIdentity x))
    change _ ≫ 𝟙 X = _ at hw
    exact (Category.comp_id _).symm.trans hw
  rwa [e] at h

private theorem levelFixed {R : Type u} [CommRing R] {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (L : Level R X) (a : L.atPoint (Over.mk x)) :
    (∀ g : Aut (fiber (Over.mk x)), L.action g a = a) ↔
      ∃! s : L.atPoint (Over.mk (𝟙 X)), L.sections.map (toIdentity (Over.mk x)).op s = a := by
  let pt := Over.mk x
  let e := (L.represent.app (op pt)).toEquiv
  let e₀ := (L.represent.app (op (Over.mk (𝟙 X)))).toEquiv
  have h (s : L.atPoint (Over.mk (𝟙 X))) :
      e (L.sections.map (toIdentity pt).op s) = toIdentity pt ≫ e₀ s :=
    ConcreteCategory.congr_hom (L.represent.hom.naturality (toIdentity pt).op) s
  have ha (g : Aut (fiber pt)) : e (L.action g a) = g.hom.app L.cover (e a) :=
    e.apply_symm_apply _
  constructor
  · intro hg
    obtain ⟨s, hs, hu⟩ := fixedPointSection x L.cover (e a) fun g => (ha g).symm.trans (congrArg e (hg g))
    refine ⟨e₀.symm s, e.injective ?_, fun t ht => e₀.injective ?_⟩
    · rw [h, e₀.apply_symm_apply, hs]
    · rw [e₀.apply_symm_apply]
      exact hu _ ((h t).symm.trans (congrArg e ht))
  · rintro ⟨s, hs, _⟩ g
    apply e.injective
    rw [ha, ← hs, h, pointOfSection_fixed]

private theorem integralFixed {R : Type u} [CommRing R] {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (F : AdicSystem R X) :
    let i := F.restrict (toIdentity (Over.mk x))
    Function.Injective i ∧
      ∀ v, v ∈ LinearMap.range i ↔ ∀ g : Aut (fiber (Over.mk x)), F.action g v = v := by
  classical
  let pt := Over.mk x
  let T := Over.mk (𝟙 X)
  let i := F.restrict (toIdentity pt)
  have levelInj (n : ℕ) :
      Function.Injective ((F.level n).sections.map (toIdentity pt).op) := by
    intro a b h
    let v := (F.level n).sections.map (toIdentity pt).op b
    have hv : ∀ g : Aut (fiber pt), (F.level n).action g v = v := fun g => by
      change (F.level n).act g ((F.level n).sections.map (toIdentity pt).op b) = _
      have e : g.hom.app (identityCover X) (toIdentity pt) = toIdentity pt := by
        apply Over.OverMorphism.ext
        have hw := Over.w (g.hom.app (identityCover X) (toIdentity pt))
        change _ ≫ 𝟙 X = _ at hw
        exact (Category.comp_id _).symm.trans hw
      exact ((F.level n).act_restrict g (identityCover X) (toIdentity pt) b).trans
        (congrArg (fun q => (F.level n).sections.map q.op b) e)
    obtain ⟨s, _, hs⟩ := (levelFixed x (F.level n) v).1 hv
    exact (hs a h).trans (hs b rfl).symm
  change Function.Injective i ∧ _
  refine ⟨fun a b h => Subtype.ext (funext fun n => levelInj n (congrArg (fun v => v.val n) h)), ?_⟩
  intro v
  constructor
  · rintro ⟨s, rfl⟩ g
    apply Subtype.ext
    funext n
    change (F.level n).action g ((F.level n).sections.map (toIdentity pt).op (s.val n)) =
      (F.level n).sections.map (toIdentity pt).op (s.val n)
    apply (levelFixed x (F.level n) _).2
    exact ⟨s.val n, rfl, fun t ht => levelInj n ht⟩
  · intro hv
    have h (n : ℕ) := (levelFixed x (F.level n) (v.val n)).1
      (fun g => congrArg (fun w => w.val n) (hv g))
    choose s hs hu using h
    refine ⟨⟨s, fun n => levelInj n ?_⟩, Subtype.ext (funext hs)⟩
    have hn := ConcreteCategory.congr_hom ((F.transition n).naturality (toIdentity pt).op) (s (n + 1))
    change (F.transition n).app (op pt) ((F.level (n + 1)).sections.map (toIdentity pt).op (s (n + 1))) =
       (F.level n).sections.map (toIdentity pt).op ((F.transition n).app (op T) (s (n + 1))) at hn
    rw [← hn, hs (n + 1), v.property n, hs n]

open scoped nonZeroDivisors

-- Lisse coordinates embed the compatible stalk into a finite product of completions.
private theorem lisseTorsionFree {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{u}} (x : Over X) (F : AdicSystem R X) (m : Ideal R) (hF : F.IsLisse x m) :
    Module.IsTorsionFree R (F.compatible x) := by
  obtain ⟨r, b, hb⟩ := hF
  let e (n : ℕ) : (R ⧸ m ^ n) ≃ₗ[R] (R ⧸ (m ^ n • ⊤ : Submodule R R)) :=
    Submodule.quotEquivOfEq _ _ (by exact (Ideal.mul_top _).symm)
  let seq (v : F.compatible x) (i : Fin r) (n : ℕ) : R ⧸ m ^ n :=
    match n with
    | 0 => 0
    | n + 1 => b n (v.val n) i
  have hc (v : F.compatible x) (i : Fin r) (n : ℕ) :
      seq v i n = Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (seq v i (n + 1)) := by
    cases n with
    | zero =>
      letI := (Ideal.Quotient.subsingleton_iff (I := m ^ 0)).2 (by simp)
      exact Subsingleton.elim _ _
    | succ n =>
      exact (congrArg (fun w => b n w i) (v.property n)).symm.trans (hb n _ i)
  let c (v : F.compatible x) (i : Fin r) : AdicCompletion m R :=
    ⟨fun n => e n (seq v i n), fun {j k} hjk => by
      change AdicCompletion.transitionMap m R hjk (e k (seq v i k)) = e j (seq v i j)
      rw [Ideal.Quotient.eq_factor_of_eq_factor_succ
        (fun _ _ h => Ideal.pow_le_pow_right h) (seq v i) (hc v i) hjk]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (seq v i k)
      rw [← ha]
      rfl⟩
  have hsmul (a : R) (v : F.compatible x) (i : Fin r) : c (a • v) i = a • c v i := by
    ext n
    change e n (seq (a • v) i n) = a • e n (seq v i n)
    cases n with
    | zero => simp [seq]
    | succ n =>
      change e (n + 1) (b n (a • v.val n) i) = a • e (n + 1) (b n (v.val n) i)
      rw [map_smul, Pi.smul_apply, map_smul]
  refine ⟨fun a ha v w hv => Subtype.ext (funext fun n => (b n).injective (funext fun i => ?_))⟩
  have hc_eq : c v i = c w i := ha.smul_right_injective (AdicCompletion m R)
    ((hsmul a v i).symm.trans ((congrArg (fun t => c t i) hv).trans (hsmul a w i)))
  exact (e (n + 1)).injective (congrArg (fun t : AdicCompletion m R => t.val (n + 1)) hc_eq)

private theorem fractionFixed {R K N M : Type u} {ι : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [AddCommGroup N] [AddCommGroup M]
    [Module R N] [Module R M] [Module.IsTorsionFree R M]
    (f : N →ₗ[R] M) (a : ι → M →ₗ[R] M)
    (hi : Function.Injective f)
    (hr : ∀ v, v ∈ LinearMap.range f ↔ ∀ g, a g v = v) :
    Function.Injective (f.baseChange K) ∧
      ∀ v, v ∈ LinearMap.range (f.baseChange K) ↔ ∀ g, (a g).baseChange K v = v := by
  letI : Module.Flat R K := IsLocalization.flat K R⁰
  have hk : Function.Injective (TensorProduct.mk R K M 1) := by
    intro v w h
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := R⁰)
      (f := TensorProduct.mk R K M 1) h
    exact smul_right_injective M (mem_nonZeroDivisors_iff_ne_zero.mp s.property) hs
  have hcomp (g : ι) : a g ∘ₗ f = f := by
    ext w
    exact (hr (f w)).1 ⟨w, rfl⟩ g
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := K) f hi, fun v => ?_⟩
  constructor
  · rintro ⟨w, rfl⟩ g
    exact LinearMap.congr_fun ((LinearMap.baseChange_comp (A := K) f (a g)).symm.trans
      (congrArg (LinearMap.baseChange K) (hcomp g))) w
  · intro hv
    obtain ⟨⟨v₀, s⟩, hs⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K M 1) v
    change (s : R) • v = (1 : K) ⊗ₜ[R] v₀ at hs
    have hfix (g : ι) : a g v₀ = v₀ := by
      apply hk
      change (1 : K) ⊗ₜ[R] a g v₀ = 1 ⊗ₜ[R] v₀
      rw [← LinearMap.baseChange_tmul, ← hs, ← algebraMap_smul K (s : R),
        map_smul, hv]
    obtain ⟨w, hw⟩ := (hr v₀).2 hfix
    let d := algebraMap R K (s : R)
    have hd : d ≠ 0 := by
      intro h
      apply (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
      apply IsFractionRing.injective R K
      exact h.trans (map_zero _).symm
    refine ⟨d⁻¹ • ((1 : K) ⊗ₜ[R] w), ?_⟩
    rw [map_smul, LinearMap.baseChange_tmul, hw, ← hs, ← algebraMap_smul K (s : R)]
    change d⁻¹ • (d • v) = v
    rw [← mul_smul, inv_mul_cancel₀ hd, one_smul]

private theorem basisFixed {K L N M : Type u} {ι : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup N] [AddCommGroup M] [Module K N] [Module K M]
    (f : N →ₗ[K] M) (a : ι → M →ₗ[K] M)
    (hi : Function.Injective f)
    (hr : ∀ v, v ∈ LinearMap.range f ↔ ∀ g, a g v = v) :
    Function.Injective (f.baseChange L) ∧
      ∀ v, v ∈ LinearMap.range (f.baseChange L) ↔ ∀ g, (a g).baseChange L v = v := by
  classical
  let B := Module.Free.chooseBasis K L
  let eN := TensorProduct.equivFinsuppOfBasisLeft (N := N) B
  let eM := TensorProduct.equivFinsuppOfBasisLeft (N := M) B
  have hcoord {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module K P] [Module K Q]
      (d : P →ₗ[K] Q) (v : L ⊗[K] P) (i : Module.Free.ChooseBasisIndex K L) :
      TensorProduct.equivFinsuppOfBasisLeft B (d.baseChange L v) i =
        d (TensorProduct.equivFinsuppOfBasisLeft B v i) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    | add v w hv hw => simp [hv, hw]
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := L) f hi, fun v => ?_⟩
  constructor
  · rintro ⟨w, rfl⟩ g
    apply eM.injective
    ext i
    change eM ((a g).baseChange L (f.baseChange L w)) i = eM (f.baseChange L w) i
    have h := (hcoord (a g) (f.baseChange L w) i)
    change eM ((a g).baseChange L (f.baseChange L w)) i = a g (eM (f.baseChange L w) i) at h
    have h' := hcoord f w i
    change eM (f.baseChange L w) i = f (eN w i) at h'
    exact h.trans ((hr _).1 ⟨_, h'.symm⟩ g)
  · intro hv
    have h (i) := (hr (eM v i)).2 fun g => by
      have he := hcoord (a g) v i
      change eM ((a g).baseChange L v) i = a g (eM v i) at he
      exact he.symm.trans (congrArg (fun z => eM z i) (hv g))
    choose pre hpre using h
    have hsupport (i) (hi₀ : pre i ≠ 0) : i ∈ (eM v).support := by
      rw [Finsupp.mem_support_iff, ← hpre i]
      exact fun h => hi₀ (hi (h.trans f.map_zero.symm))
    let w := Finsupp.onFinset (eM v).support pre hsupport
    refine ⟨eN.symm w, eM.injective ?_⟩
    ext i
    change eM (f.baseChange L (eN.symm w)) i = eM v i
    have he := hcoord f (eN.symm w) i
    change eM (f.baseChange L (eN.symm w)) i = f (eN (eN.symm w) i) at he
    rw [eN.apply_symm_apply] at he
    exact he.trans (hpre i)

private theorem towerFixed {R K L N M : Type u} {ι : Type*} [CommRing R] [IsDomain R] [Field K]
    [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [AddCommGroup N] [AddCommGroup M] [Module R N] [Module R M]
    [Module.IsTorsionFree R M] (f : N →ₗ[R] M) (a : ι → M →ₗ[R] M)
    (hi : Function.Injective f)
    (hr : ∀ v, v ∈ LinearMap.range f ↔ ∀ g, a g v = v) :
    Function.Injective (f.baseChange L) ∧
      ∀ v, v ∈ LinearMap.range (f.baseChange L) ↔ ∀ g, (a g).baseChange L v = v := by
  obtain ⟨hi', hr'⟩ := fractionFixed (K := K) f a hi hr
  obtain ⟨hi'', hr''⟩ := basisFixed (L := L) (f.baseChange K) (fun g => (a g).baseChange K) hi' hr'
  let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L N
  let eM := TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L M
  have hc {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
      (d : P →ₗ[R] Q) (w : L ⊗[K] (K ⊗[R] P)) :
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L Q ((d.baseChange K).baseChange L w) =
        d.baseChange L (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L P w) := by
    rw [LinearMap.baseChange_baseChange]
    exact LinearEquiv.apply_symm_apply _ _
  refine ⟨fun w z hz => eN.symm.injective (hi'' (eM.injective ?_)), fun v => ?_⟩
  · change eM ((f.baseChange K).baseChange L (eN.symm w)) =
      eM ((f.baseChange K).baseChange L (eN.symm z))
    simpa only [eN, eM, hc, LinearEquiv.apply_symm_apply] using hz
  have h₁ : v ∈ LinearMap.range (f.baseChange L) ↔
      eM.symm v ∈ LinearMap.range ((f.baseChange K).baseChange L) := by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨eN.symm w, eM.injective ?_⟩
      simpa only [eN, eM, hc, LinearEquiv.apply_symm_apply] using hw
    · rintro ⟨w, hw⟩
      refine ⟨eN w, ?_⟩
      simpa only [eN, eM, hc, LinearEquiv.apply_symm_apply] using congrArg eM hw
  rw [h₁, hr'']
  refine forall_congr' fun g => eM.injective.eq_iff.symm.trans ?_
  simp only [eM, hc, LinearEquiv.apply_symm_apply]

private theorem scalarFixed (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] {X : Scheme.{u}} (x : Over X)
    (F : AdicSystem (Integers l E) X)
    (hF : F.IsLisse x (coefficientMaximalIdeal l E))
    (hi : Function.Injective (F.restrict (toIdentity x)))
    (hr : ∀ v, v ∈ LinearMap.range (F.restrict (toIdentity x)) ↔
      ∀ g : Aut (fiber x), F.action g v = v) :
    Function.Injective ((F.restrict (toIdentity x)).baseChange (AlgebraicClosure E)) ∧
      ∀ v, v ∈ LinearMap.range ((F.restrict (toIdentity x)).baseChange (AlgebraicClosure E)) ↔
        ∀ g : Aut (fiber x), ((F.action g).baseChange (AlgebraicClosure E)) v = v := by
  letI : Algebra ℤ_[l] E := ((algebraMap ℚ_[l] E).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra
  letI : IsScalarTower ℤ_[l] ℚ_[l] E := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra (Integers l E) E := (integersSubring l E).subtype.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq'
    (R := Integers l E) (S := E) (A := AlgebraicClosure E) rfl
  letI : IsNoetherianRing (Integers l E) :=
    integralClosure.isNoetherianRing (A := ℤ_[l]) (K := ℚ_[l]) E
  letI : IsFractionRing (Integers l E) E :=
    integralClosure.isFractionRing_of_finite_extension ℚ_[l] E
  letI := lisseTorsionFree x F _ hF
  exact towerFixed (K := E) _ _ hi hr

theorem OMA.solution : type_of% @OMA.S_mo_77800.main := by
  intro k _ p _ l _ hl X _ f _ _ Ω _ _ x E _ _ _ F hF
  exact scalarFixed l E _ F hF (integralFixed x F).1 (integralFixed x F).2
