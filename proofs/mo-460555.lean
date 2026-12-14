import OMAStatements.S_mo_460555
import Mathlib.RingTheory.NoetherNormalization

/-
Crux. For every affine group scheme H locally of finite type over Spec ℂ,
every pair of smooth complex schemes X and Y with X integral, separated and
quasi-compact over ℂ and Y projective over ℂ, every left H-action on X over ℂ,
and every morphism p : X ⟶ Y over ℂ which is an H-torsor for this action,
the cotangent sequence

  0 → p* Ω¹(Y/ℂ) → Ω¹(X/ℂ) → Ω¹(X/Y) → 0

is exact, and its last term is isomorphic to the free O_X-module
O_X ⊗_ℂ e* Ω¹(H/ℂ), where e : Spec ℂ ⟶ H is the unit. The ranks
of the first two terms are dim Y and dim X, respectively.
The maps in the sequence are the maps induced by p and by forgetting
that a derivation is over Y, respectively, via the universal property.
For every pair of nonempty affine charts U ⊆ Y and V ⊆ p⁻¹(U), the
identification with the free module is induced by the torsor difference map
on the relative diagonal. For every smaller pair of nonempty affine charts
U' ⊆ U and V' ⊆ V ∩ p⁻¹(U'), the induced map on relative differentials
takes each chart section obtained from a unit cotangent vector in
e* Ω¹(H/ℂ) to the section obtained from the same vector on V'.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_460555
open TensorProduct Module
open scoped MonoidalCategory TensorProduct BigOperators

namespace OMA
noncomputable section
local instance : CartesianMonoidalCategory (Over complexPoint) := complexSliceProducts

open TopologicalSpace MonObj CartesianMonoidalCategory

private theorem quotientIntegral {X Y : Scheme} (p : X ⟶ Y)
    [IsIntegral X] [Flat p] [Surjective p] : IsIntegral Y := by
  letI : IrreducibleSpace Y := Function.Surjective.irreducibleSpace p.continuous p.surjective
  letI : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := by
    intro y
    obtain ⟨x, rfl⟩ := p.surjective y
    algebraize [(p.stalkMap x).hom]
    have hff : Module.FaithfullyFlat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap p x) (p.toLRSHom.prop x)
    exact isReduced_of_injective _ (RingHom.FaithfullyFlat.injective
      (f := (p.stalkMap x).hom) hff)
  letI : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

private theorem genericFormallySmooth {X Y : Scheme} (p : X ⟶ Y)
    (g : Y ⟶ complexPoint) [IsIntegral X] [IsIntegral Y]
    [Surjective p] [LocallyOfFinitePresentation p] :
    (p.stalkMap (genericPoint X)).hom.FormallySmooth := by
  have hx : p (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq ?_ (genericPoint_spec Y)
    simpa [Set.image_univ, p.surjective.range_eq] using
      (genericPoint_spec X).image p.continuous
  let R := Y.presheaf.stalk (p (genericPoint X))
  let S := X.functionField
  letI : Field R := (isField_stalk_of_closure_mem_irreducibleComponents Y
    (p (genericPoint X)) (by rw [hx]; simp [irreducibleComponents_eq_singleton])).toField
  letI : CharZero R := by
    let ψ : ℂ →+* R := (g.stalkMap (p (genericPoint X))).hom.comp
      ((complexPoint.presheaf.germ ⊤ _ (by simp)).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)
    letI : Algebra ℂ R := ψ.toAlgebra
    exact charZero_of_injective_algebraMap ψ.injective
  have := LocallyOfFiniteType.stalkMap p (genericPoint X)
  algebraize [(p.stalkMap (genericPoint X)).hom]
  change Algebra.FormallySmooth R S
  exact Algebra.FormallySmooth.of_perfectField

private theorem torsorSquare (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) :
    IsPullback (ModObj.smul (M := H) (X := X)).left
      (pullback.snd H.hom X.hom) p.left p.left := by
  obtain ⟨_, _, _, h, hi⟩ := hp
  change IsIso (pullback.lift (ModObj.smul (M := H) (X := X)).left
    (pullback.snd H.hom X.hom) h) at hi
  let f := pullback.lift (ModObj.smul (M := H) (X := X)).left (pullback.snd H.hom X.hom) h
  letI : IsIso f := hi
  exact IsPullback.of_iso_pullback ⟨h⟩ (asIso f)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)


private theorem smoothRestriction {X Y : Scheme} (p : X ⟶ Y)
    [LocallyOfFinitePresentation p] {x : X} (hx : x ∈ p.smoothLocus) :
    ∃ (V : X.Opens), x ∈ V ∧ Smooth (V.ι ≫ p) := by
  obtain ⟨U, hU, V, hV, e, hxV, h⟩ :=
    exists_smooth_of_formallySmooth_stalk p x hx
  refine ⟨V, hxV, ?_⟩
  letI : IsAffine (U : Scheme) := hU
  letI : IsAffine (V : Scheme) := hV
  have hs : Smooth (p.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
    exact (RingHom.Smooth.propertyIsLocal.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso p U V e)).mpr h
  rw [← p.resLE_comp_ι e]
  infer_instance


private theorem groupSmoothOfSmoothPoint (H : Over complexPoint) [GrpObj H]
    [LocallyOfFiniteType H.hom] (a : 𝟙_ (Over complexPoint) ⟶ H)
    (ha : a.left (IsLocalRing.closedPoint ℂ) ∈ H.hom.smoothLocus) :
    Smooth H.hom := by
  have := LocallyOfFiniteType.jacobsonSpace H.hom
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro h
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints h H.hom.smoothLocus.2.isClosed_compl.isLocallyClosed
  let b : 𝟙_ (Over complexPoint) ⟶ H :=
    Over.homMk (pointOfClosedPoint H.hom x hxc) (pointOfClosedPoint_comp H.hom x hxc)
  let α := (GrpObj.mulRight a).symm ≪≫ (GrpObj.mulRight b)
  have hα : a ≫ α.hom = b := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have hα' : α.hom.left (a.left (IsLocalRing.closedPoint ℂ)) = x := by
    have hl : a.left ≫ α.hom.left = b.left :=
      congrArg (fun f : 𝟙_ (Over complexPoint) ⟶ H => f.left) hα
    calc
      _ = (a.left ≫ α.hom.left) _ := (Scheme.Hom.comp_apply _ _ _).symm
      _ = b.left _ := congrArg (fun f : complexPoint ⟶ H.left =>
        f (IsLocalRing.closedPoint ℂ)) hl
      _ = x := pointOfClosedPoint_apply _ _ _ _
  letI : IsIso α.hom.left := (Over.forget complexPoint).map_isIso α.hom
  have he : α.hom.left ⁻¹ᵁ H.hom.smoothLocus = H.hom.smoothLocus := by
    simp only [Scheme.Hom.preimage_smoothLocus_eq, α.hom.w]
  have hm : a.left (IsLocalRing.closedPoint ℂ) ∈ α.hom.left ⁻¹ᵁ H.hom.smoothLocus :=
    he.ge ha
  rw [Scheme.Hom.mem_preimage, hα'] at hm
  exact hx hm

private theorem torsorOrbitPullback (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) (s : 𝟙_ (Over complexPoint) ⟶ X) :
    IsPullback ((lift (𝟙 H) (toUnit H ≫ s) ≫ ModObj.smul (M := H) (X := X)).left)
      H.hom p.left (s.left ≫ p.left) := by
  let inc := (lift (𝟙 H) (toUnit H ≫ s)).left
  have hinc₁ : inc ≫ pullback.fst H.hom X.hom = 𝟙 H.left := by
    exact congrArg (fun f : H ⟶ H => f.left) (lift_fst (𝟙 H) (toUnit H ≫ s))
  have hinc₂ : inc ≫ pullback.snd H.hom X.hom = H.hom ≫ s.left := by
    exact congrArg (fun f : H ⟶ X => f.left) (lift_snd (𝟙 H) (toUnit H ≫ s))
  have hs : s.left ≫ X.hom = 𝟙 complexPoint := s.w
  have ho : IsPullback H.hom (inc ≫ pullback.fst H.hom X.hom)
      (s.left ≫ X.hom) H.hom := by
    rw [hinc₁, hs]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  have hi : IsPullback H.hom inc s.left (pullback.snd H.hom X.hom) :=
    ho.of_bot hinc₂.symm (IsPullback.of_hasPullback H.hom X.hom).flip
  exact hi.flip.paste_horiz (torsorSquare H X Y p hp)

private theorem torsorSmooth (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) [LocallyOfFiniteType H.hom] [IsIntegral X.left]
    [QuasiCompact X.hom] [Smooth X.hom] (hp : IsTorsor H X Y p) : Smooth p.left := by
  have hf := hp.1
  have hl := hp.2.1
  have hs := hp.2.2.1
  letI : IsIntegral Y.left := quotientIntegral p.left
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : IsNoetherian X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }
  have hgeneric : genericPoint X.left ∈ p.left.smoothLocus :=
    genericFormallySmooth p.left Y.hom
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints ⟨_, hgeneric⟩
    p.left.smoothLocus.2.isLocallyClosed
  obtain ⟨V, hxV, hV⟩ := smoothRestriction p.left hx
  let s : 𝟙_ (Over complexPoint) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x hxc) (pointOfClosedPoint_comp X.hom x hxc)
  let q := (lift (𝟙 H) (toUnit H ≫ s) ≫ ModObj.smul (M := H) (X := X)).left
  have hq : IsPullback q H.hom p.left (s.left ≫ p.left) :=
    torsorOrbitPullback H X Y p hp s
  let a : 𝟙_ (Over complexPoint) ⟶ H := η
  have ha : a ≫ (lift (𝟙 H) (toUnit H ≫ s) ≫ ModObj.smul (M := H) (X := X)) = s := by
    have h : a ≫ toUnit H = 𝟙 _ := (isTerminalTensorUnit).hom_ext _ _
    rw [comp_lift_assoc, Category.comp_id, ← Category.assoc, h, Category.id_comp]
    change (1 : 𝟙_ (Over complexPoint) ⟶ H) • s = s
    exact one_smul _ s
  have haV : a.left (IsLocalRing.closedPoint ℂ) ∈ q ⁻¹ᵁ V := by
    change q (a.left (IsLocalRing.closedPoint ℂ)) ∈ V
    have hl : a.left ≫ q = s.left :=
      congrArg (fun f : 𝟙_ (Over complexPoint) ⟶ X => f.left) ha
    have he : q (a.left (IsLocalRing.closedPoint ℂ)) = x := by
      calc
        _ = (a.left ≫ q) _ := (Scheme.Hom.comp_apply _ _ _).symm
        _ = s.left _ := congrArg (fun f : complexPoint ⟶ X.left =>
          f (IsLocalRing.closedPoint ℂ)) hl
        _ = x := pointOfClosedPoint_apply _ _ _ _
    rwa [he]
  have hW : Smooth ((q ⁻¹ᵁ V).ι ≫ H.hom) :=
    MorphismProperty.of_isPullback ((isPullback_morphismRestrict q V).paste_vert hq) hV
  have haS : a.left (IsLocalRing.closedPoint ℂ) ∈ H.hom.smoothLocus := by
    have hmem : ⟨_, haV⟩ ∈ (((q ⁻¹ᵁ V).ι ≫ H.hom).smoothLocus) := by
      rw [Scheme.Hom.smoothLocus_eq_top]
      trivial
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at hmem
    exact hmem
  have hH : Smooth H.hom := groupSmoothOfSmoothPoint H a haS
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (torsorSquare H X Y p hp).flip ⟨⟨hs, hf⟩, inferInstance⟩ inferInstance


private def torsorDifference (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) : pullback p.left p.left ⟶ H.left :=
  (torsorSquare H X Y p hp).isoPullback.inv ≫ pullback.fst H.hom X.hom

private theorem diagonal_torsorDifference (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) :
    pullback.diagonal p.left ≫ torsorDifference H X Y p hp =
      X.hom ≫ (η : 𝟙_ (Over complexPoint) ⟶ H).left := by
  let u : X ⟶ H ⊗ X := lift (toUnit X ≫ (η : 𝟙_ (Over complexPoint) ⟶ H)) (𝟙 X)
  have hact : u ≫ ModObj.smul (M := H) (X := X) = 𝟙 X := by
    have h := ModObj.one_smul (M := H) X
    change ((η : 𝟙_ (Over complexPoint) ⟶ H) ▷ X) ≫
      ModObj.smul (M := H) (X := X) = (λ_ X).hom at h
    have he : u = lift (toUnit X) (𝟙 X) ≫ (η ▷ X) := by
      exact (lift_whiskerRight (toUnit X) (𝟙 X) (η : 𝟙_ (Over complexPoint) ⟶ H)).symm
    rw [he, Category.assoc, h, lift_leftUnitor_hom]
  have hdiag : pullback.diagonal p.left ≫ (torsorSquare H X Y p hp).isoPullback.inv = u.left := by
    rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [pullback.diagonal_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      exact (congrArg (fun f : X ⟶ X => f.left) hact).symm
    · rw [pullback.diagonal_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
      exact (congrArg (fun f : X ⟶ X => f.left)
        (lift_snd (toUnit X ≫ (η : 𝟙_ (Over complexPoint) ⟶ H)) (𝟙 X))).symm
  rw [torsorDifference, ← Category.assoc, hdiag]
  exact congrArg (fun f : X ⟶ H => f.left) (lift_fst _ _)

private def torsorChartComparison (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left) :
    pullback r r ⟶ pullback H.hom (i ≫ X.hom) :=
  pullback.lift
    (pullback.map r r p.left p.left i i j hr hr ≫ torsorDifference H X Y p hp)
    (pullback.snd r r) (by
      simp only [torsorDifference, Category.assoc, pullback.condition,
        IsPullback.isoPullback_inv_snd_assoc, pullback.map, pullback.lift_snd_assoc])

private theorem torsorChartComparison_open (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left)
    [IsOpenImmersion i] [Mono j] :
    IsOpenImmersion (torsorChartComparison H X Y p hp i j r hr) := by
  let m := pullback.map H.hom (i ≫ X.hom) H.hom X.hom (𝟙 _) i (𝟙 _)
    (by simp) (by simp)
  have he : torsorChartComparison H X Y p hp i j r hr ≫ m =
      pullback.map r r p.left p.left i i j hr hr ≫ (torsorSquare H X Y p hp).isoPullback.inv := by
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
        torsorChartComparison, pullback.lift_fst, torsorDifference]
    · simp only [m, Category.assoc, pullback.map, pullback.lift_snd,
        torsorChartComparison, pullback.lift_snd_assoc, IsPullback.isoPullback_inv_snd,
        pullback.lift_snd]
  letI : IsOpenImmersion (torsorChartComparison H X Y p hp i j r hr ≫ m) := by
    rw [he]
    infer_instance
  exact IsOpenImmersion.of_comp _ m

private theorem torsorChartComparison_snd (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left) :
    torsorChartComparison H X Y p hp i j r hr ≫ pullback.snd H.hom (i ≫ X.hom) =
      pullback.snd r r := pullback.lift_snd _ _ _

private theorem diagonal_torsorChartComparison_fst
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left) :
    pullback.diagonal r ≫ torsorChartComparison H X Y p hp i j r hr ≫
        pullback.fst H.hom (i ≫ X.hom) =
      i ≫ X.hom ≫ (η : 𝟙_ (Over complexPoint) ⟶ H).left := by
  have hmap : pullback.diagonal r ≫ pullback.map r r p.left p.left i i j hr hr =
      i ≫ pullback.diagonal p.left := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, pullback.diagonal_fst_assoc,
        pullback.diagonal_snd_assoc, Category.comp_id]
  rw [torsorChartComparison, pullback.lift_fst, ← Category.assoc, hmap, Category.assoc,
    diagonal_torsorDifference]


private theorem cotangentSequence {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth S T] :
    Function.Injective (KaehlerDifferential.mapBaseChange R S T) ∧
      Function.Exact (KaehlerDifferential.mapBaseChange R S T)
        (KaehlerDifferential.map R S T T) ∧
      Function.Surjective (KaehlerDifferential.map R S T T) := by
  refine ⟨?_, KaehlerDifferential.exact_mapBaseChange_map R S T,
    KaehlerDifferential.map_surjective R S T⟩
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T x).1 hx
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem _

section Pushout

variable (K S A B : Type*) [CommRing K] [CommRing S] [CommRing A] [CommRing B]
  [Algebra K S] [Algebra K A] [Algebra K B] [Algebra S B] [Algebra A B]
  [IsScalarTower K S B] [IsScalarTower K A B] [Algebra.IsPushout K S A B]

private theorem kaehlerPushoutBaseChange :
    IsBaseChange B (KaehlerDifferential.map K S A B) := by
  apply IsBaseChange.of_equiv (KaehlerDifferential.tensorKaehlerEquiv K S A B)
  have h : (KaehlerDifferential.tensorKaehlerEquiv K S A B).toLinearMap.restrictScalars A ∘ₗ
      TensorProduct.mk A B Ω[A⁄K] 1 = KaehlerDifferential.map K S A B := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    simp
  exact LinearMap.congr_fun h

end Pushout

section AffineComparison

variable (K A R S T B D E : Type*)
  [CommRing K] [CommRing A] [CommRing R] [CommRing S] [CommRing T]
  [CommRing B] [CommRing D] [CommRing E]
  [Algebra K S] [Algebra K A] [Algebra K B] [Algebra S B] [Algebra A B]
  [IsScalarTower K S B] [IsScalarTower K A B] [Algebra.IsPushout K S A B]
  [Algebra S D] [Algebra B D] [Algebra A D]
  [IsScalarTower S B D] [IsScalarTower A B D]
  [Algebra.FormallyEtale B D]
  [Algebra R S] [Algebra R T] [Algebra R D] [Algebra T D]
  [IsScalarTower R S D] [IsScalarTower R T D] [Algebra.IsPushout R S T D]
  [Algebra D E] [Algebra A E] [Algebra T E]
  [IsScalarTower A D E] [IsScalarTower T D E]

private def groupCotangentInDiagonal :
    Ω[A⁄K] →ₗ[A] E ⊗[D] Ω[D⁄S] :=
  ((TensorProduct.mk D E Ω[D⁄S] 1).restrictScalars A).comp
    (((KaehlerDifferential.map S S B D).restrictScalars A).comp
      (KaehlerDifferential.map K S A B))

private def fiberCotangentInDiagonal :
    Ω[T⁄R] →ₗ[T] E ⊗[D] Ω[D⁄S] :=
  ((TensorProduct.mk D E Ω[D⁄S] 1).restrictScalars T).comp
    (KaehlerDifferential.map R S T D)

private theorem groupCotangentInDiagonal_baseChange :
    IsBaseChange E (groupCotangentInDiagonal K A S B D E) :=
  ((kaehlerPushoutBaseChange K S A B).comp
    (KaehlerDifferential.isBaseChange_of_formallyEtale S B D)).comp
      (TensorProduct.isBaseChange D Ω[D⁄S] E)

private theorem fiberCotangentInDiagonal_baseChange :
    IsBaseChange E (fiberCotangentInDiagonal R S T D E) :=
  (kaehlerPushoutBaseChange R S T D).comp (TensorProduct.isBaseChange D Ω[D⁄S] E)

private theorem groupCotangentInDiagonal_d (a : A) :
    groupCotangentInDiagonal K A S B D E (KaehlerDifferential.D K A a) =
      1 ⊗ₜ[D] KaehlerDifferential.D S D (algebraMap A D a) := by
  simp [groupCotangentInDiagonal, IsScalarTower.algebraMap_apply A B D]

private theorem fiberCotangentInDiagonal_d (t : T) :
    fiberCotangentInDiagonal R S T D E (KaehlerDifferential.D R T t) =
      1 ⊗ₜ[D] KaehlerDifferential.D S D (algebraMap T D t) := by
  simp [fiberCotangentInDiagonal]

end AffineComparison


private def AffineChartRight (T : Type) := ULift.{0} T

local instance (T : Type) [CommRing T] : CommRing (AffineChartRight T) :=
  inferInstanceAs (CommRing (ULift.{0} T))

private def affineChartRightEquiv (T : Type) [CommRing T] : AffineChartRight T ≃+* T :=
  show ULift.{0} T ≃+* T from ULift.ringEquiv

-- Same-source pullbacks use a tagged copy for the second occurrence of V.
open ModuleCat

section ScalarSquares

open ModuleCat
open scoped ModuleCat
universe u

private def extensionSquare {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {f' : R' ⟶ S'} {g : R ⟶ R'} {h : S ⟶ S'}
    (sq : g ≫ f' = f ≫ h) {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
    (k : M ⟶ (restrictScalars g.hom).obj M') :
    (extendScalars f.hom).obj M ⟶ (restrictScalars h.hom).obj ((extendScalars f'.hom).obj M') :=
  ((extendRestrictScalarsAdj f.hom).homEquiv _ _).symm <|
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f.hom).obj
      ((ModuleCat.restrictScalars h.hom).obj ((extendScalars f'.hom).obj M')))
      { toFun := fun x => (extendRestrictScalarsAdj f'.hom).unit.app M' (k x)
        map_add' := fun x y => by
          change (extendRestrictScalarsAdj f'.hom).unit.app M' (k (x + y)) = _
          rw [show k (x + y) = k x + k y from k.hom.map_add x y]
          exact ((extendRestrictScalarsAdj f'.hom).unit.app M').hom.map_add (k x) (k y)
        map_smul' := fun a x => by
          have hs : f' (g a) = h (f a) :=
            congrArg (fun l : R ⟶ S' => l a) sq
          change (extendRestrictScalarsAdj f'.hom).unit.app M' (k (a • x)) =
            h (f a) • (show (extendScalars f'.hom).obj M' from
                (extendRestrictScalarsAdj f'.hom).unit.app M' (k x))
          rw [show k (a • x) = (g a) • (show M' from k x) from k.hom.map_smul a x]
          exact ((extendRestrictScalarsAdj f'.hom).unit.app M').hom.map_smul (g a) (k x) |>.trans
            (congrArg (fun b : S' => b • (show (extendScalars f'.hom).obj M' from
              (extendRestrictScalarsAdj f'.hom).unit.app M' (k x))) hs) }

private theorem extensionSquare_tmul_one {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {f' : R' ⟶ S'} {g : R ⟶ R'} {h : S ⟶ S'}
    (sq : g ≫ f' = f ≫ h) {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
    (k : M ⟶ (restrictScalars g.hom).obj M') (x : M) :
    extensionSquare sq k ((extendRestrictScalarsAdj f.hom).unit.app M x) =
      (extendRestrictScalarsAdj f'.hom).unit.app M' (k x) := by
  rw [extendRestrictScalarsAdj_unit_app_apply]
  change ((extendRestrictScalarsAdj f.hom).homEquiv _ _ (extensionSquare sq k)) x = _
  unfold extensionSquare
  erw [Equiv.apply_symm_apply]
  rfl

private theorem extension_hom_ext {R S : CommRingCat.{u}} (f : R ⟶ S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {a b : (extendScalars f.hom).obj M ⟶ N}
    (eq : ∀ x : M, a ((extendRestrictScalarsAdj f.hom).unit.app M x) =
      b ((extendRestrictScalarsAdj f.hom).unit.app M x)) : a = b := by
  apply ((extendRestrictScalarsAdj f.hom).homEquiv M N).injective
  ext x
  change a ((extendRestrictScalarsAdj f.hom).unit.app M x) =
    b ((extendRestrictScalarsAdj f.hom).unit.app M x)
  exact eq x

private def restrictIdMap {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    M ⟶ (ModuleCat.restrictScalars (𝟙 R : R ⟶ R).hom).obj M :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (𝟙 R : R ⟶ R).hom).obj M)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end ScalarSquares

private abbrev extendModule {R T : CommRingCat} (f : R ⟶ T) (M : ModuleCat R) :
    ModuleCat T := (extendScalars f.hom).obj M

private abbrev oneTensor {R T : CommRingCat} (f : R ⟶ T) (M : ModuleCat R)
    (x : M) : extendModule f M := (extendRestrictScalarsAdj f.hom).unit.app M x

private structure CotangentChart {K A R T S D : CommRingCat}
    (h : K ⟶ A) (u : A ⟶ K) (s : K ⟶ T) (r : R ⟶ T)
    (j : S ⟶ D) (δ : D ⟶ T) (α : A ⟶ D) (β : T ⟶ D) where
  group : extendModule s (extendModule u (CommRingCat.KaehlerDifferential h)) ≅
    extendModule δ (CommRingCat.KaehlerDifferential j)
  fiber : CommRingCat.KaehlerDifferential r ≅ extendModule δ (CommRingCat.KaehlerDifferential j)
  group_d (a : A) :
    group.hom (oneTensor s _ (oneTensor u _ (CommRingCat.KaehlerDifferential.d a))) =
      oneTensor δ _ (CommRingCat.KaehlerDifferential.d (α a))
  fiber_d (t : T) :
    fiber.hom (CommRingCat.KaehlerDifferential.d t) =
      oneTensor δ _ (CommRingCat.KaehlerDifferential.d (β t))

private def affineTorsorCotangentChart
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left)
    [IsAffine H.left] [IsAffine U] [IsAffine V] [IsOpenImmersion i] [Mono j] :
    CotangentChart H.hom.appTop ((η : 𝟙_ (Over complexPoint) ⟶ H).left.appTop)
      (i ≫ X.hom).appTop r.appTop
      ((affineChartRightEquiv Γ(V, ⊤)).toCommRingCatIso.hom ≫ (pullback.snd r r).appTop)
      (pullback.diagonal r).appTop
      ((torsorChartComparison H X Y p hp i j r hr ≫ pullback.fst H.hom (i ≫ X.hom)).appTop)
      (pullback.fst r r).appTop := by
  classical
  let K := Γ(complexPoint, ⊤)
  let A := Γ(H.left, ⊤)
  let R := Γ(U, ⊤)
  let T := Γ(V, ⊤)
  let E := T
  let u : complexPoint ⟶ H.left := (η : 𝟙_ (Over complexPoint) ⟶ H).left
  let S := AffineChartRight T
  let s := i ≫ X.hom
  let B := Γ(pullback H.hom s, ⊤)
  let D := Γ(pullback r r, ⊤)
  let β := torsorChartComparison H X Y p hp i j r hr
  let e : CommRingCat.of S ≅ Γ(V, ⊤) :=
    (affineChartRightEquiv T).toCommRingCatIso
  letI : Algebra K A := H.hom.appTop.hom.toAlgebra
  letI : Algebra K T := s.appTop.hom.toAlgebra
  letI : Algebra A K := u.appTop.hom.toAlgebra
  letI : Algebra R T := r.appTop.hom.toAlgebra
  letI : Algebra K S := (s.appTop ≫ e.inv).hom.toAlgebra
  letI : Algebra R S := (r.appTop ≫ e.inv).hom.toAlgebra
  letI : Algebra A B := (pullback.fst H.hom s).appTop.hom.toAlgebra
  letI : Algebra S B := (e.hom ≫ (pullback.snd H.hom s).appTop).hom.toAlgebra
  letI : Algebra K B := (H.hom.appTop ≫ (pullback.fst H.hom s).appTop).hom.toAlgebra
  letI : Algebra B D := β.appTop.hom.toAlgebra
  letI : Algebra D E := (pullback.diagonal r).appTop.hom.toAlgebra
  letI : Algebra S D := (e.hom ≫ (pullback.snd r r).appTop).hom.toAlgebra
  letI : Algebra T D := (pullback.fst r r).appTop.hom.toAlgebra
  letI : Algebra R D := (r.appTop ≫ (pullback.fst r r).appTop).hom.toAlgebra
  letI : Algebra A D := ((pullback.fst H.hom s).appTop ≫ β.appTop).hom.toAlgebra
  letI : Algebra A E := (u.appTop ≫ s.appTop).hom.toAlgebra
  letI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K S B := IsScalarTower.of_algebraMap_eq' (by
    symm
    change ((s.appTop ≫ e.inv) ≫ (e.hom ≫ (pullback.snd H.hom s).appTop)).hom =
      (H.hom.appTop ≫ (pullback.fst H.hom s).appTop).hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Scheme.Hom.comp_appTop]
    rw [pullback.condition])
  letI : IsScalarTower R T D := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq' (by
    symm
    change ((r.appTop ≫ e.inv) ≫ (e.hom ≫ (pullback.snd r r).appTop)).hom =
      (r.appTop ≫ (pullback.fst r r).appTop).hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Scheme.Hom.comp_appTop]
    rw [pullback.condition])
  letI : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S B D := IsScalarTower.of_algebraMap_eq' (by
    symm
    change ((e.hom ≫ (pullback.snd H.hom s).appTop) ≫ β.appTop).hom =
      (e.hom ≫ (pullback.snd r r).appTop).hom
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, torsorChartComparison_snd])
  letI : IsScalarTower T D E := IsScalarTower.of_algebraMap_eq' (by
    symm
    change ((pullback.fst r r).appTop ≫ (pullback.diagonal r).appTop).hom = RingHom.id T
    rw [← Scheme.Hom.comp_appTop, pullback.diagonal_fst, Scheme.Hom.id_appTop]
    rfl)
  letI : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq' (by
    symm
    change (((pullback.fst H.hom s).appTop ≫ β.appTop) ≫
      (pullback.diagonal r).appTop).hom =
      (u.appTop ≫ s.appTop).hom
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      Category.assoc, diagonal_torsorChartComparison_fst])
  letI : Algebra.IsPushout K S A B := CommRingCat.isPushout_iff_isPushout.mp (by
    change IsPushout (s.appTop ≫ e.inv) H.hom.appTop
      (e.hom ≫ (pullback.snd H.hom s).appTop) (pullback.fst H.hom s).appTop
    exact ((isPushout_appTop_of_isPullback (IsPullback.of_hasPullback H.hom s)).flip).of_iso
      (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp))
  letI : Algebra.IsPushout R S T D := CommRingCat.isPushout_iff_isPushout.mp (by
    change IsPushout (r.appTop ≫ e.inv) r.appTop
      (e.hom ≫ (pullback.snd r r).appTop) (pullback.fst r r).appTop
    exact ((isPushout_appTop_of_isPullback (IsPullback.of_hasPullback r r)).flip).of_iso
      (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp))
  letI : IsOpenImmersion β := torsorChartComparison_open H X Y p hp i j r hr
  letI : IsAffine (pullback H.hom s) := inferInstanceAs (IsAffine (pullback H.hom s))
  letI : IsAffine (pullback r r) := inferInstanceAs (IsAffine (pullback r r))
  letI : Algebra.Etale B D := (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := β)).mp inferInstance


  let g := (AlgebraTensorModule.cancelBaseChange A K E E Ω[A⁄K]) ≪≫ₗ
    (groupCotangentInDiagonal_baseChange K A S B D E).equiv
  let f := (TensorProduct.lid T Ω[T⁄R]).symm ≪≫ₗ
    (fiberCotangentInDiagonal_baseChange R S T D E).equiv
  refine ⟨g.toModuleIso, f.toModuleIso, ?_, ?_⟩
  · intro a
    change g (1 ⊗ₜ[K] (1 ⊗ₜ[A] KaehlerDifferential.D K A a)) = _
    simp only [g, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      IsBaseChange.equiv_tmul, groupCotangentInDiagonal_d]
    rfl
  · intro t
    change f (KaehlerDifferential.D R T t) = _
    simp only [f, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
      IsBaseChange.equiv_tmul, fiberCotangentInDiagonal_d, one_smul]
    rfl

set_option maxHeartbeats 2000000 in
private theorem CotangentChart.natural
    {K A R T S D R' T' S' D' : CommRingCat.{0}}
    {h : K ⟶ A} {u : A ⟶ K} {s : K ⟶ T} {r : R ⟶ T}
    {j : S ⟶ D} {δ : D ⟶ T} {α : A ⟶ D} {β : T ⟶ D}
    {s' : K ⟶ T'} {r' : R' ⟶ T'} {j' : S' ⟶ D'} {δ' : D' ⟶ T'}
    {α' : A ⟶ D'} {β' : T' ⟶ D'}
    (c : CotangentChart h u s r j δ α β) (c' : CotangentChart h u s' r' j' δ' α' β')
    {φR : R ⟶ R'} {φT : T ⟶ T'} {φS : S ⟶ S'} {φD : D ⟶ D'}
    (hs : 𝟙 K ≫ s' = s ≫ φT) (hr : φR ≫ r' = r ≫ φT)
    (hj : φS ≫ j' = j ≫ φD) (hd : φD ≫ δ' = δ ≫ φT)
    (ha : α ≫ φD = α') (hb : β ≫ φD = φT ≫ β')
    (x : extendModule s (extendModule u (CommRingCat.KaehlerDifferential h))) :
    CommRingCat.KaehlerDifferential.map hr (c.fiber.inv (c.group.hom x)) =
      c'.fiber.inv (c'.group.hom (extensionSquare hs
        (restrictIdMap (extendModule u (CommRingCat.KaehlerDifferential h))) x)) := by
  let W := extendModule u (CommRingCat.KaehlerDifferential h)
  let fg := extensionSquare hs (restrictIdMap W)
  have fg_one (y : W) : fg (oneTensor s W y) = oneTensor s' W y :=
    extensionSquare_tmul_one hs (restrictIdMap W) y
  let fd := extensionSquare hd (CommRingCat.KaehlerDifferential.map hj)
  have fd_one (z : CommRingCat.KaehlerDifferential j) :
      fd (oneTensor δ _ z) = oneTensor δ' _ (CommRingCat.KaehlerDifferential.map hj z) :=
    extensionSquare_tmul_one hd (CommRingCat.KaehlerDifferential.map hj) z
  let ff := CommRingCat.KaehlerDifferential.map hr
  let rt := ModuleCat.restrictScalars φT.hom
  have eg : c.group.hom ≫ fd = fg ≫ rt.map c'.group.hom := by
    apply extension_hom_ext s
    let dest := (ModuleCat.restrictScalars s.hom).obj
      (rt.obj (extendModule δ' (CommRingCat.KaehlerDifferential j')))
    let a : W ⟶ dest := (extendRestrictScalarsAdj s.hom).unit.app W ≫
      (ModuleCat.restrictScalars s.hom).map (c.group.hom ≫ fd)
    let b : W ⟶ dest := (extendRestrictScalarsAdj s.hom).unit.app W ≫
      (ModuleCat.restrictScalars s.hom).map (fg ≫ rt.map c'.group.hom)
    have e : a = b := by
      apply extension_hom_ext u
      let f : CommRingCat.KaehlerDifferential h ⟶ _ := (extendRestrictScalarsAdj u.hom).homEquiv _ dest a
      let g : CommRingCat.KaehlerDifferential h ⟶ _ := (extendRestrictScalarsAdj u.hom).homEquiv _ dest b
      have ee : f = g := by
        apply CommRingCat.KaehlerDifferential.ext
        intro z
        change fd (c.group.hom (oneTensor s W (oneTensor u _ (CommRingCat.KaehlerDifferential.d z)))) =
          c'.group.hom (fg (oneTensor s W (oneTensor u _ (CommRingCat.KaehlerDifferential.d z))))
        rw [c.group_d, fd_one, CommRingCat.KaehlerDifferential.map_d, fg_one, c'.group_d]
        exact congrArg (fun z' : D' => oneTensor δ' (CommRingCat.KaehlerDifferential j')
          (CommRingCat.KaehlerDifferential.d z')) (congrArg (fun w : A ⟶ D' => w z) ha)
      intro y
      exact congrArg (fun v : CommRingCat.KaehlerDifferential h ⟶
        (restrictScalars u.hom).obj dest => v y) ee
    intro y
    exact congrArg (fun m : W ⟶ dest => m y) e
  have ef : c.fiber.hom ≫ fd = ff ≫ rt.map c'.fiber.hom := by
    apply CommRingCat.KaehlerDifferential.ext
    intro t
    change fd (c.fiber.hom (CommRingCat.KaehlerDifferential.d t)) =
      c'.fiber.hom (ff (CommRingCat.KaehlerDifferential.d t))
    dsimp only [ff]
    rw [c.fiber_d, fd_one, CommRingCat.KaehlerDifferential.map_d,
      CommRingCat.KaehlerDifferential.map_d, c'.fiber_d]
    exact congrArg (fun t' : D' => oneTensor δ' (CommRingCat.KaehlerDifferential j')
      (CommRingCat.KaehlerDifferential.d t')) (congrArg (fun w : T ⟶ D' => w t) hb)
  apply c'.fiber.toLinearEquiv.injective
  have h1 := congrArg (fun f : CommRingCat.KaehlerDifferential r ⟶
    rt.obj (extendModule δ' (CommRingCat.KaehlerDifferential j')) =>
    f (c.fiber.inv (c.group.hom x))) ef
  have h2 := congrArg (fun f : extendModule s W ⟶
    rt.obj (extendModule δ' (CommRingCat.KaehlerDifferential j')) => f x) eg
  change fd (c.fiber.hom (c.fiber.inv (c.group.hom x))) =
    c'.fiber.hom (ff (c.fiber.inv (c.group.hom x))) at h1
  change fd (c.group.hom x) = c'.group.hom (fg x) at h2
  change c'.fiber.hom (ff (c.fiber.inv (c.group.hom x))) =
    c'.fiber.hom (c'.fiber.inv (c'.group.hom (fg x)))
  have hl : c.fiber.hom (c.fiber.inv (c.group.hom x)) = c.group.hom x :=
    congrArg (fun k : extendModule δ (CommRingCat.KaehlerDifferential j) ⟶
      extendModule δ (CommRingCat.KaehlerDifferential j) => k (c.group.hom x)) c.fiber.inv_hom_id
  have hr' : c'.fiber.hom (c'.fiber.inv (c'.group.hom (fg x))) = c'.group.hom (fg x) :=
    congrArg (fun k : extendModule δ' (CommRingCat.KaehlerDifferential j') ⟶
      extendModule δ' (CommRingCat.KaehlerDifferential j') => k (c'.group.hom (fg x))) c'.fiber.inv_hom_id
  exact h1.symm.trans ((congrArg (fun z : extendModule δ _ => fd z) hl).trans (h2.trans hr'.symm))

private theorem torsorChartComparison_fst_natural
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V U' V' : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left)
    (i' : V' ⟶ X.left) (j' : U' ⟶ Y.left) (r' : V' ⟶ U') (hr' : r' ≫ j' = i' ≫ p.left)
    (a : U' ⟶ U) (b : V' ⟶ V) (e : r' ≫ a = b ≫ r)
    (eb : b ≫ i = i') (ea : a ≫ j = j') :
    pullback.map r' r' r r b b a e e ≫
        torsorChartComparison H X Y p hp i j r hr ≫ pullback.fst H.hom (i ≫ X.hom) =
      torsorChartComparison H X Y p hp i' j' r' hr' ≫ pullback.fst H.hom (i' ≫ X.hom) := by
  have hmap : pullback.map r' r' r r b b a e e ≫ pullback.map r r p.left p.left i i j hr hr =
      pullback.map r' r' p.left p.left i' i' j' hr' hr' := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, eb]
  simp only [torsorChartComparison, pullback.lift_fst]
  rw [← Category.assoc, hmap]

private theorem torsorChartRestriction_diagonal
    {U V U' V' : Scheme} (r : V ⟶ U) (r' : V' ⟶ U')
    (a : U' ⟶ U) (b : V' ⟶ V) (e : r' ≫ a = b ≫ r) :
    pullback.diagonal r' ≫ pullback.map r' r' r r b b a e e = b ≫ pullback.diagonal r := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd,
      pullback.diagonal_fst_assoc, pullback.diagonal_snd_assoc,
      pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id]

private def taggedRestriction {V V' : Scheme} (b : V' ⟶ V) :
    CommRingCat.of (AffineChartRight Γ(V, ⊤)) ⟶ CommRingCat.of (AffineChartRight Γ(V', ⊤)) :=
  (affineChartRightEquiv Γ(V, ⊤)).toCommRingCatIso.hom ≫ b.appTop ≫
    (affineChartRightEquiv Γ(V', ⊤)).toCommRingCatIso.inv

set_option maxHeartbeats 800000 in
private theorem affineTorsorCotangentChart_natural
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) (hp : IsTorsor H X Y p) {U V U' V' : Scheme}
    (i : V ⟶ X.left) (j : U ⟶ Y.left) (r : V ⟶ U) (hr : r ≫ j = i ≫ p.left)
    (i' : V' ⟶ X.left) (j' : U' ⟶ Y.left) (r' : V' ⟶ U') (hr' : r' ≫ j' = i' ≫ p.left)
    [IsAffine H.left] [IsAffine U] [IsAffine V] [IsAffine U'] [IsAffine V']
    [IsOpenImmersion i] [IsOpenImmersion i'] [Mono j] [Mono j']
    (a : U' ⟶ U) (b : V' ⟶ V) (e : r' ≫ a = b ≫ r)
    (eb : b ≫ i = i') (ea : a ≫ j = j')
    (w : extendModule ((η : 𝟙_ (Over complexPoint) ⟶ H).left.appTop)
      (CommRingCat.KaehlerDifferential H.hom.appTop)) :
    let c := affineTorsorCotangentChart H X Y p hp i j r hr
    let c' := affineTorsorCotangentChart H X Y p hp i' j' r' hr'
    let he : a.appTop ≫ r'.appTop = r.appTop ≫ b.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, e]
    CommRingCat.KaehlerDifferential.map he
      (c.fiber.inv (c.group.hom (oneTensor (i ≫ X.hom).appTop _ w))) =
      c'.fiber.inv (c'.group.hom (oneTensor (i' ≫ X.hom).appTop _ w)) := by
  dsimp only
  let m := pullback.map r' r' r r b b a e e
  let hs : 𝟙 Γ(complexPoint, ⊤) ≫ (i' ≫ X.hom).appTop =
      (i ≫ X.hom).appTop ≫ b.appTop := by
    rw [Category.id_comp, ← Scheme.Hom.comp_appTop, ← Category.assoc, eb]
  let hj : taggedRestriction b ≫ ((affineChartRightEquiv Γ(V', ⊤)).toCommRingCatIso.hom ≫
      (pullback.snd r' r').appTop) =
      ((affineChartRightEquiv Γ(V, ⊤)).toCommRingCatIso.hom ≫ (pullback.snd r r).appTop) ≫ m.appTop := by
    simp only [taggedRestriction, Category.assoc, Iso.inv_hom_id_assoc]
    have h : b.appTop ≫ (pullback.snd r' r').appTop =
        (pullback.snd r r).appTop ≫ m.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
      rw [show m ≫ pullback.snd r r = pullback.snd r' r' ≫ b from pullback.lift_snd _ _ _]
    rw [← h]
  let hd : m.appTop ≫ (pullback.diagonal r').appTop = (pullback.diagonal r).appTop ≫ b.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, torsorChartRestriction_diagonal r r' a b e]
  let ha : (torsorChartComparison H X Y p hp i j r hr ≫ pullback.fst H.hom (i ≫ X.hom)).appTop ≫
      m.appTop =
      (torsorChartComparison H X Y p hp i' j' r' hr' ≫ pullback.fst H.hom (i' ≫ X.hom)).appTop := by
    rw [← Scheme.Hom.comp_appTop, torsorChartComparison_fst_natural H X Y p hp i j r hr i' j' r' hr' a b e eb ea]
  let hb : (pullback.fst r r).appTop ≫ m.appTop = b.appTop ≫ (pullback.fst r' r').appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    rw [show m ≫ pullback.fst r r = pullback.fst r' r' ≫ b from pullback.lift_fst _ _ _]
  have hn := CotangentChart.natural
    (affineTorsorCotangentChart H X Y p hp i j r hr)
    (affineTorsorCotangentChart H X Y p hp i' j' r' hr') hs
    (by rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, e]) hj hd ha hb
    (oneTensor (i ≫ X.hom).appTop _ w)
  rw [extensionSquare_tmul_one] at hn
  exact hn


section DifferentialTransfer

open scoped ModuleCat

private theorem differentialMap_comp
    {A B A' B' A'' B'' : CommRingCat}
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}
    {g : A ⟶ A'} {g' : A' ⟶ A''} {h : B ⟶ B'} {h' : B' ⟶ B''}
    {a : A ⟶ A''} {b : B ⟶ B''}
    (e : g ≫ f' = f ≫ h) (e' : g' ≫ f'' = f' ≫ h')
    (ea : a ≫ f'' = f ≫ b) (eb : b = h ≫ h') (x : CommRingCat.KaehlerDifferential f) :
    CommRingCat.KaehlerDifferential.map e' (CommRingCat.KaehlerDifferential.map e x) = CommRingCat.KaehlerDifferential.map ea x := by
  let m := CommRingCat.KaehlerDifferential.map e ≫ (restrictScalars h.hom).map (CommRingCat.KaehlerDifferential.map e') ≫
    (restrictScalarsComp' h.hom h'.hom b.hom (congrArg CommRingCat.Hom.hom eb)).inv.app (CommRingCat.KaehlerDifferential f'')
  have hm : m = CommRingCat.KaehlerDifferential.map ea := by
    apply CommRingCat.KaehlerDifferential.ext
    intro t
    change CommRingCat.KaehlerDifferential.map e' (CommRingCat.KaehlerDifferential.map e (CommRingCat.KaehlerDifferential.d t)) = CommRingCat.KaehlerDifferential.map ea (CommRingCat.KaehlerDifferential.d t)
    rw [CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d, eb]
    rfl
  exact congrArg (fun q : CommRingCat.KaehlerDifferential f ⟶ (restrictScalars b.hom).obj (CommRingCat.KaehlerDifferential f'') => q x) hm

private theorem differentialMap_id {A B : CommRingCat} (f : A ⟶ B) (x : CommRingCat.KaehlerDifferential f) :
    CommRingCat.KaehlerDifferential.map (g := 𝟙 A) (g' := 𝟙 B) (by simp) x = x := by
  have eq : CommRingCat.KaehlerDifferential.map (f := f) (f' := f) (g := 𝟙 A) (g' := 𝟙 B) (by simp) =
      restrictIdMap (CommRingCat.KaehlerDifferential f) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro t
    rw [CommRingCat.KaehlerDifferential.map_d]
    rfl
  exact congrArg (fun q : CommRingCat.KaehlerDifferential f ⟶ (restrictScalars (𝟙 B : B ⟶ B).hom).obj (CommRingCat.KaehlerDifferential f) => q x) eq

private theorem differentialMap_bijective {A B A' B' : CommRingCat} {f : A ⟶ B} {f' : A' ⟶ B'}
    (iso : Arrow.mk f ≅ Arrow.mk f') :
    Function.Bijective (CommRingCat.KaehlerDifferential.map iso.hom.w) := by
  let m := CommRingCat.KaehlerDifferential.map iso.hom.w
  let n := CommRingCat.KaehlerDifferential.map iso.inv.w
  have hh := congrArg CommaMorphism.right iso.hom_inv_id
  have hi := congrArg CommaMorphism.right iso.inv_hom_id
  have h₁ (x : CommRingCat.KaehlerDifferential f) : n (m x) = x :=
    (differentialMap_comp iso.hom.w iso.inv.w (by simp)
      (show 𝟙 B = iso.hom.right ≫ iso.inv.right from hh.symm) x).trans (differentialMap_id f x)
  have h₂ (x : CommRingCat.KaehlerDifferential f') : m (n x) = x :=
    (differentialMap_comp iso.inv.w iso.hom.w (by simp)
      (show 𝟙 B' = iso.inv.right ≫ iso.hom.right from hi.symm) x).trans (differentialMap_id f' x)
  exact ⟨(show Function.LeftInverse n m from h₁).injective,
    (show Function.RightInverse n m from h₂).surjective⟩

end DifferentialTransfer

section Determinants

variable {R L M N P : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private theorem append_update_left {n r : ℕ} [DecidableEq (Fin n)] (v : Fin n → M) (w : Fin r → M)
    (k : Fin n) (a : M) :
    Fin.append (Function.update v k a) w =
      Function.update (Fin.append v w) (Fin.castAdd r k) a := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : j = k
    · subst j
      simp
    · have hh : Fin.castAdd r j ≠ Fin.castAdd r k := fun e => h (Fin.castAdd_injective n r e)
      simp [h, hh]
  · have hh : Fin.natAdd n j ≠ Fin.castAdd r k := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    simp [hh]

private theorem append_update_right {n r : ℕ} (v : Fin n → M) (w : Fin r → M)
    (k : Fin r) (a : M) :
    Fin.append v (Function.update w k a) =
      Function.update (Fin.append v w) (Fin.natAdd n k) a := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have hh : Fin.castAdd r j ≠ Fin.natAdd n k := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    simp [hh]
  · by_cases h : j = k
    · subst j
      simp
    · have hh : Fin.natAdd n j ≠ Fin.natAdd n k := fun e => h (Fin.natAdd_injective r n e)
      simp [h, hh]

private def alternatingWithTail {n r : ℕ} (f : M [⋀^Fin (n + r)]→ₗ[R] P)
    (w : Fin r → M) : M [⋀^Fin n]→ₗ[R] P where
  toFun v := f (Fin.append v w)
  map_update_add' v k a b := by
    change f (Fin.append (Function.update v k (a + b)) w) = _
    change _ = f (Fin.append (Function.update v k a) w) + f (Fin.append (Function.update v k b) w)
    rw [append_update_left, append_update_left, append_update_left]
    exact f.map_update_add (Fin.append v w) (Fin.castAdd r k) a b
  map_update_smul' v k a b := by
    change f (Fin.append (Function.update v k (a • b)) w) =
      a • f (Fin.append (Function.update v k b) w)
    rw [append_update_left, append_update_left]
    exact f.map_update_smul (Fin.append v w) (Fin.castAdd r k) a b
  map_eq_zero_of_eq' v j k h hjk :=
    f.map_eq_zero_of_eq (Fin.append v w)
      (i := Fin.castAdd r j) (j := Fin.castAdd r k) (by simpa using h)
      (fun e => hjk (Fin.castAdd_injective n r e))

private def wedgeWithLifts {n r : ℕ} (i : L →ₗ[R] M) (w : Fin r → M) :
    ⋀[R]^n L →ₗ[R] ⋀[R]^(n + r) M :=
  exteriorPower.alternatingMapLinearEquiv
    ((alternatingWithTail (exteriorPower.ιMulti R (n + r)) w).compLinearMap i)

private theorem wedgeWithLifts_ιMulti {n r : ℕ} (i : L →ₗ[R] M) (w : Fin r → M)
    (v : Fin n → L) :
    wedgeWithLifts i w (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti R (n + r) (Fin.append (i ∘ v) w) := by
  rw [wedgeWithLifts, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private def topExteriorBasis {n : ℕ} (b : Basis (Fin n) R M) : Basis Unit R (⋀[R]^n M) := by
  classical
  let f : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  haveI : Unique (Set.powersetCard (Fin n) n) := ⟨⟨f⟩, fun s =>
    Subtype.ext (Finset.eq_univ_of_card _ (by simpa using s.2))⟩
  exact (b.exteriorPower n).reindex (Equiv.ofUnique _ _)

private theorem topExteriorBasis_apply {n : ℕ} (b : Basis (Fin n) R M) :
    topExteriorBasis b () = exteriorPower.ιMulti R n b := by
  classical
  simp only [topExteriorBasis, Basis.reindex_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family]
  congr 1
  funext j
  apply congrArg b
  change (Finset.univ.orderEmbOfFin (by simp : (Finset.univ : Finset (Fin n)).card = n)) j = j
  exact congrFun (Finset.orderEmbOfFin_unique _ (f := id) (fun _ => Finset.mem_univ _) strictMono_id).symm j

private theorem wedgeWithLifts_independent {n r : ℕ} (b : Basis (Fin n) R L)
    (i : L →ₗ[R] M) (q : M →ₗ[R] N) (h : Function.Exact i q)
    (w w' : Fin r → M) (hw : ∀ k, q (w k) = q (w' k)) :
    wedgeWithLifts (n := n) i w = wedgeWithLifts (n := n) i w' := by
  apply (topExteriorBasis b).ext
  intro u
  cases u
  simp only [topExteriorBasis_apply, wedgeWithLifts_ιMulti]
  let a := exteriorPower.ιMulti R (n + r) (M := M)
  suffices e : ∀ (s t : Fin r → M), (∀ k, q (s k) = q (t k)) →
      a (Fin.append (i ∘ b) s) = a (Fin.append (i ∘ b) t) by exact e w w' hw
  intro s t hst
  classical
  have update_eq (v : Fin r → M) (k : Fin r) (z : L) :
      a (Fin.append (i ∘ b) (Function.update v k (v k + i z))) =
        a (Fin.append (i ∘ b) v) := by
    have hu : Function.update (Fin.append (i ∘ b) v) (Fin.natAdd n k) (v k) =
        Fin.append (i ∘ b) v := by
      rw [← Fin.append_right (i ∘ b) v k, Function.update_eq_self]
    rw [append_update_right, a.map_update_add, hu]
    suffices a (Function.update (Fin.append (i ∘ b) v) (Fin.natAdd n k) (i z)) = 0 by
      rw [this, add_zero]
    conv in (i z) => rw [← b.sum_repr z]
    rw [map_sum, a.map_update_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, a.map_update_smul]
    refine smul_eq_zero_of_right _ ?_
    apply a.map_eq_zero_of_eq (i := Fin.castAdd r j) (j := Fin.natAdd n k)
    · have hne : Fin.castAdd r j ≠ Fin.natAdd n k := by
        intro e
        have := congrArg Fin.val e
        simp at this
        omega
      simp [hne]
    · intro e
      have := congrArg Fin.val e
      simp at this
      omega
  have step (v : Fin r → M) (k : Fin r) (hv : q (v k) = q (t k)) :
      a (Fin.append (i ∘ b) (Function.update v k (t k))) = a (Fin.append (i ∘ b) v) := by
    obtain ⟨z, hz⟩ := (h (t k - v k)).1 (by simp [hv])
    rw [← show v k + i z = t k by rw [hz]; abel]
    exact update_eq v k z
  have patch (u : Finset (Fin r)) :
      a (Fin.append (i ∘ b) (fun k => if k ∈ u then t k else s k)) =
        a (Fin.append (i ∘ b) s) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert k u hk ih =>
      let v : Fin r → M := fun k => if k ∈ u then t k else s k
      have he : (fun j => if j ∈ insert k u then t j else s j) =
          Function.update v k (t k) := by
        funext j
        by_cases hj : j = k <;> simp [hj, v]
      rw [he, step _ _ (by simpa [v, hk] using hst k)]
      exact ih
  simpa using (patch Finset.univ).symm


private def exactSequenceBasis {n r : ℕ} (b : Basis (Fin n) R L)
    (c : Basis (Fin r) R N) (i : L →ₗ[R] M) (q : M →ₗ[R] N)
    (hi : Function.Injective i) (h : Function.Exact i q)
    (w : Fin r → M) (hw : ∀ j, q (w j) = c j) : Basis (Fin (n + r)) R M := by
  let s := c.constr R w
  have hs : q.comp s = LinearMap.id := by
    apply c.ext
    intro j
    simpa [s] using hw j
  have hqs (x : N) : q (s x) = x := LinearMap.congr_fun hs x
  have hqi (x : L) : q (i x) = 0 := h.apply_apply_eq_zero x
  let e : (L × N) ≃ₗ[R] M := LinearEquiv.ofBijective (i.coprod s) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hz : x.2 = 0 := by
        have he := congrArg q hx
        simpa only [LinearMap.coprod_apply, map_add, hqi, hqs, map_zero, zero_add] using he
      apply Prod.ext
      · apply hi
        change i x.1 = i 0
        simpa only [LinearMap.coprod_apply, hz, map_zero, add_zero] using hx
      · exact hz
    · intro x
      obtain ⟨y, hy⟩ := (h (x - s (q x))).1 (by rw [map_sub, hqs, sub_self])
      refine ⟨(y, q x), ?_⟩
      change i y + s (q x) = x
      rw [hy, sub_add_cancel])
  exact ((b.prod c).map e).reindex finSumFinEquiv

private theorem exactSequenceBasis_apply {n r : ℕ} (b : Basis (Fin n) R L)
    (c : Basis (Fin r) R N) (i : L →ₗ[R] M) (q : M →ₗ[R] N)
    (hi : Function.Injective i) (h : Function.Exact i q)
    (w : Fin r → M) (hw : ∀ j, q (w j) = c j) :
    ⇑(exactSequenceBasis b c i q hi h w hw) = Fin.append (i ∘ b) w := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [← finSumFinEquiv_apply_left, exactSequenceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
    change i ((b.prod c (Sum.inl k)).1) + c.constr R w ((b.prod c (Sum.inl k)).2) = _
    simp [finSumFinEquiv_apply_left]
  · rw [← finSumFinEquiv_apply_right, exactSequenceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
    change i ((b.prod c (Sum.inr k)).1) + c.constr R w ((b.prod c (Sum.inr k)).2) = _
    simp [finSumFinEquiv_apply_right]

private theorem wedgeWithLifts_bijective {n r : ℕ} (b : Basis (Fin n) R L)
    (c : Basis (Fin r) R N) (i : L →ₗ[R] M) (q : M →ₗ[R] N)
    (hi : Function.Injective i) (h : Function.Exact i q)
    (w : Fin r → M) (hw : ∀ j, q (w j) = c j) :
    Function.Bijective (wedgeWithLifts (n := n) i w) := by
  let bm := exactSequenceBasis b c i q hi h w hw
  let e := (topExteriorBasis b).repr ≪≫ₗ (topExteriorBasis bm).repr.symm
  have he : wedgeWithLifts (n := n) i w = e.toLinearMap := by
    apply (topExteriorBasis b).ext
    rintro ⟨⟩
    calc
      _ = (topExteriorBasis bm) () := by
        rw [topExteriorBasis_apply, topExteriorBasis_apply, wedgeWithLifts_ιMulti,
          show ⇑bm = _ from exactSequenceBasis_apply b c i q hi h w hw]
      _ = _ := by simp [e]
  rw [he]
  exact e.bijective


end Determinants

section ChangeOfScalars

open CategoryTheory OMA.S_mo_460555

universe u v

variable {R S : Type v} {L M L' M' N' : Type u} [CommRing R] [CommRing S]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup L'] [Module S L'] [AddCommGroup M'] [Module S M']
  [AddCommGroup N'] [Module S N']

private def exteriorSemilinear (σ : R →+* S) (f : L →ₛₗ[σ] L') (n : ℕ) :
    (⋀[R]^n L) →ₛₗ[σ] ⋀[S]^n L' := by
  letI : Module R L' := Module.compHom L' σ
  letI : Module R (⋀[S]^n L') := Module.compHom (⋀[S]^n L') σ
  let g : L →ₗ[R] L' := { toFun := f, map_add' := f.map_add, map_smul' := fun a x => f.map_smulₛₗ a x }
  let wedge := exteriorPower.ιMulti S n (M := L')
  let al : L' [⋀^Fin n]→ₗ[R] ⋀[S]^n L' :=
    { toFun := wedge
      map_update_add' := by
        intro _ v k a b
        exact wedge.map_update_add v k a b
      map_update_smul' := by
        intro _ v k a b
        exact wedge.map_update_smul v k (σ a) b
      map_eq_zero_of_eq' := fun v i j hv hij => wedge.map_eq_zero_of_eq v hv hij }
  let e := exteriorPower.alternatingMapLinearEquiv (al.compLinearMap g)
  exact { toFun := e, map_add' := e.map_add, map_smul' := e.map_smul }

private theorem exteriorSemilinear_ιMulti (σ : R →+* S) (f : L →ₛₗ[σ] L') (n : ℕ)
    (v : Fin n → L) :
    exteriorSemilinear σ f n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (f ∘ v) := by
  simp only [exteriorSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem wedgeWithLifts_natural {n r : ℕ} (σ : R →+* S)
    (i : L →ₗ[R] M) (i' : L' →ₗ[S] M') (q' : M' →ₗ[S] N')
    (b' : Basis (Fin n) S L') (h' : Function.Exact i' q')
    (fl : L →ₛₗ[σ] L') (fm : M →ₛₗ[σ] M')
    (hcomm : ∀ x, fm (i x) = i' (fl x))
    (w : Fin r → M) (w' : Fin r → M')
    (hw : ∀ k, q' (fm (w k)) = q' (w' k)) :
    (exteriorSemilinear σ fm (n + r)).comp (wedgeWithLifts (n := n) i w) =
      (wedgeWithLifts i' w').comp (exteriorSemilinear σ fl n) := by
  rw [← wedgeWithLifts_independent b' i' q' h' (fm ∘ w) w' hw]
  letI : Module R (⋀[S]^(n + r) M') := Module.compHom (⋀[S]^(n + r) M') σ
  let asLinear (g : (⋀[R]^n L) →ₛₗ[σ] ⋀[S]^(n + r) M') :
      (⋀[R]^n L) →ₗ[R] ⋀[S]^(n + r) M' :=
    { toFun := g, map_add' := g.map_add, map_smul' := fun a x => g.map_smulₛₗ a x }
  apply DFunLike.ext
  have h : ∀ f g, asLinear f = asLinear g → ∀ x, f x = g x :=
    fun _ _ h x => LinearMap.congr_fun h x
  apply h
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorSemilinear σ fm (n + r) (wedgeWithLifts i w (exteriorPower.ιMulti R n v)) =
    wedgeWithLifts i' (fm ∘ w) (exteriorSemilinear σ fl n (exteriorPower.ιMulti R n v))
  simp only [LinearMap.comp_apply, wedgeWithLifts_ιMulti, exteriorSemilinear_ιMulti]
  congr 1
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa only [Function.comp_apply, Fin.append_left] using hcomm (v k)
  · simp only [Function.comp_apply, Fin.append_right]

end ChangeOfScalars

section Dimension

open scoped nonZeroDivisors

private theorem ringKrullDim_integral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (h : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun _ _ hp => Ideal.IsIntegral.comap_lt_comap hp)
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    rw [Order.krullDim]
    apply iSup_le
    intro l
    obtain ⟨P, _, hP, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal S) (by simp [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp h])
    letI : P.IsPrime := hP
    letI : P.LiesOver l.head.asIdeal := (Ideal.liesOver_iff _ _).2 hcomap.symm
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

private theorem fractionCotangentDimension (k R L : Type*) [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Field L] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra k L] [Algebra R L] [IsScalarTower k R L] [IsFractionRing R L] :
    ringKrullDim R = (Module.finrank L Ω[L⁄k] : WithBot ℕ∞) := by
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  let F := FractionRing A
  letI : Algebra A R := g.toAlgebra
  letI : Algebra A L := ((algebraMap R L).comp g.toRingHom).toAlgebra
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq' rfl
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2
    ((IsFractionRing.injective R L).comp hg)
  letI : Algebra F L := FractionRing.liftAlgebra A L
  letI : IsScalarTower A F L := FractionRing.isScalarTower_liftAlgebra A L
  letI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k R L]
    exact congrArg (algebraMap R L) (g.commutes x).symm
  letI : Algebra.IsIntegral A R := ⟨hi⟩
  letI : Algebra.IsAlgebraic A L := (IsFractionRing.isAlgebraic_iff' A R L).1 inferInstance
  letI : Algebra.IsAlgebraic F L := (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := F) (C := L)).1 inferInstance
  letI : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization A⁰
  letI : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  letI : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A F L
  have b : Module.Basis (Fin n) L Ω[L⁄k] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale k A L).basis
      (KaehlerDifferential.mvPolynomialBasis k (Fin n))
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, ringKrullDim_integral (R := A) hg]
  change ringKrullDim (MvPolynomial (Fin n) k) = _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp


private theorem dim_le_of_affine_basis (X : Scheme) (d : WithBot ℕ∞)
    (h : ∀ (U : X.Opens), IsAffineOpen U → Nonempty U → topologicalKrullDim U ≤ d) :
    topologicalKrullDim X ≤ d := by
  letI : PartialOrder X := specializationOrder X
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim]
  apply iSup_le
  intro l
  let V := (X.affineCover.f (X.affineCover.idx l.head)).opensRange
  have hV := isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx l.head))
  have hx : l.head ∈ V := X.affineCover.covers l.head
  letI : PartialOrder V := specializationOrder V
  let l' : LTSeries V := ⟨l.length, fun j => ⟨l j, by
    have hj : l j ⤳ l.head := l.monotone (Fin.zero_le j)
    exact hj.mem_open V.isOpen hx⟩, fun j => by
      have he := l.step j
      exact lt_of_le_not_ge (α := V) ((subtype_specializes_iff _ _).2 he.le)
        (fun e => he.not_ge ((subtype_specializes_iff _ _).1 e))⟩
  have hle : (l.length : WithBot ℕ∞) ≤ Order.krullDim V :=
    Order.LTSeries.length_le_krullDim l'
  apply hle.trans
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := V))]
  exact h V hV ⟨⟨_, hx⟩⟩


private def functionFieldComplexAlgebra {X : Scheme} [IsIntegral X] (f : X ⟶ complexPoint) :
    Algebra ℂ X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  exact (((scalarsToSections f).app (Opposite.op ⊤)) ≫ X.germToFunctionField ⊤).hom.toAlgebra

private theorem affineCotangentDimension {X : Scheme} [IsIntegral X] (f : X ⟶ complexPoint)
    [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := functionFieldComplexAlgebra f
    ringKrullDim Γ(X, U) = (Module.finrank X.functionField Ω[X.functionField⁄ℂ] : WithBot ℕ∞) := by
  letI := functionFieldComplexAlgebra f
  letI : Algebra ℂ Γ(X, U) := ((scalarsToSections f).app (Opposite.op U)).hom.toAlgebra
  letI : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  letI : Algebra.FiniteType ℂ Γ(X, U) := (RingHom.FiniteType.comp
    (f.finiteType_appLE (isAffineOpen_top _) hU (by simp))
      (RingHom.FiniteType.of_surjective _ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective)))
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  letI : IsScalarTower ℂ Γ(X, U) X.functionField := IsScalarTower.of_algebraMap_eq' (by
    change (((scalarsToSections f).app (Opposite.op ⊤)) ≫ X.germToFunctionField ⊤).hom =
      (((scalarsToSections f).app (Opposite.op U)) ≫ X.germToFunctionField U).hom
    have he := (scalarsToSections f).naturality (homOfLE (show U ≤ ⊤ from le_top)).op
    change (𝟙 (CommRingCat.of ℂ)) ≫ (scalarsToSections f).app (Opposite.op U) =
      (scalarsToSections f).app (Opposite.op ⊤) ≫ X.presheaf.map (homOfLE le_top).op at he
    rw [Category.id_comp] at he
    rw [he, Category.assoc]
    congr 2
    exact (X.presheaf.germ_res (homOfLE le_top) _ _).symm)
  exact fractionCotangentDimension ℂ Γ(X, U) X.functionField

private theorem schemeCotangentDimension {X : Scheme} [IsIntegral X] (f : X ⟶ complexPoint)
    [LocallyOfFiniteType f] :
    letI := functionFieldComplexAlgebra f
    topologicalKrullDim X =
      (Module.finrank X.functionField Ω[X.functionField⁄ℂ] : WithBot ℕ∞) := by
  letI := functionFieldComplexAlgebra f
  have hchart (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
      topologicalKrullDim U =
        (Module.finrank X.functionField Ω[X.functionField⁄ℂ] : WithBot ℕ∞) := by
    calc
      topologicalKrullDim U = topologicalKrullDim (Spec Γ(X, U)) :=
        (IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph)
      _ = ringKrullDim Γ(X, U) :=
        PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
      _ = _ := affineCotangentDimension f U hU
  apply le_antisymm
  · exact dim_le_of_affine_basis X _ (fun U hU _ => (hchart U hU).le)
  · let x := genericPoint X
    let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
    letI : Nonempty U := ⟨⟨x, X.affineCover.covers x⟩⟩
    rw [← hchart U (isAffineOpen_opensRange _)]
    exact topologicalKrullDim_subspace_le X U


private abbrev complexDegree (X : Scheme) :=
  ((topologicalKrullDim X).unbotD 0).toNat

private abbrev chartScalars {X : Scheme} (f : X ⟶ complexPoint) (U : X.Opens) :=
  (scalarsToSections f).app (Opposite.op U)

private theorem affineCotangentBasis_card {X : Scheme} [IsIntegral X]
    (f : X ⟶ complexPoint) [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] {n : ℕ}
    (b : Basis (Fin n) Γ(X, U) (CommRingCat.KaehlerDifferential (chartScalars f U))) :
    n = complexDegree X := by
  letI := functionFieldComplexAlgebra f
  letI : Algebra ℂ Γ(X, U) := (chartScalars f U).hom.toAlgebra
  letI : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  letI : IsScalarTower ℂ Γ(X, U) X.functionField := IsScalarTower.of_algebraMap_eq' (by
    change (chartScalars f ⊤ ≫ X.germToFunctionField ⊤).hom =
      (chartScalars f U ≫ X.germToFunctionField U).hom
    have he := (scalarsToSections f).naturality (homOfLE (show U ≤ ⊤ from le_top)).op
    change 𝟙 _ ≫ chartScalars f U = chartScalars f ⊤ ≫
      X.presheaf.map (homOfLE le_top).op at he
    rw [Category.id_comp] at he
    rw [he, Category.assoc]
    congr 2
    exact (X.presheaf.germ_res (homOfLE le_top) _ _).symm)
  letI : Algebra.FormallyEtale Γ(X, U) X.functionField :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Γ(X, U))
  let c : Basis (Fin n) X.functionField Ω[X.functionField⁄ℂ] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ Γ(X, U) X.functionField).basis b
  rw [complexDegree, schemeCotangentDimension f, Module.finrank_eq_card_basis c, Fintype.card_fin]
  simp

private theorem exists_freeAffineChart {X : Scheme} (f : X ⟶ complexPoint) [Smooth f]
    (W : X.Opens) {x : X} (hx : x ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      Module.Free Γ(X, U) (CommRingCat.KaehlerDifferential (chartScalars f U)) := by
  obtain ⟨S, hS, U, hU, hxU, e, he⟩ := Smooth.exists_isStandardSmooth f x
  have hST : S = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have hy : y = f x := Subsingleton.elim _ _
    rw [hy]
    exact e hxU
  subst S
  let α := chartScalars f U
  letI : Algebra ℂ Γ(X, U) := α.hom.toAlgebra
  have hs : α.hom.IsStandardSmooth :=
    (RingHom.isStandardSmooth_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      (f.appLE ⊤ U e)).2 he
  letI : Algebra.IsStandardSmooth ℂ Γ(X, U) := hs.toAlgebra
  obtain ⟨a, hle, hm⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ hxU
  let V := X.basicOpen a
  letI := hU.isLocalization_basicOpen a
  letI : Algebra ℂ Γ(X, V) := (chartScalars f V).hom.toAlgebra
  letI : IsScalarTower ℂ Γ(X, U) Γ(X, V) := IsScalarTower.of_algebraMap_eq' (by
    have h := (scalarsToSections f).naturality (homOfLE (X.basicOpen_le a)).op
    change 𝟙 (CommRingCat.of ℂ) ≫ chartScalars f V =
      chartScalars f U ≫ _ at h
    rw [Category.id_comp] at h
    exact congrArg CommRingCat.Hom.hom h)
  letI : Algebra.FormallyEtale Γ(X, U) Γ(X, V) := Algebra.FormallyEtale.of_isLocalization (.powers a)
  refine ⟨V, hU.basicOpen a, hm, hle, ?_⟩
  let b := Module.Free.chooseBasis Γ(X, U) Ω[Γ(X, U)⁄ℂ]
  change Module.Free Γ(X, V) Ω[Γ(X, V)⁄ℂ]
  exact Module.Free.of_basis
    ((KaehlerDifferential.isBaseChange_of_formallyEtale ℂ Γ(X, U) Γ(X, V)).basis b)

private theorem affineCotangentBasis {X : Scheme} [IsIntegral X] (f : X ⟶ complexPoint)
    [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Module.Free Γ(X, U) (CommRingCat.KaehlerDifferential (chartScalars f U))] :
    Nonempty (Basis (Fin (complexDegree X)) Γ(X, U)
      (CommRingCat.KaehlerDifferential (chartScalars f U))) := by
  let α := chartScalars f U
  letI : Algebra ℂ Γ(X, U) := α.hom.toAlgebra
  letI : Algebra.FiniteType ℂ Γ(X, U) := RingHom.FiniteType.comp
    (f.finiteType_appLE (isAffineOpen_top _) hU (by simp))
    (RingHom.FiniteType.of_surjective _ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective))
  let b := Module.Free.chooseBasis Γ(X, U) (CommRingCat.KaehlerDifferential α)
  letI : Module.Finite Γ(X, U) (CommRingCat.KaehlerDifferential α) :=
    inferInstanceAs (Module.Finite Γ(X, U) Ω[Γ(X, U)⁄ℂ])
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex Γ(X, U) (CommRingCat.KaehlerDifferential α))
  let c := b.reindex (Fintype.equivFin _)
  exact ⟨affineCotangentBasis_card f U hU c ▸ c⟩

private abbrev chartImage {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] :
    X.Opens ⥤ Y.Opens := (show IsOpenMap p.base from p.isOpenMap).functor

private abbrev chartLE {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (V : X.Opens) :
    V ≤ p ⁻¹ᵁ (chartImage p).obj V := fun x hx => ⟨x, hx, rfl⟩

private def goodCharts {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (f : Y ⟶ complexPoint) :
    Set X.Opens :=
  {V | IsAffineOpen V ∧ Nonempty V ∧ IsAffineOpen ((chartImage p).obj V) ∧
    Module.Free Γ(Y, (chartImage p).obj V)
      (CommRingCat.KaehlerDifferential (chartScalars f ((chartImage p).obj V)))}

private theorem basicOpen_freeCotangent {Y : Scheme} (f : Y ⟶ complexPoint)
    {U : Y.Opens} (hU : IsAffineOpen U) (a : Γ(Y, U))
    [hfree : Module.Free Γ(Y, U) (CommRingCat.KaehlerDifferential (chartScalars f U))] :
    Module.Free Γ(Y, Y.basicOpen a) (CommRingCat.KaehlerDifferential (chartScalars f (Y.basicOpen a))) := by
  let V := Y.basicOpen a
  letI := hU.isLocalization_basicOpen a
  letI : Algebra ℂ Γ(Y, U) := (chartScalars f U).hom.toAlgebra
  letI : Algebra ℂ Γ(Y, V) := (chartScalars f V).hom.toAlgebra
  letI : IsScalarTower ℂ Γ(Y, U) Γ(Y, V) := IsScalarTower.of_algebraMap_eq' (by
    have h := (scalarsToSections f).naturality (homOfLE (Y.basicOpen_le a)).op
    change 𝟙 (CommRingCat.of ℂ) ≫ chartScalars f V =
      chartScalars f U ≫ _ at h
    rw [Category.id_comp] at h
    exact congrArg CommRingCat.Hom.hom h)
  letI : Algebra.FormallyEtale Γ(Y, U) Γ(Y, V) := Algebra.FormallyEtale.of_isLocalization (.powers a)
  change Module.Free Γ(Y, Y.basicOpen a) Ω[Γ(Y, V)⁄ℂ]
  letI : Module.Free Γ(Y, U) Ω[Γ(Y, U)⁄ℂ] := hfree
  let b := Module.Free.chooseBasis Γ(Y, U) Ω[Γ(Y, U)⁄ℂ]
  exact Module.Free.of_basis
    ((KaehlerDifferential.isBaseChange_of_formallyEtale ℂ Γ(Y, U) Γ(Y, V)).basis b)

private theorem isBasis_goodCharts {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (f : Y ⟶ complexPoint) [Smooth f] :
    Opens.IsBasis (goodCharts p f) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨U, hU, hxU, _, hfree⟩ := exists_freeAffineChart f ⊤ (x := p x) (by simp)
  letI := hfree
  let W' := W ⊓ p ⁻¹ᵁ U
  have hxW' : x ∈ W' := ⟨hx, hxU⟩
  obtain ⟨V, hV, hxV, hVW'⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW' W'.isOpen
  obtain ⟨T, hT, rfl⟩ := hV
  have hTW : T ≤ W := hVW'.trans (inf_le_left : W' ≤ W)
  have e : T ≤ p ⁻¹ᵁ U := hVW'.trans (inf_le_right : W' ≤ p ⁻¹ᵁ U)
  let O := (chartImage p).obj T
  have hxO : p x ∈ O := ⟨x, hxV, rfl⟩
  obtain ⟨a, ha, hxa⟩ := hU.exists_basicOpen_le ⟨p x, hxO⟩ hxU
  let U' := Y.basicOpen a
  let V' := X.basicOpen (p.appLE U T e a)
  have hv : V' = T ⊓ p ⁻¹ᵁ U' := Scheme.basicOpen_appLE p T U e a
  have hxV' : x ∈ V' := hv.symm ▸ And.intro hxV hxa
  have hIm : (chartImage p).obj V' = U' := by
    rw [hv]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      obtain ⟨z, hz, rfl⟩ := ha hy
      exact ⟨z, ⟨hz, hy⟩, rfl⟩
  refine ⟨V', ⟨hT.basicOpen _, ⟨⟨x, hxV'⟩⟩, ?_⟩, hxV', ?_⟩
  · rw [hIm]
    exact ⟨hU.basicOpen a, basicOpen_freeCotangent f hU a⟩
  · rw [hv]
    exact inf_le_left.trans hTW

end Dimension

section ModuleGluing
open Opposite

private theorem moduleSection_ext {X : Scheme} (Q : X.Modules)
    {B : Set X.Opens} (hB : Opens.IsBasis B) {U : X.Opens}
    (x y : Q.val.obj (op U))
    (h : ∀ (V : X.Opens) (_ : V ∈ B) (i : V ⟶ U),
      Q.val.map i.op x = Q.val.map i.op y) : x = y := by
  let I := { V : X.Opens // V ∈ B ∧ V ≤ U }
  let V : I → X.Opens := Subtype.val
  have hcover : U ≤ iSup V := by
    intro z hz
    obtain ⟨W, hW, hzW, hWU⟩ := Opens.isBasis_iff_nbhd.mp hB hz
    exact (le_iSup V ⟨W, hW, hWU⟩) hzW
  exact TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj Q)
    V U (fun i : I => homOfLE i.property.2) hcover x y
    (fun i => h i.val i.property.1 (homOfLE i.property.2))

private theorem basisRange_eq {X : Scheme} (B : Set X.Opens) :
    Set.range (Subtype.val : { U : X.Opens // U ∈ B } → X.Opens) = B := by
  ext U
  exact ⟨fun ⟨V, hV⟩ => hV ▸ V.prop, fun hU => ⟨⟨U, hU⟩, rfl⟩⟩

private def additiveHomOnBasis {X : Scheme} (P : X.PresheafOfModules) (Q : X.Modules)
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    (f : ∀ (U : X.Opens) (_ : U ∈ B), P.obj (op U) ⟶ Q.val.obj (op U))
    (hf : ∀ {U V : X.Opens} (hU : U ∈ B) (hV : V ∈ B) (i : V ⟶ U) (x : P.obj (op U)),
      Q.val.map i.op (f U hU x) = f V hV (P.map i.op x)) :
    P.presheaf ⟶ Q.val.presheaf :=
  let G := (SheafOfModules.toSheaf X.ringCatSheaf).obj Q
  TopCat.Sheaf.restrictHomEquivHom (B := (Subtype.val : { V : X.Opens // V ∈ B } → X.Opens)) P.presheaf G
    (by rw [basisRange_eq]; exact hB) <|
    { app := fun U => AddCommGrpCat.ofHom (f U.unop.val U.unop.prop).hom.toAddMonoidHom
      naturality := fun U V i => by
        ext x
        exact (hf U.unop.prop V.unop.prop ((inducedFunctor Subtype.val).map i.unop) x).symm }

set_option maxHeartbeats 2000000 in
private theorem additiveHomOnBasis_app {X : Scheme} (P : X.PresheafOfModules) (Q : X.Modules)
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    (f : ∀ (U : X.Opens) (_ : U ∈ B), P.obj (op U) ⟶ Q.val.obj (op U))
    (hf : ∀ {U V : X.Opens} (hU : U ∈ B) (hV : V ∈ B) (i : V ⟶ U) (x : P.obj (op U)),
      Q.val.map i.op (f U hU x) = f V hV (P.map i.op x))
    (U : X.Opens) (hU : U ∈ B) (x : P.obj (op U)) :
    (additiveHomOnBasis P Q hB f hf).app (op U) x = f U hU x := by
  unfold additiveHomOnBasis
  dsimp only
  erw [TopCat.Sheaf.extend_hom_app (i := (⟨U, hU⟩ : { V : X.Opens // V ∈ B }))]
  rfl

private def moduleHomOnBasis {X : Scheme} (P : X.PresheafOfModules) (Q : X.Modules)
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    (f : ∀ (U : X.Opens) (_ : U ∈ B), P.obj (op U) ⟶ Q.val.obj (op U))
    (hf : ∀ {U V : X.Opens} (hU : U ∈ B) (hV : V ∈ B) (i : V ⟶ U) (x : P.obj (op U)),
      Q.val.map i.op (f U hU x) = f V hV (P.map i.op x)) :
    P ⟶ Q.val := by
  let φ := additiveHomOnBasis P Q hB f hf
  have hnat {U V : X.Opens} (i : V ⟶ U) (x : P.obj (op U)) :
      φ.app (op V) (P.map i.op x) = Q.val.map i.op (φ.app (op U) x) :=
    ConcreteCategory.congr_hom (φ.naturality i.op) x
  refine PresheafOfModules.homMk φ fun U a x => ?_
  apply moduleSection_ext Q hB
  intro V hV i
  change Q.val.map i.op (φ.app U (a • x)) =
    Q.val.map i.op (a • (show Q.val.obj U from φ.app U x))
  rw [← hnat i, Q.val.map_smul, ← hnat i, P.map_smul]
  dsimp only [φ]
  erw [additiveHomOnBasis_app P Q hB f hf V hV, additiveHomOnBasis_app P Q hB f hf V hV]
  exact (f V hV).hom.map_smul _ _

private theorem moduleHomOnBasis_app {X : Scheme} (P : X.PresheafOfModules) (Q : X.Modules)
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    (f : ∀ (U : X.Opens) (_ : U ∈ B), P.obj (op U) ⟶ Q.val.obj (op U))
    (hf : ∀ {U V : X.Opens} (hU : U ∈ B) (hV : V ∈ B) (i : V ⟶ U) (x : P.obj (op U)),
      Q.val.map i.op (f U hU x) = f V hV (P.map i.op x))
    (U : X.Opens) (hU : U ∈ B) (x : P.obj (op U)) :
    (moduleHomOnBasis P Q hB f hf).app (op U) x = f U hU x := by
  change (additiveHomOnBasis P Q hB f hf).app (op U) x = _
  exact additiveHomOnBasis_app P Q hB f hf U hU x

private theorem moduleHom_ext_basis {X : Scheme} {P : X.PresheafOfModules} {Q : X.Modules}
    {B : Set X.Opens} (hB : Opens.IsBasis B) {f g : P ⟶ Q.val}
    (h : ∀ (U : X.Opens) (_ : U ∈ B) (x : P.obj (op U)), f.app (op U) x = g.app (op U) x) :
    f = g := by
  ext U x
  apply moduleSection_ext Q hB
  intro V hV i
  rw [← PresheafOfModules.naturality_apply f, ← PresheafOfModules.naturality_apply g]
  exact h V hV _

end ModuleGluing

section OpenPullback

open Opposite
open scoped ModuleCat

private abbrev imageRingMap {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (V : X.Opens) :
    Γ(Y, (chartImage p).obj V) ⟶ Γ(X, V) :=
  p.appLE _ _ (chartLE p V)

private theorem imageRingMap_naturality {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    {V W : X.Opens} (i : V ⟶ W) :
    Y.presheaf.map ((chartImage p).map i).op ≫ imageRingMap p V =
      imageRingMap p W ≫ X.presheaf.map i.op := by
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

end OpenPullback

section BasisIso

open Opposite

private abbrev moduleSheafify (X : Scheme) :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

private def sheafifyModuleHom {X : Scheme} (P : X.PresheafOfModules) (Q : X.Modules) :
    ((moduleSheafify X).obj P ⟶ Q) ≃ (P ⟶ Q.val) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).trans
    (Iso.homCongr (Iso.refl P)
      { hom := { app U := (ModuleCat.restrictScalarsId _).hom.app _ }
        inv := { app U := (ModuleCat.restrictScalarsId _).inv.app _ }
        hom_inv_id := by ext; rfl
        inv_hom_id := by ext; rfl })

private abbrev sheafifyModuleUnit {X : Scheme} (P : X.PresheafOfModules) :
    P ⟶ ((moduleSheafify X).obj P).val :=
  sheafifyModuleHom P _ (𝟙 _)

private theorem sheafifyModuleHom_app {X : Scheme} {P : X.PresheafOfModules}
    {Q : X.Modules} (f : (moduleSheafify X).obj P ⟶ Q) (U : X.Opens) (x : P.obj (op U)) :
    (sheafifyModuleHom P Q f).app (op U) x =
      f.val.app (op U) ((sheafifyModuleUnit P).app (op U) x) := by
  rfl

set_option maxHeartbeats 800000 in
private def sheafifyIsoOnBasis {X : Scheme} (P P' : X.PresheafOfModules)
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    (e : ∀ (U : X.Opens) (_ : U ∈ B), P.obj (op U) ≅ P'.obj (op U))
    (he : ∀ {U V : X.Opens} (hU : U ∈ B) (hV : V ∈ B) (i : V ⟶ U) (x : P.obj (op U)),
      P'.map i.op ((e U hU).hom x) = (e V hV).hom (P.map i.op x)) :
    (moduleSheafify X).obj P ≅ (moduleSheafify X).obj P' := by
  have he' {U V : X.Opens} (hU : U ∈ B) (hV : V ∈ B) (i : V ⟶ U) (x : P'.obj (op U)) :
      P.map i.op ((e U hU).inv x) = (e V hV).inv (P'.map i.op x) := by
    obtain ⟨y, rfl⟩ := (e U hU).toLinearEquiv.surjective x
    change P.map i.op ((e U hU).inv ((e U hU).hom y)) =
      (e V hV).inv (P'.map i.op ((e U hU).hom y))
    erw [Iso.hom_inv_id_apply, he hU hV i y, Iso.hom_inv_id_apply]
  let f := moduleHomOnBasis P ((moduleSheafify X).obj P') hB
    (fun U hU => (e U hU).hom ≫ (sheafifyModuleUnit P').app (op U)) (by
      intro U V hU hV i x
      erw [ModuleCat.comp_apply, ← PresheafOfModules.naturality_apply, he hU hV i x]
      rfl)
  let g := moduleHomOnBasis P' ((moduleSheafify X).obj P) hB
    (fun U hU => (e U hU).inv ≫ (sheafifyModuleUnit P).app (op U)) (by
      intro U V hU hV i x
      erw [ModuleCat.comp_apply, ← PresheafOfModules.naturality_apply, he' hU hV i x]
      rfl)
  let F := (sheafifyModuleHom P _).symm f
  let G := (sheafifyModuleHom P' _).symm g
  have hF (U : X.Opens) (hU : U ∈ B) (x : P.obj (op U)) :
      F.val.app (op U) ((sheafifyModuleUnit P).app (op U) x) =
        (sheafifyModuleUnit P').app (op U) ((e U hU).hom x) := by
    erw [← sheafifyModuleHom_app, Equiv.apply_symm_apply]
    exact moduleHomOnBasis_app _ _ hB _ _ U hU x
  have hG (U : X.Opens) (hU : U ∈ B) (x : P'.obj (op U)) :
      G.val.app (op U) ((sheafifyModuleUnit P').app (op U) x) =
        (sheafifyModuleUnit P).app (op U) ((e U hU).inv x) := by
    erw [← sheafifyModuleHom_app, Equiv.apply_symm_apply]
    exact moduleHomOnBasis_app _ _ hB _ _ U hU x
  refine ⟨F, G, ?_, ?_⟩
  · apply (sheafifyModuleHom P _).injective
    apply moduleHom_ext_basis hB
    intro U hU x
    erw [sheafifyModuleHom_app, sheafifyModuleHom_app]
    change G.val.app (op U) (F.val.app (op U) ((sheafifyModuleUnit P).app (op U) x)) = _
    erw [hF U hU, hG U hU, Iso.hom_inv_id_apply]
    rfl
  · apply (sheafifyModuleHom P' _).injective
    apply moduleHom_ext_basis hB
    intro U hU x
    erw [sheafifyModuleHom_app, sheafifyModuleHom_app]
    change F.val.app (op U) (G.val.app (op U) ((sheafifyModuleUnit P').app (op U) x)) = _
    erw [hG U hU, hF U hU, Iso.inv_hom_id_apply]
    rfl

end BasisIso

section ExtensionAdj
open ModuleCat
private theorem extensionAdj_one {R T : CommRingCat} (r : R ⟶ T)
    {M : ModuleCat R} {N : ModuleCat T} (f : M ⟶ (restrictScalars r.hom).obj N) (x : M) :
    ((extendRestrictScalarsAdj r.hom).homEquiv M N).symm f (oneTensor r M x) = f x := by
  change ((extendRestrictScalarsAdj r.hom).homEquiv M N
    (((extendRestrictScalarsAdj r.hom).homEquiv M N).symm f)) x = _
  rw [Equiv.apply_symm_apply]


end ExtensionAdj

section OpenPullback

open Opposite ModuleCat

private def extendPresheafAlong {C D : Type} [Category C] [Category D]
    {R : Cᵒᵖ ⥤ CommRingCat} {S : Dᵒᵖ ⥤ CommRingCat} {L : Dᵒᵖ ⥤ Cᵒᵖ}
    (a : L ⋙ R ⟶ S) (P : PresheafOfModules.{0} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.{0} (S ⋙ forget₂ CommRingCat RingCat) where
  obj V := extendModule (a.app V) (P.obj (L.obj V))
  map i := extensionSquare (a.naturality i) (P.map (L.map i))
  map_id V := by
    apply extension_hom_ext (a.app V)
    intro x
    change extensionSquare (a.naturality (𝟙 V)) (P.map (L.map (𝟙 V))) (oneTensor _ _ x) = oneTensor _ _ x
    rw [extensionSquare_tmul_one]
    congr 1
    exact (P.congr_map_apply (L.map_id V) x).trans (by simp; rfl)
  map_comp {V W Z} i j := by
    apply extension_hom_ext (a.app V)
    intro x
    change extensionSquare (a.naturality (i ≫ j)) (P.map (L.map (i ≫ j))) (oneTensor _ _ x) =
      extensionSquare (a.naturality j) (P.map (L.map j))
        (extensionSquare (a.naturality i) (P.map (L.map i)) (oneTensor _ _ x))
    have h₀ := extensionSquare_tmul_one (a.naturality (i ≫ j)) (P.map (L.map (i ≫ j))) x
    have h₁ := extensionSquare_tmul_one (a.naturality i) (P.map (L.map i)) x
    have h₂ := extensionSquare_tmul_one (a.naturality j) (P.map (L.map j))
      (show P.obj (L.obj W) from P.map (L.map i) x)
    have hc := (P.congr_map_apply (L.map_comp i j) x).trans (P.map_comp_apply (L.map i) (L.map j) x)
    exact h₀.trans ((congrArg (oneTensor (a.app Z) (P.obj (L.obj Z))) hc).trans
      (h₂.symm.trans (congrArg (fun t : extendModule (a.app W) (P.obj (L.obj W)) =>
        extensionSquare (a.naturality j) (P.map (L.map j)) t) h₁.symm)))

private def chartRingTransformation {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] :
    (chartImage p).op ⋙ Y.presheaf ⟶ X.presheaf where
  app V := imageRingMap p V.unop
  naturality _ _ i := imageRingMap_naturality p i.unop

private def openPullbackPresheaf {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) : X.PresheafOfModules :=
  extendPresheafAlong (chartRingTransformation p) P

private theorem openPullbackPresheaf_map_one {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) {V W : X.Opens} (i : V ⟶ W)
    (x : P.obj (op ((chartImage p).obj W))) :
    (openPullbackPresheaf p P).map i.op (oneTensor (imageRingMap p W) _ x) =
      oneTensor (imageRingMap p V) _ (P.map ((chartImage p).map i).op x) :=
  extensionSquare_tmul_one (imageRingMap_naturality p i) (P.map ((chartImage p).map i).op) x

end OpenPullback

section OpenPullbackAdj

open Opposite
open scoped ModuleCat
open ModuleCat

private abbrev imageUnit {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (V : X.Opens) :
    V ⟶ p ⁻¹ᵁ (chartImage p).obj V := homOfLE (chartLE p V)

private abbrev imageCounit {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (U : Y.Opens) :
    (chartImage p).obj (p ⁻¹ᵁ U) ⟶ U := homOfLE (by rintro _ ⟨x, hx, rfl⟩; exact hx)

private theorem imageRingMap_counit {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (U : Y.Opens) :
    Y.presheaf.map (imageCounit p U).op ≫ imageRingMap p (p ⁻¹ᵁ U) = p.app U := by
  unfold imageRingMap
  rw [Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]

private def openPullbackComponent {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules)
    (f : P ⟶ ((Scheme.Modules.pushforward p).obj Q).val) (V : X.Opens) :
    P.obj (op ((chartImage p).obj V)) ⟶
      (restrictScalars (imageRingMap p V).hom).obj (Q.val.obj (op V)) := by
  let k := (chartImage p).obj V
  let r := imageRingMap p V
  let M : ModuleCat Γ(Y, k) := P.obj (op k)
  let L : ModuleCat Γ(X, V) := Q.val.obj (op V)
  let L' : ModuleCat Γ(X, p ⁻¹ᵁ k) := Q.val.obj (op (p ⁻¹ᵁ k))
  let N : ModuleCat Γ(Y, k) := (restrictScalars r.hom).obj L
  refine ModuleCat.ofHom (R := Γ(Y, k)) (X := M) (Y := N) {
    toFun := fun x => Q.val.map (imageUnit p V).op (f.app (op k) x)
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    change Q.val.map (imageUnit p V).op (f.app (op k) (x + y)) =
      Q.val.map (imageUnit p V).op (f.app (op k) x) + Q.val.map (imageUnit p V).op (f.app (op k) y)
    erw [show f.app (op k) (x + y) = f.app (op k) x + f.app (op k) y from (f.app (op k)).hom.map_add x y]
    exact (Q.val.map (imageUnit p V).op).hom.map_add _ _
  · intro a x
    change Q.val.map (imageUnit p V).op (f.app (op k) (a • x)) = r a •
      (show L from Q.val.map (imageUnit p V).op (f.app (op k) x))
    erw [show f.app (op k) (a • x) = (p.app k a) •
      (show L' from f.app (op k) x) from (f.app (op k)).hom.map_smul a x,
      Q.val.map_smul]
    rfl

private def openPullbackForwardApp {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules)
    (f : P ⟶ ((Scheme.Modules.pushforward p).obj Q).val) (V : X.Opens) :
    (openPullbackPresheaf p P).obj (op V) ⟶ Q.val.obj (op V) :=
  ((extendRestrictScalarsAdj (imageRingMap p V).hom).homEquiv _ _).symm
    (openPullbackComponent p P Q f V)

private theorem openPullbackForwardApp_one {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules)
    (f : P ⟶ ((Scheme.Modules.pushforward p).obj Q).val) (V : X.Opens)
    (x : P.obj (op ((chartImage p).obj V))) :
    openPullbackForwardApp p P Q f V (oneTensor (imageRingMap p V) _ x) =
      Q.val.map (imageUnit p V).op (f.app _ x) :=
  extensionAdj_one (imageRingMap p V) (openPullbackComponent p P Q f V) x

set_option maxHeartbeats 1000000 in
private def openPullbackForward {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules)
    (f : P ⟶ ((Scheme.Modules.pushforward p).obj Q).val) : openPullbackPresheaf p P ⟶ Q.val where
  app V := openPullbackForwardApp p P Q f V.unop
  naturality {V W} i := by
    apply extension_hom_ext (imageRingMap p V.unop)
    intro x
    change openPullbackForwardApp p P Q f W.unop
        ((openPullbackPresheaf p P).map i (oneTensor _ _ x)) =
      Q.val.map i (openPullbackForwardApp p P Q f V.unop (oneTensor _ _ x))
    erw [openPullbackPresheaf_map_one p P i.unop, openPullbackForwardApp_one, openPullbackForwardApp_one]
    let j := ((chartImage p).map i.unop).op
    change Q.val.map (imageUnit p W.unop).op (f.app _ (P.map j x)) =
      Q.val.map i (Q.val.map (imageUnit p V.unop).op (f.app _ x))
    erw [PresheafOfModules.naturality_apply f j]
    change Q.val.map (imageUnit p W.unop).op
        (Q.val.map ((Opens.map p.base).map j.unop).op (f.app _ x)) = _
    erw [← Q.val.map_comp_apply, ← Q.val.map_comp_apply]
    congr 1

private theorem openPullbackForward_one {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules)
    (f : P ⟶ ((Scheme.Modules.pushforward p).obj Q).val) (V : X.Opens)
    (x : P.obj (op ((chartImage p).obj V))) :
    (openPullbackForward p P Q f).app (op V) (oneTensor (imageRingMap p V) _ x) =
      Q.val.map (imageUnit p V).op (f.app _ x) :=
  openPullbackForwardApp_one p P Q f V x

set_option maxHeartbeats 1000000 in
private def openPullbackUnit {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) :
    P ⟶ (PresheafOfModules.pushforward p.toRingCatSheafHom.hom).obj (openPullbackPresheaf p P) where
  app U := ModuleCat.ofHom (Y :=
      ((PresheafOfModules.pushforward p.toRingCatSheafHom.hom).obj (openPullbackPresheaf p P)).obj U)
    { toFun := fun x => oneTensor (imageRingMap p (p ⁻¹ᵁ U.unop)) _ (P.map (imageCounit p U.unop).op x)
      map_add' := by
        intro x y
        change oneTensor (imageRingMap p (p ⁻¹ᵁ U.unop)) _ (P.map (imageCounit p U.unop).op (x + y)) = _
        erw [map_add]
        let r := imageRingMap p (p ⁻¹ᵁ U.unop)
        let M : ModuleCat Γ(Y, (chartImage p).obj (p ⁻¹ᵁ U.unop)) :=
          P.obj (op ((chartImage p).obj (p ⁻¹ᵁ U.unop)))
        exact ((extendRestrictScalarsAdj r.hom).unit.app M).hom.map_add _ _
      map_smul' := by
        intro a x
        let r := imageRingMap p (p ⁻¹ᵁ U.unop)
        let j := (imageCounit p U.unop).op
        change oneTensor r _ (P.map j (a • x)) = p.app U.unop a •
          (oneTensor r _ (P.map j x))
        let M : ModuleCat Γ(Y, (chartImage p).obj (p ⁻¹ᵁ U.unop)) :=
          P.obj (op ((chartImage p).obj (p ⁻¹ᵁ U.unop)))
        let y : M := P.map j x
        have hy : P.map j (a • x) = (Y.presheaf.map j a) • y := P.map_smul j a x
        have hr : r (Y.presheaf.map j a) = p.app U.unop a :=
          congrArg (fun m : Γ(Y, U.unop) ⟶ Γ(X, p ⁻¹ᵁ U.unop) => m a)
            (imageRingMap_counit p U.unop)
        exact (congrArg (oneTensor r M) hy).trans
          ((((extendRestrictScalarsAdj r.hom).unit.app M).hom.map_smul _ _).trans
            (congrArg (fun b : Γ(X, p ⁻¹ᵁ U.unop) => b • oneTensor r M y) hr)) }
  naturality {U V} i := by
    ext x
    let j := ((Opens.map p.base).map i.unop)
    change oneTensor (imageRingMap p (p ⁻¹ᵁ V.unop)) _ (P.map (imageCounit p V.unop).op (P.map i x)) =
      (openPullbackPresheaf p P).map j.op
        (oneTensor (imageRingMap p (p ⁻¹ᵁ U.unop)) _ (P.map (imageCounit p U.unop).op x))
    erw [openPullbackPresheaf_map_one p P j, ← P.map_comp_apply, ← P.map_comp_apply]
    congr 1

private def openPullbackBackward {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules) (f : openPullbackPresheaf p P ⟶ Q.val) :
    P ⟶ ((Scheme.Modules.pushforward p).obj Q).val :=
  openPullbackUnit p P ≫ (PresheafOfModules.pushforward p.toRingCatSheafHom.hom).map f

private theorem openPullbackBackward_apply {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules) (f : openPullbackPresheaf p P ⟶ Q.val)
    (U : Y.Opens) (x : P.obj (op U)) :
    (openPullbackBackward p P Q f).app (op U) x = f.app (op (p ⁻¹ᵁ U))
      (oneTensor (imageRingMap p (p ⁻¹ᵁ U)) _ (P.map (imageCounit p U).op x)) := rfl

set_option maxHeartbeats 1000000 in
private def openPullbackHom {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) (Q : X.Modules) :
    (openPullbackPresheaf p P ⟶ Q.val) ≃ (P ⟶ ((Scheme.Modules.pushforward p).obj Q).val) where
  toFun := openPullbackBackward p P Q
  invFun := openPullbackForward p P Q
  left_inv f := by
    ext1 V
    apply extension_hom_ext (imageRingMap p V.unop)
    intro x
    let k := (chartImage p).obj V.unop
    let u := imageUnit p V.unop
    erw [openPullbackForward_one, openPullbackBackward_apply, ← PresheafOfModules.naturality_apply f u.op,
      openPullbackPresheaf_map_one]
    have e : (imageCounit p k).op ≫ ((chartImage p).map u).op = 𝟙 (op k) :=
      Subsingleton.elim _ _
    erw [← P.map_comp_apply]
    have he := (P.congr_map_apply e x).trans (show P.map (𝟙 (op k)) x = x by simp <;> rfl)
    rw [he]
    rfl
  right_inv f := by
    ext1 U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let V := p ⁻¹ᵁ U.unop
    let c := imageCounit p U.unop
    let u := imageUnit p V
    let j := ((Opens.map p.base).map c).op
    let y : Q.val.obj (op V) := f.app U x
    have e : j ≫ u.op = 𝟙 (op V) := Subsingleton.elim _ _
    have h₁ := openPullbackBackward_apply p P Q (openPullbackForward p P Q f) U.unop x
    have h₂ := openPullbackForward_one p P Q f V (P.map c.op x)
    have h₃ : (show Q.val.obj (op (p ⁻¹ᵁ (chartImage p).obj V)) from
        f.app (op ((chartImage p).obj V)) (P.map c.op x)) = Q.val.map j y :=
      PresheafOfModules.naturality_apply f c.op x
    have h₄ : Q.val.map (j ≫ u.op) y = y :=
      (Q.val.congr_map_apply e y).trans (show Q.val.map (𝟙 _) y = y by simp <;> rfl)
    exact h₁.trans (h₂.trans
      ((congrArg (fun z : Q.val.obj (op (p ⁻¹ᵁ (chartImage p).obj V)) => Q.val.map u.op z) h₃).trans
        ((Q.val.map_comp_apply j u.op y).symm.trans h₄)))

end OpenPullbackAdj

section OpenPullbackRepresentation

open Opposite

set_option maxHeartbeats 1000000 in
private theorem sheafifyModuleHom_comp {X : Scheme} (P : X.PresheafOfModules)
    {Q Q' : X.Modules} (f : (moduleSheafify X).obj P ⟶ Q) (g : Q ⟶ Q') :
    sheafifyModuleHom P Q' (f ≫ g) = sheafifyModuleHom P Q f ≫ g.val := by
  ext1 U
  apply ModuleCat.hom_ext
  ext x
  rfl

set_option maxHeartbeats 800000 in
private def openPullbackSheafIso {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (P : Y.PresheafOfModules) :
    (Scheme.Modules.pullback p).obj ((moduleSheafify Y).obj P) ≅
      (moduleSheafify X).obj (openPullbackPresheaf p P) := by
  let F := Scheme.Modules.pushforward p ⋙ SheafOfModules.forget Y.ringCatSheaf ⋙ coyoneda.obj (op P)
  let A : F.CorepresentableBy ((Scheme.Modules.pullback p).obj ((moduleSheafify Y).obj P)) :=
    { homEquiv := fun {Q} => ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ Q).trans
        (sheafifyModuleHom P _)
      homEquiv_comp := by
        intro Q Q' g f
        change sheafifyModuleHom P _ (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _) (f ≫ g)) = _
        erw [Adjunction.homEquiv_naturality_right, sheafifyModuleHom_comp] }
  let B : F.CorepresentableBy ((moduleSheafify X).obj (openPullbackPresheaf p P)) :=
    { homEquiv := fun {Q} => (sheafifyModuleHom (openPullbackPresheaf p P) Q).trans (openPullbackHom p P Q)
      homEquiv_comp := by
        intro Q Q' g f
        change openPullbackBackward p P Q' (sheafifyModuleHom _ _ (f ≫ g)) = _
        erw [sheafifyModuleHom_comp]
        ext U x
        rfl }
  exact A.uniqueUpToIso B

end OpenPullbackRepresentation

section DifferentialTransfer
open scoped ModuleCat
open ModuleCat
private def transportModuleBasis {R S : CommRingCat.{0}} (e : R ≅ S)
    {M : ModuleCat R} {N : ModuleCat S} (m : M ⟶ (restrictScalars e.hom.hom).obj N)
    (hm : Function.Bijective m) {κ : Type} (b : Basis κ R M) : Basis κ S N := by
  let b' : Basis κ R ((restrictScalars e.hom.hom).obj N) :=
    b.map (LinearEquiv.ofBijective m.hom hm)
  letI : Module S ((restrictScalars e.hom.hom).obj N) := inferInstanceAs (Module S N)
  exact b'.mapCoeffs e.commRingCatIsoToRingEquiv (fun _ _ => rfl)

private theorem transportModuleBasis_apply {R S : CommRingCat.{0}} (e : R ≅ S)
    {M : ModuleCat R} {N : ModuleCat S} (m : M ⟶ (restrictScalars e.hom.hom).obj N)
    (hm : Function.Bijective m) {κ : Type} (b : Basis κ R M) (i : κ) :
    transportModuleBasis e m hm b i = m (b i) := by
  unfold transportModuleBasis
  erw [Basis.mapCoeffs_apply, Basis.map_apply]

set_option maxHeartbeats 1000000 in
private def differentialBasisTransport {A B A' B' : CommRingCat.{0}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (iso : Arrow.mk f ≅ Arrow.mk f') {κ : Type} (basis : Basis κ B (CommRingCat.KaehlerDifferential f)) :
    Basis κ B' (CommRingCat.KaehlerDifferential f') := by
  let e : B ≅ B' := {
    hom := iso.hom.right
    inv := iso.inv.right
    hom_inv_id := congrArg CommaMorphism.right iso.hom_inv_id
    inv_hom_id := congrArg CommaMorphism.right iso.inv_hom_id }
  let m : CommRingCat.KaehlerDifferential f ⟶
      (restrictScalars e.hom.hom).obj (CommRingCat.KaehlerDifferential f') :=
    CommRingCat.KaehlerDifferential.map (f := f) (f' := f') iso.hom.w
  have hm : Function.Bijective m := differentialMap_bijective (f := f) (f' := f') iso
  exact transportModuleBasis e m hm basis

set_option maxHeartbeats 1000000 in
private theorem differentialBasisTransport_apply {A B A' B' : CommRingCat.{0}}
    {f : A ⟶ B} {f' : A' ⟶ B'} (iso : Arrow.mk f ≅ Arrow.mk f') {κ : Type}
    (basis : Basis κ B (CommRingCat.KaehlerDifferential f)) (i : κ) :
    differentialBasisTransport (f := f) (f' := f') iso basis i =
      CommRingCat.KaehlerDifferential.map (f := f) (f' := f') iso.hom.w (basis i) :=
  by
    unfold differentialBasisTransport
    apply transportModuleBasis_apply

end DifferentialTransfer
private theorem unitCotangent_hasBasis (H : Over complexPoint)
    [GrpObj H] [IsAffine H.left] [LocallyOfFiniteType H.hom] :
    ∃ n : ℕ, Nonempty (Basis (Fin n) Γ(complexPoint, ⊤)
      (extendModule ((η : 𝟙_ (Over complexPoint) ⟶ H).left.appTop)
        (CommRingCat.KaehlerDifferential H.hom.appTop))) := by
  let K := Γ(complexPoint, ⊤)
  let A := Γ(H.left, ⊤)
  let u : A ⟶ K := (η : 𝟙_ (Over complexPoint) ⟶ H).left.appTop
  let s : K ⟶ A := H.hom.appTop
  let W := extendModule u (CommRingCat.KaehlerDifferential s)
  letI : Field K :=
    (MulEquiv.isField (Field.toIsField ℂ)
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv).toField
  letI : Algebra K A := s.hom.toAlgebra
  letI : Algebra A K := u.hom.toAlgebra
  letI : Algebra.FiniteType K A :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType) (f := H.hom)).mp inferInstance
  letI : Module.Finite A (CommRingCat.KaehlerDifferential s) :=
    inferInstanceAs (Module.Finite A Ω[A⁄K])
  letI : Module.Finite K W :=
    inferInstanceAs (Module.Finite K (K ⊗[A] (CommRingCat.KaehlerDifferential s)))
  let b := Module.Free.chooseBasis K W
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex K W)
  exact ⟨_, ⟨b.reindex (Fintype.equivFin _)⟩⟩

section RelativeChart

open Opposite
open scoped ModuleCat
open ModuleCat

private theorem topIso_restrict_natural {X : Scheme} {V W : X.Opens} (i : V ⟶ W) :
    (X.homOfLE (leOfHom i)).appTop ≫ V.topIso.hom = W.topIso.hom ≫ X.presheaf.map i.op := by
  let a : op (W.ι ''ᵁ ⊤) ⟶ op (V.ι ''ᵁ ⊤) :=
    (homOfLE (X.ι_image_homOfLE_le_ι_image (leOfHom i) ⊤)).op
  let b := (eqToHom V.ι_image_top.symm).op
  let c := (eqToHom W.ι_image_top.symm).op
  rw [Scheme.homOfLE_appTop]
  change X.presheaf.map a ≫ X.presheaf.map b = X.presheaf.map c ≫ X.presheaf.map i.op
  exact (X.presheaf.map_comp a b).symm.trans
    ((congrArg (fun l => X.presheaf.map l) (Subsingleton.elim (a ≫ b) (c ≫ i.op))).trans
      (X.presheaf.map_comp c i.op))

private abbrev GroupCotangent (H : Over complexPoint) [GrpObj H] :=
  extendModule ((η : 𝟙_ (Over complexPoint) ⟶ H).left.appTop)
    (CommRingCat.KaehlerDifferential H.hom.appTop)

private abbrev chartHom {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (V : X.Opens) :=
  p.resLE ((chartImage p).obj V) V (chartLE p V)

private abbrev chartArrow {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p] (V : X.Opens) :=
  arrowResLEAppIso p ((chartImage p).obj V) V (chartLE p V)

set_option maxHeartbeats 1000000 in
private def relativeChartIso
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) [UniversallyOpen p.left] (hp : IsTorsor H X Y p)
    [IsAffine H.left] (V : X.left.Opens) (hV : IsAffineOpen V)
    (hU : IsAffineOpen ((chartImage p.left).obj V)) :
    extendModule (V.ι ≫ X.hom).appTop (GroupCotangent H) ≅
      CommRingCat.KaehlerDifferential (chartHom p.left V).appTop := by
  let U := (chartImage p.left).obj V
  letI : IsAffine U.toScheme := hU
  letI : IsAffine V.toScheme := hV
  let c := affineTorsorCotangentChart H X Y p hp V.ι U.ι (chartHom p.left V)
    (p.left.resLE_comp_ι (chartLE p.left V))
  exact c.group ≪≫ c.fiber.symm

set_option maxHeartbeats 1000000 in
private def relativeChartBasis
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) [UniversallyOpen p.left] (hp : IsTorsor H X Y p)
    [IsAffine H.left] (V : X.left.Opens) (hV : IsAffineOpen V)
    (hU : IsAffineOpen ((chartImage p.left).obj V))
    {n : ℕ} (b : Basis (Fin n) Γ(complexPoint, ⊤) (GroupCotangent H)) :
    Basis (Fin n) Γ(X.left, V) (CommRingCat.KaehlerDifferential (imageRingMap p.left V)) := by
  let f := (V.ι ≫ X.hom).appTop
  letI : Algebra Γ(complexPoint, ⊤) Γ(V, ⊤) := f.hom.toAlgebra
  let B : Basis (Fin n) Γ(V, ⊤) (extendModule f (GroupCotangent H)) :=
    Algebra.TensorProduct.basis Γ(V, ⊤) b
  exact differentialBasisTransport (chartArrow p.left V)
    (B.map (relativeChartIso H X Y p hp V hV hU).toLinearEquiv)

set_option maxHeartbeats 1000000 in
private theorem relativeChartBasis_apply
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) [UniversallyOpen p.left] (hp : IsTorsor H X Y p)
    [IsAffine H.left] (V : X.left.Opens) (hV : IsAffineOpen V)
    (hU : IsAffineOpen ((chartImage p.left).obj V))
    {n : ℕ} (b : Basis (Fin n) Γ(complexPoint, ⊤) (GroupCotangent H)) (i : Fin n) :
    relativeChartBasis H X Y p hp V hV hU b i =
    CommRingCat.KaehlerDifferential.map (chartArrow p.left V).hom.w
      ((relativeChartIso H X Y p hp V hV hU).hom
        (oneTensor (V.ι ≫ X.hom).appTop _ (b i))) := by
  letI : Algebra Γ(complexPoint, ⊤) Γ(V, ⊤) := (V.ι ≫ X.hom).appTop.hom.toAlgebra
  unfold relativeChartBasis
  erw [differentialBasisTransport_apply, Basis.map_apply, Algebra.TensorProduct.basis_apply]
  rfl

set_option maxHeartbeats 1800000 in
private theorem relativeChartBasis_natural
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X]
    (p : X ⟶ Y) [UniversallyOpen p.left] (hp : IsTorsor H X Y p)
    [IsAffine H.left] {V W : X.left.Opens} (i : V ⟶ W)
    (hW : IsAffineOpen W) (hUW : IsAffineOpen ((chartImage p.left).obj W))
    (hV : IsAffineOpen V) (hUV : IsAffineOpen ((chartImage p.left).obj V))
    {n : ℕ} (b : Basis (Fin n) Γ(complexPoint, ⊤) (GroupCotangent H)) (k : Fin n) :
    CommRingCat.KaehlerDifferential.map (imageRingMap_naturality p.left i)
      (relativeChartBasis H X Y p hp W hW hUW b k) =
      relativeChartBasis H X Y p hp V hV hUV b k := by
  let j := (chartImage p.left).map i
  let U := (chartImage p.left).obj W
  let U' := (chartImage p.left).obj V
  let a := Y.left.homOfLE (leOfHom j)
  let d := X.left.homOfLE (leOfHom i)
  letI : IsAffine U.toScheme := hUW
  letI : IsAffine U'.toScheme := hUV
  letI : IsAffine W.toScheme := hW
  letI : IsAffine V.toScheme := hV
  have ea : a ≫ U.ι = U'.ι := Y.left.homOfLE_ι _
  have ed : d ≫ W.ι = V.ι := X.left.homOfLE_ι _
  have e : chartHom p.left V ≫ a = d ≫ chartHom p.left W := by
    rw [← cancel_mono U.ι, Category.assoc, ea, p.left.resLE_comp_ι, Category.assoc,
      p.left.resLE_comp_ι, ← Category.assoc, ed]
  have h := affineTorsorCotangentChart_natural H X Y p hp W.ι U.ι (chartHom p.left W)
    (p.left.resLE_comp_ι (chartLE p.left W)) V.ι U'.ι (chartHom p.left V)
    (p.left.resLE_comp_ι (chartLE p.left V)) a d e ed ea (b k)
  dsimp only at h
  let es : a.appTop ≫ (chartHom p.left V).appTop = (chartHom p.left W).appTop ≫ d.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, e]
  let ew : U.topIso.hom ≫ imageRingMap p.left W =
      (chartHom p.left W).appTop ≫ W.topIso.hom := (chartArrow p.left W).hom.w
  let ev : U'.topIso.hom ≫ imageRingMap p.left V =
      (chartHom p.left V).appTop ≫ V.topIso.hom := (chartArrow p.left V).hom.w
  have hs₁ : W.topIso.hom ≫ X.left.presheaf.map i.op = d.appTop ≫ V.topIso.hom :=
    (topIso_restrict_natural i).symm
  have hs₂ : U.topIso.hom ≫ Y.left.presheaf.map j.op = a.appTop ≫ U'.topIso.hom :=
    (topIso_restrict_natural j).symm
  have eo : (U.topIso.hom ≫ Y.left.presheaf.map j.op) ≫ imageRingMap p.left V =
      (chartHom p.left W).appTop ≫ (W.topIso.hom ≫ X.left.presheaf.map i.op) := by
    rw [Category.assoc, imageRingMap_naturality, ← Category.assoc]
    exact (congrArg (fun m : Γ(U, ⊤) ⟶ Γ(X.left, W) => m ≫ X.left.presheaf.map i.op) ew).trans
      (Category.assoc _ _ _)
  rw [relativeChartBasis_apply, relativeChartBasis_apply]
  have e' : (a.appTop ≫ U'.topIso.hom) ≫ imageRingMap p.left V =
      (chartHom p.left W).appTop ≫ (W.topIso.hom ≫ X.left.presheaf.map i.op) := by
    rw [← hs₂, eo]
  let z := (relativeChartIso H X Y p hp W hW hUW).hom
    (oneTensor (W.ι ≫ X.hom).appTop _ (b k))
  refine (differentialMap_comp ew (imageRingMap_naturality p.left i) eo rfl z).trans ?_
  have hc : CommRingCat.KaehlerDifferential.map eo z =
      CommRingCat.KaehlerDifferential.map e' z := by
    have hm : CommRingCat.KaehlerDifferential.map eo = CommRingCat.KaehlerDifferential.map e' := by
      apply CommRingCat.KaehlerDifferential.ext
      intro t
      rw [CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d]
    exact congrArg (fun m => m z) hm
  exact hc.trans ((differentialMap_comp es ev e' hs₁ z).symm.trans
    (congrArg (fun t : CommRingCat.KaehlerDifferential (chartHom p.left V).appTop =>
      CommRingCat.KaehlerDifferential.map ev t) h))

end RelativeChart

section CategoricalCotangentSequence

open scoped ModuleCat
open ModuleCat

private abbrev KD {R S : CommRingCat.{0}} (f : R ⟶ S) := CommRingCat.KaehlerDifferential f

private def cotangentInclusion {K R T : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T} (h : a ≫ r = b) :
    extendModule r (KD a) ⟶ KD b :=
  ((extendRestrictScalarsAdj r.hom).homEquiv _ _).symm
    (CommRingCat.KaehlerDifferential.map (g := 𝟙 K) (g' := r) (by simpa using h.symm))

set_option maxHeartbeats 800000 in
private theorem cotangentInclusion_one {K R T : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T} (h : a ≫ r = b) (x : KD a) :
    cotangentInclusion h (oneTensor r _ x) =
      CommRingCat.KaehlerDifferential.map (g := 𝟙 K) (g' := r) (by simpa using h.symm) x :=
  extensionAdj_one _ _ _

private def cotangentProjection {K R T : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T} (h : a ≫ r = b) : KD b ⟶ KD r := by
  let m := CommRingCat.KaehlerDifferential.map (f := b) (f' := r)
    (g := a) (g' := 𝟙 T) (by simpa using h)
  exact ModuleCat.ofHom {toFun := m, map_add' := m.hom.map_add, map_smul' := m.hom.map_smul}

private theorem cotangentProjection_d {K R T : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T} (h : a ≫ r = b) (t : T) :
    cotangentProjection h (CommRingCat.KaehlerDifferential.d t) =
      CommRingCat.KaehlerDifferential.d t :=
  CommRingCat.KaehlerDifferential.map_d (by simpa using h) t

set_option maxHeartbeats 1000000 in
private theorem categoricalCotangentSequence {K R T : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T} (h : a ≫ r = b)
    (hs : r.hom.FormallySmooth) :
    Function.Injective (cotangentInclusion h) ∧
      Function.Exact (cotangentInclusion h) (cotangentProjection h) ∧
      Function.Surjective (cotangentProjection h) := by
  letI : Algebra K R := a.hom.toAlgebra
  letI : Algebra K T := b.hom.toAlgebra
  letI : Algebra R T := r.hom.toAlgebra
  letI : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.symm)
  letI : Algebra.FormallySmooth R T := hs
  have hi : cotangentInclusion h = ModuleCat.ofHom (KaehlerDifferential.mapBaseChange K R T) := by
    apply extension_hom_ext r
    have hh : CommRingCat.KaehlerDifferential.map (f := a) (f' := b)
        (g := 𝟙 K) (g' := r) (by simpa using h.symm) =
      ModuleCat.ofHom (Y := (restrictScalars r.hom).obj (KD b)) (KaehlerDifferential.map K K R T) := by
      apply CommRingCat.KaehlerDifferential.ext
      intro t
      rw [CommRingCat.KaehlerDifferential.map_d]
      exact (KaehlerDifferential.map_D K K R T t).symm
    intro x
    rw [cotangentInclusion_one, hh]
    change KaehlerDifferential.map K K R T x =
      KaehlerDifferential.mapBaseChange K R T (1 ⊗ₜ[R] x)
    erw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
  have hq : cotangentProjection h = ModuleCat.ofHom (KaehlerDifferential.map K R T T) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro t
    rw [cotangentProjection_d]
    exact (KaehlerDifferential.map_D K R T T t).symm
  rw [hi, hq]
  exact cotangentSequence

private theorem cotangentProjection_natural
    {K R T R' T' : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T}
    {a' : K ⟶ R'} {b' : K ⟶ T'} {r' : R' ⟶ T'}
    {g : R ⟶ R'} {s : T ⟶ T'}
    (h : a ≫ r = b) (h' : a' ≫ r' = b')
    (ha : 𝟙 K ≫ a' = a ≫ g) (hb : 𝟙 K ≫ b' = b ≫ s)
    (hr : g ≫ r' = r ≫ s) (x : KD b) :
    cotangentProjection h' (CommRingCat.KaehlerDifferential.map hb x) =
      CommRingCat.KaehlerDifferential.map hr (cotangentProjection h x) := by
  let e : a' ≫ r' = b ≫ s := by rw [h', ← hb, Category.id_comp]
  change CommRingCat.KaehlerDifferential.map (g := a') (g' := 𝟙 T') (by simpa using h')
      (CommRingCat.KaehlerDifferential.map hb x) =
    CommRingCat.KaehlerDifferential.map hr
      (CommRingCat.KaehlerDifferential.map (g := a) (g' := 𝟙 T) (by simpa using h) x)
  have eq₁ : (𝟙 K ≫ a') ≫ r' = b ≫ s := by simpa using e
  have eq₂ : (a ≫ g) ≫ r' = b ≫ s := by rwa [← ha]
  rw [differentialMap_comp hb _ eq₁ (Category.comp_id _).symm,
    differentialMap_comp _ hr eq₂ (Category.id_comp _).symm]
  congr 1

set_option maxHeartbeats 1500000 in
private theorem cotangentInclusion_natural_one
    {K R T R' T' : CommRingCat.{0}}
    {a : K ⟶ R} {b : K ⟶ T} {r : R ⟶ T}
    {a' : K ⟶ R'} {b' : K ⟶ T'} {r' : R' ⟶ T'}
    {g : R ⟶ R'} {s : T ⟶ T'}
    (h : a ≫ r = b) (h' : a' ≫ r' = b')
    (ha : 𝟙 K ≫ a' = a ≫ g) (hb : 𝟙 K ≫ b' = b ≫ s)
    (hr : g ≫ r' = r ≫ s) (x : KD a) :
    CommRingCat.KaehlerDifferential.map hb (cotangentInclusion h (oneTensor r _ x)) =
      cotangentInclusion h' (oneTensor r' _ (CommRingCat.KaehlerDifferential.map ha x)) := by
  let ew : 𝟙 K ≫ b = a ≫ r := by simpa using h.symm
  let ev : 𝟙 K ≫ b' = a' ≫ r' := by simpa using h'.symm
  have eq : 𝟙 K ≫ b' = a ≫ (r ≫ s) := by rw [hb, ← Category.assoc, h]
  exact (congrArg (fun y : KD b => CommRingCat.KaehlerDifferential.map hb y)
    (cotangentInclusion_one h x)).trans
    ((differentialMap_comp ew hb eq rfl x).trans
      ((differentialMap_comp ha ev eq hr.symm x).symm.trans
        (cotangentInclusion_one h' (CommRingCat.KaehlerDifferential.map ha x)).symm))

end CategoricalCotangentSequence

section LocalDeterminant

open scoped ModuleCat
open ModuleCat

private theorem exteriorRestriction_multi {R S : Type} [CommRing R] [CommRing S]
    (r : R →+* S) (M : ModuleCat R) (N : ModuleCat S)
    (f : M ⟶ (restrictScalars r).obj N) {n : ℕ} (v : Fin n → M) :
    exteriorRestriction r M N f n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (fun i => f (v i)) := by
  unfold exteriorRestriction
  exact ModuleCat.exteriorPower.desc_mk _ _

private def exteriorExtension {R T : CommRingCat} (r : R ⟶ T) (M : ModuleCat R) (n : ℕ) :
    extendModule r (M.exteriorPower n) ⟶ (extendModule r M).exteriorPower n :=
  ((extendRestrictScalarsAdj r.hom).homEquiv _ _).symm
    (exteriorRestriction r.hom M (extendModule r M) ((extendRestrictScalarsAdj r.hom).unit.app M) n)

private theorem exteriorExtension_multi {R T : CommRingCat} (r : R ⟶ T)
    (M : ModuleCat R) {n : ℕ} (v : Fin n → M) :
    exteriorExtension r M n (oneTensor r _ (exteriorPower.ιMulti R n v)) =
      exteriorPower.ιMulti T n (oneTensor r M ∘ v) := by
  unfold exteriorExtension
  erw [extensionAdj_one, exteriorRestriction_multi]
  rfl

private def extendBasis {R T : CommRingCat} (r : R ⟶ T) {M : ModuleCat R}
    {κ : Type} (b : Basis κ R M) : Basis κ T (extendModule r M) :=
  letI : Algebra R T := r.hom.toAlgebra
  Algebra.TensorProduct.basis T b

private theorem extendBasis_apply {R T : CommRingCat} (r : R ⟶ T) {M : ModuleCat R}
    {κ : Type} (b : Basis κ R M) (i : κ) :
    extendBasis r b i = oneTensor r M (b i) := by
  letI : Algebra R T := r.hom.toAlgebra
  exact Algebra.TensorProduct.basis_apply b i

set_option maxHeartbeats 800000 in
private theorem exteriorExtension_bijective {R T : CommRingCat} (r : R ⟶ T)
    {M : ModuleCat R} {n : ℕ} (b : Basis (Fin n) R M) :
    Function.Bijective (exteriorExtension r M n) := by
  let a := extendBasis r (M := M.exteriorPower n) (topExteriorBasis b)
  let c := topExteriorBasis (extendBasis r b)
  let e := a.repr ≪≫ₗ c.repr.symm
  have h : (exteriorExtension r M n).hom = e.toLinearMap := by
    apply a.ext
    rintro ⟨⟩
    have he : e (a ()) = c () := by simp [e]
    change exteriorExtension r M n (a ()) = e (a ())
    rw [he]
    dsimp only [a, c]
    erw [extendBasis_apply, topExteriorBasis_apply, topExteriorBasis_apply, exteriorExtension_multi]
    congr 1
    funext i
    exact (extendBasis_apply r b i).symm
  change Function.Bijective (exteriorExtension r M n).hom
  rw [h]
  exact e.bijective

private def determinantChartMap {R T : CommRingCat} {r : R ⟶ T}
    {M : ModuleCat R} {N : ModuleCat T} {n k : ℕ}
    (i : extendModule r M ⟶ N) (w : Fin k → N) :
    extendModule r (M.exteriorPower n) ⟶ N.exteriorPower (n + k) :=
  exteriorExtension r M n ≫ ModuleCat.ofHom (wedgeWithLifts i.hom w)

private theorem determinantChartMap_multi {R T : CommRingCat} {r : R ⟶ T}
    {M : ModuleCat R} {N : ModuleCat T} {n k : ℕ}
    (i : extendModule r M ⟶ N) (w : Fin k → N) (v : Fin n → M) :
    determinantChartMap i w (oneTensor r _ (exteriorPower.ιMulti R n v)) =
      exteriorPower.ιMulti T (n + k) (Fin.append (fun j => i (oneTensor r M (v j))) w) := by
  change wedgeWithLifts i.hom w (exteriorExtension r M n
    (oneTensor r _ (exteriorPower.ιMulti R n v))) = _
  rw [exteriorExtension_multi, wedgeWithLifts_ιMulti]
  rfl

private def determinantChartIso {R T : CommRingCat} {r : R ⟶ T}
    {M : ModuleCat R} {N Q : ModuleCat T} {n k : ℕ}
    (b : Basis (Fin n) R M) (c : Basis (Fin k) T Q)
    (i : extendModule r M ⟶ N) (q : N ⟶ Q)
    (hi : Function.Injective i) (h : Function.Exact i q)
    (w : Fin k → N) (hw : ∀ j, q (w j) = c j) :
    extendModule r (M.exteriorPower n) ≅ N.exteriorPower (n + k) :=
  (LinearEquiv.ofBijective (determinantChartMap i w).hom
    ((wedgeWithLifts_bijective (extendBasis r b) c i.hom q.hom hi h w hw).comp
      (exteriorExtension_bijective r b))).toModuleIso

set_option maxHeartbeats 1200000 in
private theorem determinantChartMap_natural
    {R T R' T' : CommRingCat} {r : R ⟶ T} {r' : R' ⟶ T'} {a : R ⟶ R'} {s : T ⟶ T'}
    (sq : a ≫ r' = r ≫ s) {M : ModuleCat R} {M' : ModuleCat R'}
    {N : ModuleCat T} {N' Q' : ModuleCat T'} {n k : ℕ}
    (b : Basis (Fin n) R M) (b' : Basis (Fin n) R' M')
    (f : M ⟶ (restrictScalars a.hom).obj M') (g : N ⟶ (restrictScalars s.hom).obj N')
    (i : extendModule r M ⟶ N) (i' : extendModule r' M' ⟶ N')
    (q' : N' ⟶ Q') (he : Function.Exact i' q')
    (w : Fin k → N) (w' : Fin k → N')
    (hi : ∀ x, g (i (oneTensor r _ x)) = i' (oneTensor r' _ (f x)))
    (hw : ∀ j, q' (g (w j)) = q' (w' j)) :
    determinantChartMap (n := n) i w ≫ exteriorRestriction s.hom N N' g (n + k) =
      extensionSquare sq (exteriorRestriction a.hom M M' f n) ≫
        (restrictScalars s.hom).map (determinantChartMap i' w') := by
  apply ((extendRestrictScalarsAdj r.hom).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply (topExteriorBasis b).ext
  rintro ⟨⟩
  let v : M.exteriorPower n := exteriorPower.ιMulti R n b
  let u := fun j => (show M' from f (b j))
  let leftWedge := Fin.append (fun j => i (oneTensor r M (b j))) w
  let rightWedge := Fin.append (fun j => i' (oneTensor r' M' (u j))) w'
  let F := exteriorRestriction a.hom M M' f n
  let G := exteriorRestriction s.hom N N' g (n + k)
  let A := determinantChartMap (n := n) i w
  let B := determinantChartMap (n := n) i' w'
  let z := oneTensor r (M.exteriorPower n) v
  change G (A (oneTensor r _ (topExteriorBasis b ()))) =
    B (extensionSquare sq F (oneTensor r _ (topExteriorBasis b ())))
  erw [topExteriorBasis_apply]
  change G (A z) = B (extensionSquare sq F z)
  have hA : A z = exteriorPower.ιMulti T (n + k) leftWedge :=
    determinantChartMap_multi i w b
  have hG : G (exteriorPower.ιMulti T (n + k) leftWedge) =
      exteriorPower.ιMulti T' (n + k) (fun j => (show N' from g (leftWedge j))) :=
    exteriorRestriction_multi s.hom N N' g leftWedge
  have hF : F v = exteriorPower.ιMulti R' n u := exteriorRestriction_multi a.hom M M' f b
  have hZ : extensionSquare sq F z = oneTensor r' (M'.exteriorPower n) (F v) :=
    extensionSquare_tmul_one sq F v
  have hB : B (oneTensor r' (M'.exteriorPower n) (exteriorPower.ιMulti R' n u)) =
      exteriorPower.ιMulti T' (n + k) rightWedge := determinantChartMap_multi i' w' u
  have hg : (fun j => (show N' from g (Fin.append (fun l => i (oneTensor r _ (b l))) w j))) =
      Fin.append (fun l => i' (oneTensor r' _ (u l))) (fun l => g (w l)) := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have hl := Fin.append_left (fun l => (show N' from i' (oneTensor r' _ (u l))))
          (fun l => (show N' from g (w l))) l
      exact (congrArg (fun t : N => (show N' from g t))
        (Fin.append_left (fun l => i (oneTensor r _ (b l))) w l)).trans
        ((hi (b l)).trans hl.symm)
    · exact (congrArg (fun t : N => (show N' from g t))
        (Fin.append_right (fun l => i (oneTensor r _ (b l))) w l)).trans
        (Fin.append_right (fun l => (show N' from i' (oneTensor r' _ (u l))))
          (fun l => (show N' from g (w l))) l).symm
  have eq := wedgeWithLifts_independent (extendBasis r' b') i'.hom q'.hom he
    (fun j => g (w j)) w' hw
  let v' := oneTensor r' M' ∘ u
  let w'' : Fin k → N' := fun j => g (w j)
  have hgen : exteriorPower.ιMulti T' (n + k) (Fin.append (i'.hom ∘ v') w'') =
      exteriorPower.ιMulti T' (n + k) (Fin.append (i'.hom ∘ v') w') :=
    (wedgeWithLifts_ιMulti i'.hom w'' v').symm.trans
      ((LinearMap.congr_fun eq (exteriorPower.ιMulti T' n v')).trans
        (wedgeWithLifts_ιMulti i'.hom w' v'))
  have hwedge : exteriorPower.ιMulti T' (n + k) (fun j => (show N' from g (leftWedge j))) =
      exteriorPower.ιMulti T' (n + k) rightWedge := by
    dsimp only [leftWedge, rightWedge]
    rw [hg]
    exact hgen
  exact (congrArg (fun y : N.exteriorPower (n + k) => G y) hA).trans
    (hG.trans (hwedge.trans (hB.symm.trans
      (congrArg (fun y : extendModule r' (M'.exteriorPower n) => B y)
        (hZ.trans (congrArg (oneTensor r' (M'.exteriorPower n)) hF))).symm)))

end LocalDeterminant

section CanonicalCharts

open Opposite ModuleCat

private abbrev cotangentPresheaf {X : Scheme} (f : X ⟶ complexPoint) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' (scalarsToSections f)

private theorem chartScalarSquare {X Y : Over complexPoint} (p : X ⟶ Y)
    [UniversallyOpen p.left] (V : X.left.Opens) :
    chartScalars Y.hom ((chartImage p.left).obj V) ≫ imageRingMap p.left V =
      chartScalars X.hom V := by
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appLE ⊤ _ (by simp)) ≫
    imageRingMap p.left V = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appLE ⊤ V (by simp)
  let U := (chartImage p.left).obj V
  let u : U ≤ Y.hom ⁻¹ᵁ ⊤ := by simp
  have ec := Scheme.Hom.appLE_comp_appLE p.left Y.hom ⊤ U V u (chartLE p.left V)
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appLE ⊤ U u) ≫
      p.left.appLE U V (chartLE p.left V) = _
  erw [Category.assoc, ec]
  have e {f g : X.left ⟶ complexPoint} (e : f = g)
      (a : V ≤ f ⁻¹ᵁ ⊤) (b : V ≤ g ⁻¹ᵁ ⊤) :
      f.appLE ⊤ V a = g.appLE ⊤ V b := by
    subst g
    rfl
  erw [e (Over.w p) _ (by simp)]

private theorem chartScalarRestriction {X : Scheme} (f : X ⟶ complexPoint)
    {V W : X.Opens} (i : V ⟶ W) :
    𝟙 (CommRingCat.of ℂ) ≫ chartScalars f V =
      chartScalars f W ≫ X.presheaf.map i.op :=
  (scalarsToSections f).naturality i.op

private theorem chartExact {X Y : Over complexPoint} (p : X ⟶ Y)
    [UniversallyOpen p.left] [Smooth p.left] (V : X.left.Opens)
    (hV : IsAffineOpen V) (hU : IsAffineOpen ((chartImage p.left).obj V)) :
    Function.Injective (cotangentInclusion (chartScalarSquare p V)) ∧
      Function.Exact (cotangentInclusion (chartScalarSquare p V))
        (cotangentProjection (chartScalarSquare p V)) ∧
      Function.Surjective (cotangentProjection (chartScalarSquare p V)) :=
  categoricalCotangentSequence (chartScalarSquare p V)
    (p.left.smooth_appLE hU hV (chartLE p.left V)).formallySmooth

private theorem chartImage_nonempty {X Y : Scheme} (p : X ⟶ Y) [UniversallyOpen p]
    (V : X.Opens) (hV : Nonempty V) : Nonempty ((chartImage p).obj V) := by
  obtain ⟨⟨x, hx⟩⟩ := hV
  exact ⟨⟨p x, ⟨x, hx, rfl⟩⟩⟩

private def goodChartBaseBasis {X Y : Over complexPoint} (p : X ⟶ Y)
    [UniversallyOpen p.left] [IsIntegral Y.left] [Smooth Y.hom]
    (V : X.left.Opens) (hV : V ∈ goodCharts p.left Y.hom) :
    Basis (Fin (complexDegree Y.left)) Γ(Y.left, (chartImage p.left).obj V)
      (KD (chartScalars Y.hom ((chartImage p.left).obj V))) := by
  letI := chartImage_nonempty p.left V hV.2.1
  letI := hV.2.2.2
  exact (affineCotangentBasis Y.hom _ hV.2.2.1).some

private def goodChartLifts
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X] [IsAffine H.left]
    (p : X ⟶ Y) [UniversallyOpen p.left] [Smooth p.left] (hp : IsTorsor H X Y p)
    {k : ℕ} (c : Basis (Fin k) Γ(complexPoint, ⊤) (GroupCotangent H))
    (V : X.left.Opens) (hV : V ∈ goodCharts p.left Y.hom) (j : Fin k) :
    KD (chartScalars X.hom V) :=
  Classical.choose ((chartExact p V hV.1 hV.2.2.1).2.2
    (relativeChartBasis H X Y p hp V hV.1 hV.2.2.1 c j))

private theorem goodChartLifts_spec
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X] [IsAffine H.left]
    (p : X ⟶ Y) [UniversallyOpen p.left] [Smooth p.left] (hp : IsTorsor H X Y p)
    {k : ℕ} (c : Basis (Fin k) Γ(complexPoint, ⊤) (GroupCotangent H))
    (V : X.left.Opens) (hV : V ∈ goodCharts p.left Y.hom) (j : Fin k) :
    cotangentProjection (chartScalarSquare p V) (goodChartLifts H X Y p hp c V hV j) =
      relativeChartBasis H X Y p hp V hV.1 hV.2.2.1 c j :=
  Classical.choose_spec ((chartExact p V hV.1 hV.2.2.1).2.2
    (relativeChartBasis H X Y p hp V hV.1 hV.2.2.1 c j))

private theorem torsorDimension
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X] [IsAffine H.left]
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (p : X ⟶ Y) [UniversallyOpen p.left] [Smooth p.left] (hp : IsTorsor H X Y p)
    {k : ℕ} (c : Basis (Fin k) Γ(complexPoint, ⊤) (GroupCotangent H)) :
    complexDegree Y.left + k = complexDegree X.left := by
  obtain ⟨V, hV, _, _⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_goodCharts p.left Y.hom)
    (U := ⊤) (x := genericPoint X.left) (by simp)
  letI := hV.2.1
  let i := cotangentInclusion (chartScalarSquare p V)
  let q := cotangentProjection (chartScalarSquare p V)
  let hs := chartExact p V hV.1 hV.2.2.1
  let B := exactSequenceBasis (extendBasis (imageRingMap p.left V) (goodChartBaseBasis p V hV))
    (relativeChartBasis H X Y p hp V hV.1 hV.2.2.1 c)
    i.hom q.hom hs.1 hs.2.1 (goodChartLifts H X Y p hp c V hV)
    (goodChartLifts_spec H X Y p hp c V hV)
  exact affineCotangentBasis_card X.hom V hV.1 B

private def torsorDeterminantChartIso
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X] [IsAffine H.left]
    [IsIntegral Y.left] [Smooth Y.hom]
    (p : X ⟶ Y) [UniversallyOpen p.left] [Smooth p.left] (hp : IsTorsor H X Y p)
    {k : ℕ} (c : Basis (Fin k) Γ(complexPoint, ⊤) (GroupCotangent H))
    (V : X.left.Opens) (hV : V ∈ goodCharts p.left Y.hom) :
    (openPullbackPresheaf p.left
      (exteriorPresheaf (cotangentPresheaf Y.hom) (complexDegree Y.left))).obj (op V) ≅
    (exteriorPresheaf (cotangentPresheaf X.hom) (complexDegree Y.left + k)).obj (op V) :=
  determinantChartIso (goodChartBaseBasis p V hV)
    (relativeChartBasis H X Y p hp V hV.1 hV.2.2.1 c)
    (cotangentInclusion (chartScalarSquare p V)) (cotangentProjection (chartScalarSquare p V))
    (chartExact p V hV.1 hV.2.2.1).1 (chartExact p V hV.1 hV.2.2.1).2.1
    (goodChartLifts H X Y p hp c V hV) (goodChartLifts_spec H X Y p hp c V hV)

set_option maxHeartbeats 1500000 in
private theorem torsorDeterminantChartIso_natural
    (H X Y : Over complexPoint) [GrpObj H] [ModObj H X] [IsAffine H.left]
    [IsIntegral Y.left] [Smooth Y.hom]
    (p : X ⟶ Y) [UniversallyOpen p.left] [Smooth p.left] (hp : IsTorsor H X Y p)
    {k : ℕ} (c : Basis (Fin k) Γ(complexPoint, ⊤) (GroupCotangent H))
    {V W : X.left.Opens} (hW : W ∈ goodCharts p.left Y.hom) (hV : V ∈ goodCharts p.left Y.hom)
    (i : V ⟶ W)
    (x : (openPullbackPresheaf p.left
      (exteriorPresheaf (cotangentPresheaf Y.hom) (complexDegree Y.left))).obj (op W)) :
    (exteriorPresheaf (cotangentPresheaf X.hom) (complexDegree Y.left + k)).map i.op
      ((torsorDeterminantChartIso H X Y p hp c W hW).hom x) =
    (torsorDeterminantChartIso H X Y p hp c V hV).hom
      ((openPullbackPresheaf p.left (exteriorPresheaf (cotangentPresheaf Y.hom)
        (complexDegree Y.left))).map i.op x) := by
  let e := (chartImage p.left).map i
  let ha := chartScalarRestriction Y.hom e
  let hb := chartScalarRestriction X.hom i
  let hr := imageRingMap_naturality p.left i
  let h := chartScalarSquare p W
  let h' := chartScalarSquare p V
  let w := goodChartLifts H X Y p hp c W hW
  let w' := goodChartLifts H X Y p hp c V hV
  have hw (j : Fin k) :
      cotangentProjection h' (CommRingCat.KaehlerDifferential.map hb (w j)) =
        cotangentProjection h' (w' j) := by
    rw [cotangentProjection_natural h h' ha hb hr, goodChartLifts_spec, goodChartLifts_spec]
    exact relativeChartBasis_natural H X Y p hp i hW.1 hW.2.2.1 hV.1 hV.2.2.1 c j
  have eq := determinantChartMap_natural hr (goodChartBaseBasis p W hW)
    (goodChartBaseBasis p V hV)
    (CommRingCat.KaehlerDifferential.map ha) (CommRingCat.KaehlerDifferential.map hb)
    (cotangentInclusion h) (cotangentInclusion h') (cotangentProjection h')
    (chartExact p V hV.1 hV.2.2.1).2.1 w w' (cotangentInclusion_natural_one h h' ha hb hr) hw
  exact ConcreteCategory.congr_hom eq x

end CanonicalCharts

end
end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_460555.main := by
  intro H X Y _ _ p hAffine hFinite hIntegral hSeparated hCompact hSmoothX hSmoothY hProjective hp
  letI : IsAffine H.left := hAffine
  letI : LocallyOfFiniteType H.hom := hFinite
  letI : IsIntegral X.left := hIntegral
  letI : QuasiCompact X.hom := hCompact
  letI : Smooth X.hom := hSmoothX
  letI : Smooth Y.hom := hSmoothY
  letI : Flat p.left := hp.1
  letI : LocallyOfFinitePresentation p.left := hp.2.1
  letI : Surjective p.left := hp.2.2.1
  letI : IsIntegral Y.left := quotientIntegral p.left
  letI : Smooth p.left := torsorSmooth H X Y p hp
  obtain ⟨k, ⟨c⟩⟩ := unitCotangent_hasBasis H
  let P := exteriorPresheaf (cotangentPresheaf Y.hom) (complexDegree Y.left)
  let Q := exteriorPresheaf (cotangentPresheaf X.hom) (complexDegree Y.left + k)
  have hQ : (moduleSheafify X.left).obj Q = canonicalBundle X.hom := by
    change (moduleSheafify X.left).obj (exteriorPresheaf _ (complexDegree Y.left + k)) =
      (moduleSheafify X.left).obj (exteriorPresheaf _ (complexDegree X.left))
    rw [torsorDimension H X Y p hp c]
    rfl
  refine ⟨openPullbackSheafIso p.left P ≪≫ ?_ ≪≫ eqToIso hQ⟩
  exact sheafifyIsoOnBasis (openPullbackPresheaf p.left P) Q (isBasis_goodCharts p.left Y.hom)
    (torsorDeterminantChartIso H X Y p hp c) (torsorDeterminantChartIso_natural H X Y p hp c)
