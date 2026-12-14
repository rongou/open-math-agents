import OMAStatements.S_mo_456499

/-
Crux. For every field K in universe u, every group object G over K, every
pair of G-objects X and Y, every pair of K-schemes QX and QY, every
qX : X ⟶ QX and qY : Y ⟶ QY satisfying IsAllStableQuotient, every
G-equivariant f : X ⟶ Y, and every fbar : QX ⟶ QY satisfying
qX ≫ fbar = f ≫ qY, the comparison X ⟶ QX ×[QY] Y is surjective.
That is, for each scheme point t of QX ×[QY] Y there is a scheme point x
of X whose image under the morphism induced by qX and f is t.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_456499
open scoped AlgebraicGeometry

universe u

private theorem comparison_surjective
    {K : Type u} [Field K]
    {G X Y QX QY : OverField K} [GrpObj G] [ModObj G X] [ModObj G Y]
    (qX : X ⟶ QX) (qY : Y ⟶ QY)
    (hX : IsAllStableQuotient (G := G) qX)
    (hY : IsAllStableQuotient (G := G) qY)
    (f : X ⟶ Y) (fbar : QX ⟶ QY) [IsModHom G f]
    (h : qX ≫ fbar = f ≫ qY) :
    Surjective (pullback.lift qX.left f.left
      (congrArg (fun m => m.left) h) :
      X.left ⟶ pullback fbar.left qY.left) := by
  let T := pullback fbar.left qY.left
  let a : T ⟶ QX.left := pullback.fst _ _
  let b : T ⟶ Y.left := pullback.snd _ _
  let P := pullback qX.left a
  let p : P ⟶ X.left := pullback.fst _ _
  let r : P ⟶ T := pullback.snd _ _
  let c : X.left ⟶ T := pullback.lift qX.left f.left
    (congrArg (fun m => m.left) h)
  change Surjective c
  letI : Surjective qX.left := hX.surjective
  haveI : Surjective r := inferInstanceAs (Surjective (pullback.snd qX.left a))
  refine ⟨fun t => ?_⟩
  obtain ⟨s, hs⟩ := r.surjective t
  let L := AlgebraicClosure (P.residueField s)
  let d : Spec (CommRingCat.of L) ⟶ P :=
    Spec.map (CommRingCat.ofHom (algebraMap (P.residueField s) L)) ≫ P.fromSpecResidueField s
  have hd : d default = s := by
    rw [Scheme.Hom.comp_apply]
    exact P.fromSpecResidueField_apply s _
  have hab : a ≫ fbar.left = b ≫ qY.left := pullback.condition
  have hpr : p ≫ qX.left = r ≫ a := pullback.condition
  let π := d ≫ p ≫ X.hom
  letI : Algebra K L := (Spec.preimage π).hom.toAlgebra
  have hπ : (extensionSpectrum (K := K) L).hom = π := Spec.map_preimage π
  let x : extensionSpectrum (K := K) L ⟶ X := Over.homMk (d ≫ p) (by
    exact (Category.assoc d p X.hom).trans hπ.symm)
  have hrY : r ≫ b ≫ Y.hom = p ≫ X.hom := by
    rw [← qY.w, ← reassoc_of% hab, ← reassoc_of% hpr, fbar.w, qX.w]
  let y : extensionSpectrum (K := K) L ⟶ Y := Over.homMk (d ≫ r ≫ b) (by
    exact (Category.assoc d (r ≫ b) Y.hom).trans
      ((congrArg (fun k => d ≫ k) ((Category.assoc r b Y.hom).trans hrY)).trans hπ.symm))
  have heq : (x ≫ f) ≫ qY = y ≫ qY := by
    apply Over.OverMorphism.ext
    change ((d ≫ p) ≫ f.left) ≫ qY.left = (d ≫ r ≫ b) ≫ qY.left
    have hh : qX.left ≫ fbar.left = f.left ≫ qY.left :=
      congrArg (fun m => m.left) h
    have h' : p ≫ f.left ≫ qY.left = r ≫ b ≫ qY.left := by
      rw [← hh, reassoc_of% hpr, hab]
    simpa only [Category.assoc] using congrArg (fun k => d ≫ k) h'
  obtain ⟨g, hg⟩ := (hY.orbitFibers L (x ≫ f) y).mp heq
  have hxq : (g • x) ≫ qX = x ≫ qX := by
    rw [Hom.smul_def, Category.assoc, hX.invariant, lift_snd_assoc]
  have hxf : (g • x) ≫ f = y := by
    rwa [IsModHom.map_smul]
  have hc : (g • x).left ≫ c = d ≫ r := by
    apply pullback.hom_ext
    · change ((g • x).left ≫ c) ≫ a = (d ≫ r) ≫ a
      have hcA : c ≫ a = qX.left := pullback.lift_fst _ _ _
      rw [Category.assoc, hcA]
      have hxq' : (g • x).left ≫ qX.left = (d ≫ p) ≫ qX.left :=
        congrArg (fun m => m.left) hxq
      rw [hxq', Category.assoc, hpr, ← Category.assoc]
    · change ((g • x).left ≫ c) ≫ b = (d ≫ r) ≫ b
      have hcB : c ≫ b = f.left := pullback.lift_snd _ _ _
      rw [Category.assoc, hcB, Category.assoc]
      exact congrArg (fun m => m.left) hxf
  let point : Spec (CommRingCat.of L) := default
  refine ⟨(g • x).left point, ?_⟩
  change ((g • x).left ≫ c) point = t
  rw [hc]
  change r (d point) = t
  rw [show d point = s from hd, hs]

private theorem closed_of_open_baseChange {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (q : Y' ⟶ Y) [Surjective q] [UniversallyOpen q]
    [UniversallyClosed (pullback.snd f q)] : UniversallyClosed f := by
  haveI : UniversallyClosed (pullback.fst q f) := by
    rw [← pullbackSymmetry_hom_comp_snd]
    infer_instance
  refine ⟨MorphismProperty.universally_mk' _ _ fun {T} g _ s hs => ?_⟩
  let r := pullback.map _ _ _ _ (pullback.snd q g) (pullback.snd q f) q
    (pullback.condition (f := q) (g := g)) (pullback.condition (f := q) (g := f))
  have hpre : IsClosed ((pullback.snd q g).base ⁻¹' ((pullback.fst g f).base '' s)) := by
    rw [← Scheme.image_preimage_eq_of_isPullback (isPullback_map_snd_snd q g f)]
    exact (pullback.fst (pullback.fst q g) (pullback.fst q f)).isClosedMap _
      (hs.preimage (Scheme.Hom.continuous r))
  exact (((pullback.snd q g).isOpenMap.isQuotientMap
    (pullback.snd q g).continuous (pullback.snd q g).surjective).isClosed_preimage).mp hpre

private theorem finiteFibers_of_comparison {X Y QX QY : Scheme.{u}}
    (qX : X ⟶ QX) (qY : Y ⟶ QY) (f : X ⟶ Y) (fbar : QX ⟶ QY)
    (h : qX ≫ fbar = f ≫ qY) [Surjective qY] [IsFinite f]
    [Surjective (pullback.lift qX f h : X ⟶ pullback fbar qY)] :
    ∀ v : QY, (fbar ⁻¹' {v}).Finite := by
  intro v
  obtain ⟨y, hy⟩ := qY.surjective v
  refine ((f.finite_preimage_singleton y).image qX).subset ?_
  intro z hz
  have hz' : fbar z = v := hz
  obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback z y (hz'.trans hy.symm)
  obtain ⟨x, hx⟩ := (pullback.lift qX f h : X ⟶ pullback fbar qY).surjective t
  refine ⟨x, ?_, ?_⟩
  · change f x = y
    simpa only [← hx, ← Scheme.Hom.comp_apply, pullback.lift_snd] using ht₂
  · simpa only [← hx, ← Scheme.Hom.comp_apply, pullback.lift_fst] using ht₁

private theorem variety_properties {K : Type u} [Field K] {X : OverField K}
    (hX : IsQuasiProjectiveVariety X) : IsSeparated X.hom ∧ LocallyOfFiniteType X.hom := by
  obtain ⟨n, i, hi⟩ := hX.2
  let R := MvPolynomial (Fin (n + 1)) K
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
  letI : Algebra K (A 0) := SetLike.GradeZero.instAlgebra A
  letI : IsScalarTower K (A 0) R := ⟨fun k a x => by
    change (k • (a : R)) * x = k • ((a : R) * x)
    exact smul_mul_assoc k (a : R) x⟩
  letI : Algebra.FiniteType (A 0) R := Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  let c : K →+* (A 0) := algebraMap K (A 0)
  have hc : Function.Surjective c := by
    intro a
    have ha : (a : R) ∈ (1 : Submodule K R) := by
      simpa only [A, MvPolynomial.homogeneousSubmodule_zero] using a.property
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp ha
    exact ⟨k, Subtype.ext hk⟩
  let p := Spec.map (CommRingCat.ofHom c)
  have hp : LocallyOfFiniteType p :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.FiniteType.of_surjective c hc)
  have hsep : IsSeparated (projectiveSpace K n).hom := by
    change IsSeparated (Proj.toSpecZero A ≫ p)
    infer_instance
  have hft : LocallyOfFiniteType (projectiveSpace K n).hom := by
    change LocallyOfFiniteType (Proj.toSpecZero A ≫ p)
    infer_instance
  rw [← i.w]
  exact ⟨inferInstance, inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_456499.main := by
  intro K _ _ _ G X Y QX QY _ _ _ _ _ _ hQX _ qX qY hX hY f fbar hfMod hf h
  haveI : Surjective qY.left := hY.surjective
  haveI : UniversallyOpen qY.left := hY.universallyOpen
  have hh : qX.left ≫ fbar.left = f.left ≫ qY.left := congrArg (fun m => m.left) h
  let c : X.left ⟶ pullback fbar.left qY.left := pullback.lift qX.left f.left hh
  haveI : Surjective c := comparison_surjective qX qY hX hY f fbar h
  haveI : UniversallyClosed (c ≫ pullback.snd fbar.left qY.left) := by
    change UniversallyClosed (pullback.lift qX.left f.left hh ≫ pullback.snd fbar.left qY.left)
    rw [pullback.lift_snd]
    infer_instance
  haveI : UniversallyClosed (pullback.snd fbar.left qY.left) :=
    UniversallyClosed.of_comp_surjective c _
  have hc : UniversallyClosed fbar.left := closed_of_open_baseChange fbar.left qY.left
  obtain ⟨hsep, hft⟩ := variety_properties hQX
  haveI : IsSeparated (fbar.left ≫ QY.hom) := by rw [fbar.w]; exact hsep
  haveI : LocallyOfFiniteType (fbar.left ≫ QY.hom) := by rw [fbar.w]; exact hft
  haveI : IsSeparated fbar.left := IsSeparated.of_comp fbar.left QY.hom
  haveI : LocallyOfFiniteType fbar.left := locallyOfFiniteType_of_comp fbar.left QY.hom
  haveI : LocallyQuasiFinite fbar.left :=
    LocallyQuasiFinite.of_finite_preimage_singleton _
      (finiteFibers_of_comparison qX.left qY.left f.left fbar.left hh)
  haveI : IsProper fbar.left :=
    { toIsSeparated := inferInstance
      toUniversallyClosed := hc
      toLocallyOfFiniteType := inferInstance }
  exact IsFinite.of_isProper_of_locallyQuasiFinite fbar.left
