import OMAStatements.S_mo_394045
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-
Crux. For every pair of schemes W and U in universe zero, every structural
map w : W ⟶ ComplexSpectrum, every structural map u : U ⟶ ComplexSpectrum,
and every morphism g : W ⟶ U with g ≫ u = w, if w and u are smooth,
g is quasi-compact, separated, surjective, and universally injective, and
for every x in the set of generic points of irreducible components of W,
g x is a generic point of an irreducible component of U, then IsIso g.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_394045
open TopologicalSpace
open scoped Topology

private lemma etale_locallyQuasiFinite {A B : Scheme.{0}} (f : A ⟶ B) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite]
  have hf : affineLocally RingHom.Etale f :=
    (HasRingHomProperty.eq_affineLocally @Etale) ▸ (inferInstance : Etale f)
  refine affineLocally_le (fun {R S} {_ _} {v} hv ↦ ?_) f hf
  letI := v.toAlgebra
  have : Algebra.Etale R S := RingHom.etale_algebraMap.mp hv
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

private lemma reduced_of_etale_field {K : Type} [Field K] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of K)) [Etale f] : IsReduced A := by
  letI (x : A) : _root_.IsReduced (A.presheaf.stalk x) := by
    obtain ⟨i, y, rfl⟩ := A.affineCover.exists_eq x
    let a := A.affineCover.f i
    let R := Γ(A.affineCover.X i, ⊤)
    haveI : IsAffine (A.affineCover.X i) := inferInstance
    let b : Spec R ⟶ A.affineCover.X i := (A.affineCover.X i).isoSpec.inv
    haveI : IsIso b := by dsimp [b]; infer_instance
    let q := Spec.preimage (b ≫ a ≫ f)
    have he : Etale (Spec.map q) := by
      rw [show Spec.map q = b ≫ a ≫ f from Spec.map_preimage _]
      dsimp [a]
      infer_instance
    have hq : q.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp he
    letI := q.hom.toAlgebra
    have : Algebra.Etale K R := RingHom.etale_algebraMap.mp hq
    have : _root_.IsReduced R := Algebra.FormallyUnramified.isReduced_of_field K _
    have : IsReduced (A.affineCover.X i) :=
      isReduced_of_isOpenImmersion (A.affineCover.X i).isoSpec.hom
    exact isReduced_of_injective (a.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (a.stalkMap y)).1
  exact isReduced_of_isReduced_stalk A

private lemma etale_geometricallyReduced {A B : Scheme.{0}} (f : A ⟶ B) [Etale f] :
    GeometricallyReduced f := by
  constructor
  intro K _ y Z fst snd h
  have : Etale snd := MorphismProperty.of_isPullback h inferInstance
  exact reduced_of_etale_field snd

private lemma residueField_iso_of_radicial {W U : Scheme.{0}} (g : W ⟶ U)
    [UniversallyInjective g] (w : W) [CharZero (U.residueField (g w))] :
    IsIso (g.residueFieldMap w) := by
  have h := ((tfae_universallyInjective g).out 0 2).mp (inferInstance : UniversallyInjective g)
  obtain ⟨_, h⟩ := h
  have h := h w
  algebraize [(g.residueFieldMap w).hom]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable _ _)

private lemma lift_field_point {W U : Scheme.{0}} (g : W ⟶ U)
    [UniversallyInjective g] [Surjective g] {K : Type} [Field K] [CharZero K]
    (p : Spec (CommRingCat.of K) ⟶ U) : ∃ q, q ≫ g = p := by
  obtain ⟨⟨z, a⟩, rfl⟩ := (U.SpecToEquivOfField K).symm.surjective p
  obtain ⟨w, rfl⟩ := Surjective.surj (f := g) z
  have : CharZero (U.residueField (g w)) := RingHom.charZero a.hom
  have : IsIso (g.residueFieldMap w) := residueField_iso_of_radicial g w
  refine ⟨Spec.map (inv (g.residueFieldMap w) ≫ a) ≫ W.fromSpecResidueField w, ?_⟩
  simp only [Scheme.SpecToEquivOfField_symm_apply, Category.assoc,
    ← g.SpecMap_residueFieldMap_fromSpecResidueField w, ← Spec.map_comp_assoc,
    Category.assoc, IsIso.hom_inv_id_assoc]

private lemma lift_discrete {V W U : Scheme.{0}} (g : W ⟶ U)
    [UniversallyInjective g] [Surjective g] (u : U ⟶ ComplexSpectrum)
    [IsReduced V] [DiscreteTopology V] (v : V ⟶ U) : ∃ r, r ≫ g = v := by
  classical
  let O (z : V) : V.Opens := ⟨{z}, isOpen_discrete _⟩
  have hcol : Nonempty (IsColimit (Cofan.mk V (fun z ↦ (O z).ι))) := by
    apply nonempty_isColimit_cofanMk_of
    · simp only [Scheme.Opens.opensRange_ι]
      ext x
      simp [O]
    · intro x y hxy
      simpa [O, ← Opens.coe_disjoint] using Set.disjoint_singleton.mpr hxy
  let c := hcol.some
  -- Each singleton open is the spectrum of its field of sections.
  have lift (z : V) : ∃ q : (O z).toScheme ⟶ W, q ≫ g = (O z).ι ≫ v := by
    haveI : Subsingleton (O z).toScheme := by
      constructor
      intro x y
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm
    haveI : Nonempty (O z).toScheme := ⟨⟨z, rfl⟩⟩
    haveI : IrreducibleSpace (O z).toScheme := by
      apply (irreducibleSpace_def _).mpr
      have he : (⊤ : Set (O z).toScheme) = {⟨z, rfl⟩} := by
        ext t
        exact ⟨fun _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim _ _),
          fun _ ↦ Set.mem_univ _⟩
      rw [he]
      exact isIrreducible_singleton
    haveI : IsIntegral (O z).toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    letI : Field Γ((O z).toScheme, ⊤) := (isField_of_isIntegral_of_subsingleton _).toField
    let p := (O z).toScheme.isoSpec.inv ≫ (O z).ι ≫ v
    haveI : CharZero Γ((O z).toScheme, ⊤) :=
      charZero_of_injective_ringHom (Spec.preimage (p ≫ u)).hom.injective
    obtain ⟨q, hq⟩ := lift_field_point g p
    exact ⟨(O z).toScheme.isoSpec.hom ≫ q, by simp [Category.assoc, hq, p]⟩
  choose q hq using lift
  refine ⟨Cofan.IsColimit.desc c q, ?_⟩
  apply Cofan.IsColimit.hom_ext c
  intro z
  rw [Cofan.IsColimit.fac_assoc]
  exact hq z

private lemma smooth_chart {Z : Scheme.{0}} (f : Z ⟶ ComplexSpectrum)
    [Smooth f] (x : Z) :
    ∃ (V : Z.Opens), x ∈ V ∧ IsAffine V.toScheme ∧
      ∃ (n : ℕ) (e : V.toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n)
        Γ(ComplexSpectrum, ⊤)))), Etale e := by
  obtain ⟨B, hB, V, hV, hx, hVB, hs⟩ := Smooth.exists_isStandardSmooth f x
  have h : B = ⊤ := by
    ext y
    have : y = f x := Subsingleton.elim _ _
    simp [this, show f x ∈ B from hVB hx]
  subst B
  obtain ⟨n, a, -, ha⟩ := hs.exists_etale_mvPolynomial
  refine ⟨V, hx, hV, n, hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom a), ?_⟩
  have : Etale (Spec.map (CommRingCat.ofHom a)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ha
  infer_instance

set_option maxRecDepth 2048 in
private lemma normalization_fraction_iso {D : Type} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap D (FractionRing D)))).fromNormalization := by
  let A := CommRingCat.of D
  let K := CommRingCat.of (FractionRing D)
  let a : A ⟶ K := CommRingCat.ofHom (algebraMap D (FractionRing D))
  let j := Spec.map a
  change IsIso j.fromNormalization
  -- Transport integrality of global sections through the affine section isomorphisms.
  let e := (Scheme.ΓSpecIso A).hom
  let d := (Scheme.ΓSpecIso K).hom
  have hcomm : d.hom.comp j.appTop.hom = a.hom.comp e.hom := by
    change (j.appTop ≫ d).hom = (e ≫ a).hom
    rw [Scheme.ΓSpecIso_naturality a]
  have hdinj : Function.Injective d := (ConcreteCategory.bijective_of_isIso d).1
  have he : Function.Bijective e := ConcreteCategory.bijective_of_isIso e
  have hε : Function.Injective a := IsFractionRing.injective D (FractionRing D)
  have hji : Function.Injective j.appTop := by
    intro x y h
    apply he.1
    apply hε
    exact (DFunLike.congr_fun hcomm x).symm.trans
      ((congrArg d h).trans (DFunLike.congr_fun hcomm y))
  have hi : IsIso (j.normalizationDiagramMap.app (op ⊤)) := by
    letI := j.appTop.hom.toAlgebra
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (algebraMap Γ(Spec A, ⊤)
      (integralClosure Γ(Spec A, ⊤) Γ(Spec K, ⊤)))
    constructor
    · intro x y h
      exact hji (congrArg Subtype.val h)
    · intro x
      have hx : j.appTop.hom.IsIntegralElem x.val := x.property
      have hd := hx.map d.hom
      rw [hcomm] at hd
      have hd' : IsIntegral D (d x.val) := hd.of_comp
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hd'
      obtain ⟨z, hz⟩ := he.2 y
      refine ⟨z, Subtype.ext (hdinj ?_)⟩
      change d (j.appTop z) = d x.val
      refine (DFunLike.congr_fun hcomm z).trans ?_
      change a (e z) = d x.val
      rw [hz]
      exact hy
  let T : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  haveI : IsOpenImmersion (j.normalizationOpenCover.f T) := j.normalizationOpenCover.map_prop T
  have hf : IsIso (j.normalizationOpenCover.f T) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [← j.fromNormalization_preimage T]
    rfl
  have hc : IsIso (j.normalizationOpenCover.f T ≫ j.fromNormalization) := by
    rw [j.ι_fromNormalization T]
    change IsIso (Spec.map (j.normalizationDiagramMap.app (op ⊤)) ≫ T.property.fromSpec)
    have : IsIso T.property.fromSpec := by
      rw [show T.property.fromSpec = (isAffineOpen_top (Spec A)).fromSpec from rfl,
        IsAffineOpen.fromSpec_top]
      infer_instance
    infer_instance
  exact IsIso.of_isIso_fac_left (f := j.normalizationOpenCover.f T) rfl

private lemma fromNormalization_iso_of_dominant {V W U : Scheme.{0}}
    (g : W ⟶ U) (r : V ⟶ W) [QuasiCompact g] [QuasiSeparated g]
    [QuasiCompact (r ≫ g)] [QuasiSeparated (r ≫ g)] [IsDominant r] [IsReduced W]
    [IsIso (r ≫ g).fromNormalization] : IsIso g.fromNormalization := by
  let j := r ≫ g
  let d := j.normalizationDesc (r ≫ g.toNormalization) g.fromNormalization (by simp [j])
  let s := inv j.fromNormalization ≫ d
  have h : s ≫ g.fromNormalization = 𝟙 U := by
    simp [s, d]
  have hdom : IsDominant (j.toNormalization ≫ d) := by
    simpa only [d, Scheme.Hom.toNormalization_normalizationDesc] using
      (inferInstance : IsDominant (r ≫ g.toNormalization))
  have hd : IsDominant d := IsDominant.of_comp j.toNormalization d
  have hs : IsDominant s := by infer_instance
  have hclosed : IsClosedImmersion (s ≫ g.fromNormalization) := by rw [h]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s g.fromNormalization
  have : Surjective s :=
    surjective_of_isDominant_of_isClosed_range s s.isClosedEmbedding.isClosed_range
  have : IsIso s := isIso_of_isClosedImmersion_of_surjective s
  exact IsIso.of_isIso_fac_left h

private lemma scheme_lift {A B : Scheme.{0}} {F : SchemePresheaf}
    {a : yoneda.obj A ⟶ F} {b : yoneda.obj B ⟶ F}
    (P : SchemeFiberProduct a b) {T : Scheme.{0}} (s : T ⟶ A) (t : T ⟶ B)
    (h : yoneda.map s ≫ a = yoneda.map t ≫ b) :
    ∃ k : T ⟶ P.W, k ≫ P.left = s ∧ k ≫ P.right = t := by
  let l : yoneda.obj T ⟶ yoneda.obj P.W := P.isLimit.lift (PullbackCone.mk (yoneda.map s) (yoneda.map t) h)
  refine ⟨yoneda.preimage l, yoneda.map_injective ?_, yoneda.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage]
    exact P.isLimit.fac _ WalkingCospan.left
  · rw [Functor.map_comp, Functor.map_preimage]
    exact P.isLimit.fac _ WalkingCospan.right

private lemma scheme_hom_ext {A B : Scheme.{0}} {F : SchemePresheaf}
    {a : yoneda.obj A ⟶ F} {b : yoneda.obj B ⟶ F}
    (P : SchemeFiberProduct a b) {T : Scheme.{0}} {s t : T ⟶ P.W}
    (h₁ : s ≫ P.left = t ≫ P.left) (h₂ : s ≫ P.right = t ≫ P.right) : s = t := by
  apply yoneda.map_injective
  apply PullbackCone.IsLimit.hom_ext P.isLimit
  · change yoneda.map s ≫ yoneda.map P.left = yoneda.map t ≫ yoneda.map P.left
    rw [← Functor.map_comp, ← Functor.map_comp, h₁]
  · change yoneda.map s ≫ yoneda.map P.right = yoneda.map t ≫ yoneda.map P.right
    rw [← Functor.map_comp, ← Functor.map_comp, h₂]

set_option maxRecDepth 2048 in
private lemma etale_atlas_descent {X : Scheme.{0}} {S : Scheme.{0}} (Y : SmoothProperSpace S)
    (f : yoneda.obj X ⟶ Y.F) (P : SchemeFiberProduct Y.a f) [IsIso P.left] : IsIso f := by
  have liftAtlas (T : Scheme.{0}) (c : T ⟶ Y.U) :
      ∃ d : T ⟶ X, yoneda.map d ≫ f = yoneda.map c ≫ Y.a := by
    refine ⟨c ≫ inv P.left ≫ P.right, ?_⟩
    calc
      _ = yoneda.map (c ≫ inv P.left) ≫ (yoneda.map P.right ≫ f) := by
        rw [← Category.assoc c, Functor.map_comp, Category.assoc]
      _ = yoneda.map c ≫ Y.a := by
        rw [← P.comm, ← Category.assoc, ← Functor.map_comp, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
  have uniqueAtlas (T : Scheme.{0}) (c : T ⟶ Y.U) {d₁ d₂ : T ⟶ X}
      (hd₁ : yoneda.map c ≫ Y.a = yoneda.map d₁ ≫ f)
      (hd₂ : yoneda.map c ≫ Y.a = yoneda.map d₂ ≫ f) : d₁ = d₂ := by
    obtain ⟨l₁, h₁, rfl⟩ := scheme_lift P c d₁ hd₁
    obtain ⟨l₂, h₂, rfl⟩ := scheme_lift P c d₂ hd₂
    rw [(cancel_mono P.left).mp (h₁.trans h₂.symm)]
  have injective (T : Scheme.{0}) :
      Function.Injective (fun d : T ⟶ X ↦ yoneda.map d ≫ f) := by
    intro d₁ d₂ h
    change yoneda.map d₁ ≫ f = yoneda.map d₂ ≫ f at h
    obtain ⟨Q, hQ, hs⟩ := Y.atlas T (yoneda.map d₁ ≫ f)
    have : Epi Q.right := inferInstance
    apply (cancel_epi Q.right).mp
    apply uniqueAtlas Q.W Q.left
    · simpa only [Functor.map_comp, Category.assoc] using Q.comm
    · rw [Functor.map_comp, Category.assoc, ← h]
      exact Q.comm
  suffices H : ∀ T : Scheme.{0}, Function.Bijective (fun d : T ⟶ X ↦ yoneda.map d ≫ f) by
    haveI hApp (T : Scheme.{0}ᵒᵖ) : IsIso (f.app T) := by
      obtain ⟨T⟩ := T
      apply (CategoryTheory.isIso_iff_bijective _).mpr
      have hcomp (d : T ⟶ X) :
          yonedaEquiv (yoneda.map d ≫ f) = f.app (op T) d := by
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      have he : (fun d : T ⟶ X ↦ yonedaEquiv (yoneda.map d ≫ f)) =
          (fun d : T ⟶ X ↦ f.app (op T) d) := funext hcomp
      have hb := Equiv.bijective yonedaEquiv |>.comp (H T)
      change Function.Bijective (fun d : T ⟶ X ↦ yonedaEquiv (yoneda.map d ≫ f)) at hb
      rw [he] at hb
      exact hb
    exact NatIso.isIso_of_isIso_app f
  intro T
  refine ⟨injective T, ?_⟩
  intro b
  obtain ⟨Q, hQ, hs⟩ := Y.atlas T b
  obtain ⟨d, hd⟩ := liftAtlas Q.W Q.left
  have hd' : yoneda.map d ≫ f = yoneda.map Q.right ≫ b := hd.trans Q.comm
  have hsheafX : Presieve.IsSheafFor (yoneda.obj X) (Presieve.singleton Q.right) :=
    Presieve.IsSheafFor.singleton_of_isRepresentable_of_effectiveEpi _ _
  obtain ⟨e, he, -⟩ := (Presieve.isSheafFor_singleton.mp hsheafX) d (by
    intro Z p₁ p₂ he
    apply injective Z
    change yoneda.map (p₁ ≫ d) ≫ f = yoneda.map (p₂ ≫ d) ≫ f
    calc
      yoneda.map (p₁ ≫ d) ≫ f = yoneda.map (p₁ ≫ Q.right) ≫ b := by
        rw [Functor.map_comp, Category.assoc, hd', Functor.map_comp, Category.assoc]
      _ = yoneda.map (p₂ ≫ Q.right) ≫ b := by
        change p₁ ≫ Q.right = p₂ ≫ Q.right at he
        rw [he]
      _ = yoneda.map (p₂ ≫ d) ≫ f := by
        symm
        rw [Functor.map_comp, Category.assoc, hd', Functor.map_comp, Category.assoc])
  refine ⟨e, yonedaEquiv.injective ?_⟩
  have hmem : Presieve.singleton Q.right ∈ Scheme.etalePrecoverage T :=
    (Scheme.singleton_mem_precoverage_iff @Etale Q.right).mpr ⟨hs.1, hQ⟩
  have hsheafY := Y.sheaf.isSheafFor _ (Precoverage.generate_mem_toGrothendieck hmem)
  apply (Presieve.isSeparatedFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate _).mpr hsheafY).isSeparatedFor)
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← Functor.map_comp_assoc]
  change Q.right ≫ e = d at he
  rw [he, hd']

private lemma constructible_locallyClosed {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    (hs : Topology.IsConstructible s) (x : Z) :
    ∃ A : Set Z, IsLocallyClosed A ∧ x ∈ A ∧ ∀ y ∈ A, y ∈ s ↔ x ∈ s := by
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU hU' =>
    by_cases hx : x ∈ U
    · exact ⟨U, hU.isLocallyClosed, hx, fun y hy ↦ iff_of_true hy hx⟩
    · exact ⟨Uᶜ, hU.isClosed_compl.isLocallyClosed, hx, fun y hy ↦ iff_of_false hy hx⟩
  | union s hs t ht ihs iht =>
    obtain ⟨A, hA, hxA, hAs⟩ := ihs
    obtain ⟨B, hB, hxB, hBt⟩ := iht
    exact ⟨A ∩ B, hA.inter hB, ⟨hxA, hxB⟩,
      fun y hy ↦ or_congr (hAs y hy.1) (hBt y hy.2)⟩
  | compl s hs ih =>
    obtain ⟨A, hA, hxA, hAs⟩ := ih
    exact ⟨A, hA, hxA, fun y hy ↦ not_congr (hAs y hy)⟩

private lemma surjective_of_closedPoints {W U : Scheme.{0}} (g : W ⟶ U)
    [LocallyOfFinitePresentation g] [QuasiCompact g] [JacobsonSpace U]
    (h : closedPoints U ⊆ Set.range g) : Surjective g := by
  have hc : Topology.IsLocallyConstructible (Set.range g) := by
    simpa only [Set.image_univ] using
      g.isLocallyConstructible_image Topology.IsLocallyConstructible.univ
  constructor
  intro x
  by_contra hx
  obtain ⟨V, hxV, hV, hs⟩ := hc x
  let z : V := ⟨x, mem_of_mem_nhds hxV⟩
  obtain ⟨A, hA, hz, hA'⟩ := constructible_locallyClosed hs z
  have hi := hV.isOpenEmbedding_subtypeVal
  have H : IsLocallyClosed (Subtype.val '' A) :=
    hA.image hi.isInducing hi.isOpen_range.isLocallyClosed
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := nonempty_inter_closedPoints (Z := Subtype.val '' A) (⟨x, z, hz, rfl⟩) H
  exact hx ((hA' y hy).mp (h hy'))

private lemma atlas_overBase {X : Scheme.{0}} (pX : X ⟶ ComplexSpectrum)
    (Y : SmoothProperSpace ComplexSpectrum) (f : yoneda.obj X ⟶ Y.F)
    (hf : f ≫ Y.p = yoneda.map pX) (P : SchemeFiberProduct Y.a f) :
    P.left ≫ Y.u = P.right ≫ pX := by
  apply yoneda.map_injective
  simpa only [Functor.map_comp, Category.assoc, Y.overBase, hf] using
    congrArg (fun d : yoneda.obj P.W ⟶ Y.F ↦ d ≫ Y.p) P.comm

private lemma points_imply_radicial {W U : Scheme.{0}} (g : W ⟶ U)
    (u : U ⟶ ComplexSpectrum) [LocallyOfFiniteType u] [LocallyOfFiniteType g]
    [CompactSpace W] [IsLocallyNoetherian U]
    (hi : ∀ (s t : ComplexSpectrum ⟶ W),
       s ≫ g ≫ u = 𝟙 _ → t ≫ g ≫ u = 𝟙 _ → s ≫ g = t ≫ g → s = t) :
    UniversallyInjective g := by
  let D := pullback g g
  let v : D ⟶ ComplexSpectrum := pullback.fst g g ≫ g ≫ u
  have : LocallyOfFiniteType v := inferInstance
  have : JacobsonSpace D := LocallyOfFiniteType.jacobsonSpace v
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian v
  have : LocallyOfFiniteType (pullback.diagonal g) := by
    exact locallyOfFiniteType_of_comp _ (pullback.fst g g)
  have : LocallyOfFinitePresentation (pullback.diagonal g) :=
    inferInstance
  have : QuasiCompact (pullback.diagonal g) := quasiCompact_of_compactSpace _
  apply (UniversallyInjective.iff_diagonal g).mpr
  apply surjective_of_closedPoints
  intro x hx
  let s := pointOfClosedPoint v x hx
  have hs : s ≫ v = 𝟙 _ := pointOfClosedPoint_comp v x hx
  have he : s ≫ pullback.fst g g = s ≫ pullback.snd g g := by
    apply hi
    · simpa only [Category.assoc] using hs
    · rw [Category.assoc, ← Category.assoc (pullback.snd g g), ← pullback.condition,
        Category.assoc (pullback.fst g g)]
      exact hs
    · simp only [Category.assoc, pullback.condition]
  have hd : s ≫ pullback.fst g g ≫ pullback.diagonal g = s := by
    apply pullback.hom_ext
    · simp
    · simpa using he
  refine ⟨(s ≫ pullback.fst g g) (IsLocalRing.closedPoint ℂ), ?_⟩
  change pullback.diagonal g ((s ≫ pullback.fst g g) (IsLocalRing.closedPoint ℂ)) = x
  change ((s ≫ pullback.fst g g) ≫ pullback.diagonal g) (IsLocalRing.closedPoint ℂ) = x
  rw [Category.assoc, hd]
  exact pointOfClosedPoint_apply v x hx _

private lemma atlas_relation {S : Scheme.{0}} (Y : SmoothProperSpace S) :
    ∃ Q : SchemeFiberProduct Y.a Y.a, Etale Q.left ∧ Etale Q.right ∧
      QuasiCompact Q.left ∧ QuasiCompact Q.right := by
  obtain ⟨R, i, hcomm, hi, ⟨hli⟩⟩ := Y.separated
  let Q : SchemeFiberProduct Y.a Y.a :=
    ⟨R, i ≫ pullback.fst Y.u Y.u, i ≫ pullback.snd Y.u Y.u, hcomm, hli⟩
  obtain ⟨A, ha, -⟩ := Y.atlas Y.U Y.a
  obtain ⟨l, hl, hr⟩ := scheme_lift A Q.left Q.right Q.comm
  obtain ⟨r, rl, rr⟩ := scheme_lift Q A.left A.right A.comm
  have h₁ : l ≫ r = 𝟙 _ := scheme_hom_ext Q (by simp [rl, hl]) (by simp [rr, hr])
  have h₂ : r ≫ l = 𝟙 _ := scheme_hom_ext A (by simp [hl, rl]) (by simp [hr, rr])
  have : IsIso l := ⟨r, h₁, h₂⟩
  obtain ⟨k, kl, kr⟩ := scheme_lift A Q.right Q.left Q.comm.symm
  obtain ⟨j, jl, jr⟩ := scheme_lift Q A.right A.left A.comm.symm
  have h₃ : k ≫ j = 𝟙 _ := scheme_hom_ext Q (by simp [jl, kr]) (by simp [jr, kl])
  have h₄ : j ≫ k = 𝟙 _ := scheme_hom_ext A (by simp [kl, jr]) (by simp [kr, jl])
  have : IsIso k := ⟨j, h₃, h₄⟩
  have := Y.quasiCompact
  exact ⟨Q, kr ▸ (inferInstance : Etale (k ≫ A.right)),
    hr ▸ (inferInstance : Etale (l ≫ A.right)),
    inferInstanceAs (QuasiCompact (i ≫ pullback.fst Y.u Y.u)),
    inferInstanceAs (QuasiCompact (i ≫ pullback.snd Y.u Y.u))⟩

set_option maxRecDepth 2048 in
private lemma relation_pair {X S : Scheme.{0}} {Y : SmoothProperSpace S}
    {f : yoneda.obj X ⟶ Y.F} (P : SchemeFiberProduct Y.a f)
    (Q : SchemeFiberProduct Y.a Y.a) :
    ∃ l : pullback P.right P.right ⟶ Q.W,
      l ≫ Q.right = pullback.snd P.right P.right ≫ P.left ∧
      IsPullback (pullback.fst P.right P.right) l P.left Q.left := by
  let a := pullback.fst P.right P.right
  let b := pullback.snd P.right P.right
  have h (T : Scheme.{0}) (s t : T ⟶ P.W) (hst : s ≫ P.right = t ≫ P.right) :
      yoneda.map (s ≫ P.left) ≫ Y.a = yoneda.map (t ≫ P.left) ≫ Y.a := by
    simp only [Functor.map_comp, Category.assoc, P.comm]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hst]
  obtain ⟨l, hl, hr⟩ := scheme_lift Q (a ≫ P.left) (b ≫ P.left)
    (h _ a b pullback.condition)
  refine ⟨l, hr, IsPullback.of_isLimit' ⟨hl.symm⟩ ?_⟩
  have he (s : PullbackCone P.left Q.left) : yoneda.map (s.snd ≫ Q.right) ≫ Y.a =
        yoneda.map (s.fst ≫ P.right) ≫ f := by
      calc
        _ = yoneda.map (s.snd ≫ Q.left) ≫ Y.a := by
          simp only [Functor.map_comp, Category.assoc, Q.comm]
        _ = _ := by
          rw [← s.condition]
          simp only [Functor.map_comp, Category.assoc, P.comm]
  choose t ht₁ ht₂ using fun s : PullbackCone P.left Q.left ↦
    scheme_lift P (s.snd ≫ Q.right) (s.fst ≫ P.right) (he s)
  refine PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.fst (t s) (ht₂ s).symm) ?_ ?_ ?_
  · intro s
    exact pullback.lift_fst _ _ _
  · intro s
    apply scheme_hom_ext Q
    · rw [Category.assoc, hl, ← Category.assoc, pullback.lift_fst]
      exact s.condition
    · rw [Category.assoc, hr, ← Category.assoc, pullback.lift_snd]
      exact ht₁ s
  · intro s m hm₁ hm₂
    apply pullback.hom_ext
    · exact hm₁.trans (pullback.lift_fst _ _ _).symm
    · rw [pullback.lift_snd]
      apply scheme_hom_ext P
      · change (m ≫ b) ≫ P.left = _
        rw [Category.assoc, ← hr, ← Category.assoc, hm₂]
        exact (ht₁ s).symm
      · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hm₁]
        exact (ht₂ s).symm

private lemma exists_generic_specializes {Z : Type*} [TopologicalSpace Z] [QuasiSober Z]
    (z : Z) : ∃ x ∈ genericPoints Z, x ⤳ z := by
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  let x := genericPoints.ofComponent C
  refine ⟨x, x.property, specializes_iff_mem_closure.mpr ?_⟩
  change z ∈ closure {(genericPoints.ofComponent C).val}
  have hxC : closure {(genericPoints.ofComponent C).val} = C.val :=
    genericPoints.isGenericPoint_ofComponent C
  rw [hxC]
  exact mem_irreducibleComponent

private lemma eq_of_generic_specializes {Z : Type*} [TopologicalSpace Z] [T0Space Z]
    {x y : Z} (hy : y ∈ genericPoints Z) (h : x ⤳ y) : x = y := by
  have hsub : closure {y} ⊆ closure {x} :=
    closure_minimal (Set.singleton_subset_iff.mpr h.mem_closure) isClosed_closure
  have he := hy.2 (isIrreducible_singleton.closure) hsub
  exact (h.antisymm (specializes_iff_mem_closure.mpr (he (subset_closure (by simp))))).eq

private lemma generic_of_isOpenMap {Z B : Type*} [TopologicalSpace Z] [NoetherianSpace Z]
    [TopologicalSpace B] [QuasiSober B] [T0Space B]
    {f : Z → B} (hc : Continuous f) (ho : IsOpenMap f)
    {z : Z} (hz : z ∈ genericPoints Z) : f z ∈ genericPoints B := by
  obtain ⟨A, hA, hAne, hAZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hz
  have hzA : z ∈ A := by
    obtain ⟨w, hw⟩ := hAne
    exact (specializes_iff_mem_closure.mpr (hAZ hw)).mem_open hA hw
  obtain ⟨b, hb, hbf⟩ := exists_generic_specializes (f z)
  obtain ⟨a, ha, rfl⟩ := hbf.mem_open (ho _ hA) ⟨z, hzA, rfl⟩
  have hfa : f a ⤳ f z := hbf
  have hfz : f z ⤳ f a := (specializes_iff_mem_closure.mpr (hAZ ha)).map hc
  simpa only [(hfz.antisymm hfa).eq] using hb

private lemma generic_of_etale_image {Z B : Scheme.{0}} (f : Z ⟶ B) [Etale f]
    {z : Z} (hz : f z ∈ genericPoints B) : z ∈ genericPoints Z := by
  obtain ⟨a, ha, h⟩ := exists_generic_specializes z
  have hfa : f a = f z := eq_of_generic_specializes hz (h.map f.continuous)
  let F : Set Z := f ⁻¹' {f z}
  have : LocallyQuasiFinite f := etale_locallyQuasiFinite f
  have hd : _root_.IsDiscrete F := f.isDiscrete_preimage_singleton (f z)
  haveI : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp hd
  let a' : F := ⟨a, hfa⟩
  let z' : F := ⟨z, rfl⟩
  have hs : a' ⤳ z' :=
    (Topology.IsEmbedding.subtypeVal (p := (· ∈ F))).isInducing.specializes_iff.mp h
  have hEq : a' = z' := specializes_iff_eq.mp hs
  have he : a = z := congrArg Subtype.val hEq
  exact he ▸ ha

private lemma smooth_reduced {Z : Scheme.{0}} (f : Z ⟶ ComplexSpectrum) [Smooth f] :
    IsReduced Z := by
  letI : Field Γ(ComplexSpectrum, ⊤) :=
    (isField_of_isIntegral_of_subsingleton ComplexSpectrum).toField
  letI (x : Z) : _root_.IsReduced (Z.presheaf.stalk x) := by
    obtain ⟨V, hx, hV, n, e, he⟩ := smooth_chart f x
    haveI : GeometricallyReduced e := etale_geometricallyReduced e
    haveI : IsReduced V.toScheme :=
      GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian e
    let y : V.toScheme := ⟨x, hx⟩
    exact isReduced_of_injective (V.ι.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap y)).1
  exact isReduced_of_isReduced_stalk Z

set_option maxRecDepth 2048 in
private lemma iso_over_etale_chart {D : Type} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [IsNoetherianRing D] {W U : Scheme.{0}}
    (u : U ⟶ ComplexSpectrum) (e : U ⟶ Spec (CommRingCat.of D)) [Etale e]
    [CompactSpace U] [IsReduced W] (g : W ⟶ U) [LocallyOfFiniteType g]
    [QuasiCompact g] [IsSeparated g] [Surjective g] [UniversallyInjective g]
    (hg : ∀ x ∈ genericPoints W, g x ∈ genericPoints U) : IsIso g := by
  -- Pull the chart back to the generic point of the polynomial base.
  let K := FractionRing D
  let a := CommRingCat.ofHom (algebraMap D K)
  let j := Spec.map a
  let v := pullback.snd j e
  let t := pullback.fst j e
  haveI : Etale t := by dsimp [t]; infer_instance
  haveI : IsReduced (pullback j e) := reduced_of_etale_field t
  haveI : LocallyQuasiFinite t := etale_locallyQuasiFinite t
  let z₀ : Spec (CommRingCat.of K) := ⟨⊥, Ideal.bot_prime⟩
  haveI : DiscreteTopology (pullback j e : Scheme.{0}) := by
    have h := t.isDiscrete_preimage_singleton z₀
    have h' : t ⁻¹' {z₀} = Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    exact isDiscrete_univ_iff.mp (h' ▸ h)
  obtain ⟨r, hr⟩ := lift_discrete g u v
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian e
  haveI : IsNoetherian U := ⟨⟩
  have hj : IsGenericPoint (j z₀) Set.univ := by
    change closure ({j z₀} : Set (PrimeSpectrum D)) = Set.univ
    have hz : (j z₀).asIdeal = ⊥ :=
      Ideal.comap_bot_of_injective _ (IsFractionRing.injective D K)
    refine (PrimeSpectrum.closure_singleton (j z₀)).trans ?_
    rw [hz, PrimeSpectrum.zeroLocus_bot]
  -- The lift covers all generic points, which makes its range dense.
  haveI : IsDominant r := by
    constructor
    apply dense_iff_closure_eq.mpr
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoints.closure (α := W)]
    apply closure_mono
    intro x hx
    have hge := generic_of_isOpenMap e.continuous e.isOpenMap (hg x hx)
    have heq : j z₀ = e (g x) := by
      rw [genericPoints_eq_singleton] at hge
      exact (hj.eq (genericPoint_spec _)).trans (Set.mem_singleton_iff.mp hge).symm
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback z₀ (g x) heq
    refine ⟨z, g.injective ?_⟩
    change (r ≫ g) z = g x
    rw [hr]
    exact hz
  haveI : IsIso j.fromNormalization := normalization_fraction_iso
  haveI : IsIso v.fromNormalization := by
    change IsIso (pullback.snd j e).fromNormalization
    rw [← j.normalizationPullback_snd e]
    infer_instance
  haveI : IsIso g.fromNormalization := by
    have comparison (m : pullback j e ⟶ U) (h : r ≫ g = m)
        [QuasiCompact m] [QuasiSeparated m] [IsIso m.fromNormalization] :
        IsIso g.fromNormalization := by
      subst m
      exact fromNormalization_iso_of_dominant g r
    exact comparison v hr
  -- Zariski Main identifies the remaining factor as an open immersion.
  haveI : IsOpenImmersion g := by
    rw [← g.toNormalization_fromNormalization]
    infer_instance
  exact (isIso_iff_isOpenImmersion_and_surjective g).mpr ⟨inferInstance, inferInstance⟩

set_option maxRecDepth 2048 in
private lemma scheme_crux {W U : Scheme.{0}} (w : W ⟶ ComplexSpectrum)
    (u : U ⟶ ComplexSpectrum) (g : W ⟶ U) (h : g ≫ u = w)
    [Smooth w] [Smooth u] [QuasiCompact g] [IsSeparated g]
    [Surjective g] [UniversallyInjective g]
    (hg : ∀ x ∈ genericPoints W, g x ∈ genericPoints U) : IsIso g := by
  letI : Field Γ(ComplexSpectrum, ⊤) :=
    (isField_of_isIntegral_of_subsingleton ComplexSpectrum).toField
  haveI : LocallyOfFiniteType (g ≫ u) := h.symm ▸ (inferInstance : LocallyOfFiniteType w)
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g u
  haveI : IsReduced W := smooth_reduced w
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  obtain ⟨V, hx, hV, n, e, he⟩ := smooth_chart u x
  refine ⟨V, hx, ?_⟩
  change IsIso (g ∣_ V)
  haveI : IsAffine V.toScheme := hV
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian w
  haveI : IsLocallyNoetherian (g ⁻¹ᵁ V).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (g ⁻¹ᵁ V).ι
  haveI : CompactSpace (g ⁻¹ᵁ V).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (g ∣_ V)
  haveI : IsNoetherian (g ⁻¹ᵁ V).toScheme := ⟨⟩
  haveI : Surjective (g ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict g V).flip inferInstance
  haveI : UniversallyInjective (g ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict g V).flip inferInstance
  apply iso_over_etale_chart (V.ι ≫ u) e (g ∣_ V)
  intro y hy
  have hgen := generic_of_isOpenMap (g ⁻¹ᵁ V).ι.continuous
    (g ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap hy
  apply generic_of_etale_image V.ι
  change ((g ∣_ V) ≫ V.ι) y ∈ genericPoints U
  rw [morphismRestrict_ι, Scheme.Hom.comp_apply]
  exact hg _ hgen

private lemma compact_of_open_surj_qc_relation {W X : Scheme.{0}} (r : W ⟶ X)
    [CompactSpace X] [Surjective r] [QuasiCompact (pullback.fst r r)]
    (ho : IsOpenMap r) : CompactSpace W := by
  classical
  let V (i : W.affineCover.I₀) : Set W := Set.range (W.affineCover.f i)
  have hVo (i) : IsOpen (V i) := (W.affineCover.f i).isOpenEmbedding.isOpen_range
  have hVc (i) : IsCompact (V i) := isCompact_range (W.affineCover.f i).continuous
  have hU : (Set.univ : Set X) ⊆ ⋃ i, r '' V i := by
    intro x _
    obtain ⟨w, rfl⟩ := Surjective.surj (f := r) x
    obtain ⟨z, hz⟩ := W.affineCover.covers w
    exact Set.mem_iUnion.mpr ⟨W.affineCover.idx w, w, ⟨z, hz⟩, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ r '' V i)
    (fun i ↦ ho _ (hVo i)) hU
  let A (i : W.affineCover.I₀) :=
    pullback.snd r r '' (pullback.fst r r ⁻¹' V i)
  have hAc (i) : IsCompact (A i) :=
    (QuasiCompact.isCompact_preimage (f := pullback.fst r r) _ (hVo i) (hVc i)).image
      (pullback.snd r r).continuous
  have hW : (Set.univ : Set W) = ⋃ i ∈ s, A i := by
    refine Set.Subset.antisymm ?_ (Set.subset_univ _)
    intro w _
    obtain ⟨i, hi, v, hv, hvr⟩ :=
      Set.mem_iUnion₂.mp (hs (Set.mem_univ (r w)))
    obtain ⟨z, hzl, hzr⟩ := Scheme.Pullback.exists_preimage_pullback v w hvr
    exact Set.mem_iUnion₂.mpr ⟨i, hi, z, by simpa only [Set.mem_preimage, hzl], hzr⟩
  exact ⟨hW ▸ (s.finite_toSet.isCompact_biUnion fun i _ ↦ hAc i)⟩

set_option maxRecDepth 2048 in
private lemma atlas_point_surj {X : Scheme.{0}} (pX : X ⟶ ComplexSpectrum)
    (Y : SmoothProperSpace ComplexSpectrum) (f : yoneda.obj X ⟶ Y.F)
    (hf : f ≫ Y.p = yoneda.map pX) (P : SchemeFiberProduct Y.a f)
    (hb : Function.Surjective (mapSectionsOver f hf)) :
    ∀ c : ComplexSpectrum ⟶ Y.U, c ≫ Y.u = 𝟙 _ →
      ∃ d : ComplexSpectrum ⟶ P.W, d ≫ P.left = c := by
  intro c hc
  let c' : SectionsOver Y.p :=
    ⟨yoneda.map c ≫ Y.a, by
      rw [Category.assoc, Y.overBase, ← Functor.map_comp, hc]
      exact yoneda.map_id _⟩
  obtain ⟨d', hd'⟩ := hb c'
  let d : ComplexSpectrum ⟶ X := yoneda.preimage d'.val
  have hd : yoneda.map d = d'.val := Functor.map_preimage yoneda _
  have he : yoneda.map c ≫ Y.a = yoneda.map d ≫ f := by
    rw [hd]
    exact (congrArg Subtype.val hd').symm
  obtain ⟨k, hk, -⟩ := scheme_lift P c d he
  exact ⟨k, hk⟩

set_option maxRecDepth 2048 in
private lemma atlas_point_inj {X : Scheme.{0}} (pX : X ⟶ ComplexSpectrum)
    (Y : SmoothProperSpace ComplexSpectrum) (f : yoneda.obj X ⟶ Y.F)
    (hf : f ≫ Y.p = yoneda.map pX) (P : SchemeFiberProduct Y.a f)
    (hb : Function.Injective (mapSectionsOver f hf))
    (s t : ComplexSpectrum ⟶ P.W)
    (hs : s ≫ P.left ≫ Y.u = 𝟙 _) (ht : t ≫ P.left ≫ Y.u = 𝟙 _)
    (h : s ≫ P.left = t ≫ P.left) : s = t := by
  have hbase := atlas_overBase pX Y f hf P
  have mk (x : ComplexSpectrum ⟶ P.W) (hx : x ≫ P.left ≫ Y.u = 𝟙 _) :
      yoneda.map (x ≫ P.right) ≫ yoneda.map pX = 𝟙 _ := by
    rw [← Functor.map_comp, Category.assoc, ← hbase, hx]
    exact yoneda.map_id _
  let s' : SectionsOver (yoneda.map pX) := ⟨_, mk s hs⟩
  let t' : SectionsOver (yoneda.map pX) := ⟨_, mk t ht⟩
  have H : s' = t' := by
    apply hb
    apply Subtype.ext
    change yoneda.map (s ≫ P.right) ≫ f = yoneda.map (t ≫ P.right) ≫ f
    calc
      _ = yoneda.map (s ≫ P.left) ≫ Y.a := by simp only [Functor.map_comp, Category.assoc, P.comm]
      _ = yoneda.map (t ≫ P.left) ≫ Y.a := by rw [h]
      _ = _ := by simp only [Functor.map_comp, Category.assoc, P.comm]
  exact scheme_hom_ext P h (yoneda.map_injective (congrArg Subtype.val H))

set_option maxRecDepth 2048 in
theorem OMA.solution : type_of% @OMA.S_mo_394045.main := by
  intro X pX hi hs hq hsm Y f hf hb
  obtain ⟨P, he, hsurj⟩ := Y.atlas X f
  have := Y.smooth
  have := Y.quasiCompact
  let w := P.right ≫ pX
  have hw : P.left ≫ Y.u = w := atlas_overBase pX Y f hf P
  have : Smooth w := inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pX
  have : IsLocallyNoetherian Y.U := LocallyOfFiniteType.isLocallyNoetherian Y.u
  have : IsLocallyNoetherian P.W := LocallyOfFiniteType.isLocallyNoetherian w
  have : LocallyOfFiniteType (P.left ≫ Y.u) := hw.symm ▸ (inferInstance : LocallyOfFiniteType w)
  have : LocallyOfFiniteType P.left := locallyOfFiniteType_of_comp P.left Y.u
  obtain ⟨Q, hQ₁, hQ₂, hqc₁, hqc₂⟩ := atlas_relation Y
  obtain ⟨l, hl, hpb⟩ := relation_pair P Q
  have : QuasiCompact (pullback.fst P.right P.right) :=
    MorphismProperty.of_isPullback hpb.flip inferInstance
  have : CompactSpace P.W := compact_of_open_surj_qc_relation P.right P.right.isOpenMap
  have : IsNoetherian P.W := ⟨⟩
  have : QuasiCompact P.left := inferInstance
  have : JacobsonSpace Y.U := LocallyOfFiniteType.jacobsonSpace Y.u
  have hsur : Surjective P.left := by
    apply surjective_of_closedPoints
    intro x hx
    let c := pointOfClosedPoint Y.u x hx
    obtain ⟨d, hd⟩ := atlas_point_surj pX Y f hf P hb.2 c (pointOfClosedPoint_comp _ _ _)
    refine ⟨d (IsLocalRing.closedPoint ℂ), ?_⟩
    change (d ≫ P.left) (IsLocalRing.closedPoint ℂ) = x
    rw [hd]
    exact pointOfClosedPoint_apply _ _ _ _
  have hr : UniversallyInjective P.left :=
    points_imply_radicial P.left Y.u (atlas_point_inj pX Y f hf P hb.1)
  have : IsSeparated P.left := isSeparated_of_injective P.left P.left.injective
  have : CompactSpace Y.U := QuasiCompact.compactSpace_of_compactSpace Y.u
  have : CompactSpace Q.W := QuasiCompact.compactSpace_of_compactSpace Q.right
  have : IsLocallyNoetherian Q.W := LocallyOfFiniteType.isLocallyNoetherian Q.right
  have : IsNoetherian Q.W := ⟨⟩
  have : Nonempty P.W := hsurj.surj.nonempty
  have : Nonempty Y.U := ⟨P.left (Nonempty.some inferInstance)⟩
  obtain ⟨u0, hu0, -⟩ := exists_generic_specializes (Nonempty.some (α := Y.U) inferInstance)
  obtain ⟨w0, hw0⟩ := hsur.surj u0
  obtain ⟨v, hv, hvw⟩ := exists_generic_specializes w0
  have huv : P.left v ∈ genericPoints Y.U := by
    have e := eq_of_generic_specializes hu0 (hw0 ▸ hvw.map P.left.continuous)
    exact e.symm ▸ hu0
  -- Both atlas relation projections preserve generic points along these fibers.
  have hg (x : P.W) (hx : x ∈ genericPoints P.W) : P.left x ∈ genericPoints Y.U := by
    have hgen (t : P.W) (ht : t ∈ genericPoints P.W) : P.right t = genericPoint X := by
      have h := generic_of_isOpenMap P.right.continuous P.right.isOpenMap ht
      rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at h
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback v x
      ((hgen v hv).trans (hgen x hx).symm)
    have hl₁ : Q.left (l z) = P.left v := by
      change (l ≫ Q.left) z = _
      rw [← hpb.w]
      exact congrArg P.left hz₁
    have hl₂ : Q.right (l z) = P.left x := by
      change (l ≫ Q.right) z = _
      rw [hl]
      exact congrArg P.left hz₂
    have hg₁ := generic_of_etale_image Q.left (hl₁.symm ▸ huv)
    rw [← hl₂]
    exact generic_of_isOpenMap Q.right.continuous Q.right.isOpenMap hg₁
  have : IsIso P.left := scheme_crux w Y.u P.left hw hg
  exact etale_atlas_descent Y f P
