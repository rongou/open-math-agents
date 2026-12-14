import OMAStatements.S_mo_321517
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-
Crux. For every field k, every n : ℕ, every pair of schemes Y and X, every
proper map s : X ⟶ Spec (.of k), every closed immersion i : X ⟶ ProjectiveSpace k n,
and every pair p q : Y ⟶ X with hbase : p ≫ s = q ≫ s and with
pullback.lift p q hbase a closed immersion, assume the following equality of degrees.
For every integral scheme C and every closed immersion c : C ⟶ Y with
topologicalKrullDim C = 1, there exists d : ℕ such that
HasHyperplaneDegree (c ≫ p ≫ s) (c ≫ p ≫ i) d and
HasHyperplaneDegree (c ≫ p ≫ s) (c ≫ q ≫ i) d.
Then for every x : X with IsClosed {x}, the set {y : Y | p y = x} is finite.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_321517
open scoped nonZeroDivisors TensorProduct
open Algebra.TensorProduct TopologicalSpace Topology MorphismProperty

universe u

noncomputable section

private lemma projective_proper (k : Type u) [Field k] (n : ℕ) :
    IsProper (projectiveBase k n) := by
  let A := MvPolynomial (Fin (n + 1)) k
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let φ : k →+* 𝒜 0 := MvPolynomial.C.codRestrict
    (SetLike.GradeZero.subsemiring 𝒜) (MvPolynomial.isHomogeneous_C (Fin (n + 1)))
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b h
      exact MvPolynomial.C_injective (Fin (n + 1)) k (congrArg Subtype.val h)
    · intro a
      have ha := a.property
      change a.val ∈ 𝒜 0 at ha
      have hz : 𝒜 0 = (1 : Submodule k A) := MvPolynomial.homogeneousSubmodule_zero _
      have ha' : (a.val : A) ∈ (1 : Submodule k A) := hz ▸ ha
      obtain ⟨b, hb⟩ := Submodule.mem_one.mp ha'
      exact ⟨b, Subtype.ext (show MvPolynomial.C b = a.val from hb)⟩
  let g : 𝒜 0 →+* A := (SetLike.GradeZero.subsemiring 𝒜).subtype
  have hg : g.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := φ)
    (by change (algebraMap k A).FiniteType; rw [RingHom.finiteType_algebraMap]; infer_instance)
  letI : Algebra.FiniteType (𝒜 0) A := hg
  letI : IsIso (CommRingCat.ofHom φ) := (ConcreteCategory.isIso_iff_bijective _).mpr hφ
  change IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom φ))
  infer_instance

private lemma section_range {k : Type u} [Field k] {n : ℕ} {C : Scheme.{u}}
    (f : C ⟶ ProjectiveSpace k n) (j : Fin (n + 1)) :
    Set.range (pullback.fst f (coordinateHyperplane j).subschemeι : _ ⟶ C) =
      f ⁻¹' (coordinateChart (k := k) j : Set (ProjectiveSpace k n))ᶜ := by
  rw [Scheme.Pullback.range_fst, Scheme.IdealSheafData.range_subschemeι]
  simp [coordinateHyperplane]

private lemma degree_of_constant {k : Type u} [Field k] {n : ℕ} {C : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) (f : C ⟶ ProjectiveSpace k n) (y : ProjectiveSpace k n)
    (hf : ∀ x, f x = y) {d : ℕ} (hd : HasHyperplaneDegree s f d) : d = 0 := by
  obtain ⟨j, ⟨x, hx⟩, h⟩ := hd
  let Z := pullback f (coordinateHyperplane j).subschemeι
  let z : Z ⟶ Spec (.of k) := pullback.fst f _ ≫ s
  letI : Algebra k Γ(Z, ⊤) :=
    (z.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  change FiniteDimensional k Γ(Z, ⊤) ∧ Module.finrank k Γ(Z, ⊤) = d at h
  have hy : y ∈ (coordinateChart (k := k) j : Set (ProjectiveSpace k n)) := hf x ▸ hx
  letI : IsEmpty Z := ⟨fun a => by
    have ha : pullback.fst f (coordinateHyperplane j).subschemeι a ∈
        Set.range (pullback.fst f (coordinateHyperplane j).subschemeι) := ⟨a, rfl⟩
    rw [section_range] at ha
    exact ha (by simpa only [hf] using hy)⟩
  exact h.2.symm.trans Module.finrank_zero_of_subsingleton

private lemma affine_of_degree_zero {k : Type u} [Field k] {n : ℕ} {C : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) (f : C ⟶ ProjectiveSpace k n) [IsFinite f]
    (hd : HasHyperplaneDegree s f 0) : IsAffine C := by
  obtain ⟨j, -, h⟩ := hd
  let Z := pullback f (coordinateHyperplane j).subschemeι
  let z : Z ⟶ Spec (.of k) := pullback.fst f _ ≫ s
  letI : Algebra k Γ(Z, ⊤) :=
    (z.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  change FiniteDimensional k Γ(Z, ⊤) ∧ Module.finrank k Γ(Z, ⊤) = 0 at h
  letI : FiniteDimensional k Γ(Z, ⊤) := h.1
  have hZ : IsEmpty Z := by
    by_contra! hn
    letI : Nonempty Z := hn
    haveI : Nonempty (⊤ : Z.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
    exact (not_nontrivial_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h.2))
      (inferInstance : Nontrivial Γ(Z, ⊤))
  have hf : Set.range f ⊆ coordinateChart (k := k) j := by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    have hx' : x ∈ f ⁻¹' (coordinateChart (k := k) j : Set (ProjectiveSpace k n))ᶜ := hx
    rw [← section_range] at hx'
    obtain ⟨a, _⟩ := hx'
    exact hZ.false a
  let U := coordinateChart (k := k) j
  let e : U.toScheme ≅ _ := Proj.basicOpenIsoSpec
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X k j) (by decide : 0 < 1)
  letI : IsAffine U.toScheme := isAffine_of_isAffineHom e.hom
  let f' := IsOpenImmersion.lift U.ι f (by simpa using hf)
  letI : IsAffineHom (f' ≫ U.ι) := by
    rw [IsOpenImmersion.lift_fac]
    infer_instance
  letI : IsAffineHom f' := IsAffineHom.of_comp f' U.ι
  exact isAffine_of_isAffineHom f'

private lemma dim_nonpos_of_proper_affine {k : Type u} [Field k] {C : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) [IsProper s] [IsAffine C] :
    topologicalKrullDim C ≤ 0 := by
  letI : IsFinite s := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  letI : IsLocallyArtinian C := IsLocallyArtinian.of_locallyQuasiFinite s
  exact topologicalKrullDim_zero_of_discreteTopology C

private lemma has_curve_closed_subset {T : Type u} [TopologicalSpace T] [NoetherianSpace T]
    [T0Space T] (F : Closeds T) (hF : ¬ (F : Set T).Finite) :
    ∃ S : Closeds T, S ≤ F ∧ IsIrreducible (S : Set T) ∧ topologicalKrullDim S = 1 := by
  classical
  let P : Set (Closeds T) :=
    {S | S ≤ F ∧ IsIrreducible (S : Set T) ∧ ¬ (S : Set T).Subsingleton}
  have hP : P.Nonempty := by
    obtain ⟨A, hA, hAc, hAi, hFA⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible F.isClosed
    by_contra hn
    apply hF
    rw [hFA]
    refine hA.sUnion fun B hB => ?_
    have hBF : B ⊆ (F : Set T) := hFA ▸ Set.subset_sUnion_of_mem hB
    have hBs : B.Subsingleton := by
      by_contra hs
      exact hn ⟨⟨B, hAc B hB⟩, hBF, hAi B hB, hs⟩
    exact hBs.finite
  obtain ⟨S, hS, hmin⟩ := wellFounded_lt.has_min P hP
  obtain ⟨hSF, hSi, hSn⟩ := hS
  refine ⟨S, hSF, hSi, ?_⟩
  letI : IrreducibleSpace S := Subtype.irreducibleSpace hSi
  letI : OrderTop (IrreducibleCloseds S) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ S, isClosed_univ⟩
      le_top := fun _ => Set.subset_univ _ }
  change Order.krullDim (IrreducibleCloseds S) = 1
  apply le_antisymm
  · rw [Order.krullDim_le_one_iff_forall_isMin]
    intro B hB
    let E : Closeds T := ⟨Subtype.val '' (B : Set S),
      S.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ B.isClosed⟩
    have hES : E ≤ S := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hES' : E < S := lt_of_le_of_ne hES fun he => hB (IrreducibleCloseds.ext (by
      apply Subtype.val_injective.image_injective
      change Subtype.val '' (B : Set S) = Subtype.val '' Set.univ
      simpa [E, Subtype.coe_image_univ] using congrArg (fun U : Closeds T => (U : Set T)) he))
    have hE : (E : Set T).Subsingleton := by
      by_contra he
      apply hmin E ⟨hES.trans hSF,
        B.isIrreducible.image _ continuous_subtype_val.continuousOn, he⟩ hES'
    have hBs : (B : Set S).Subsingleton := by
      intro a ha b hb
      exact Subtype.ext (hE ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    intro D hD
    intro x hx
    obtain ⟨y, hy⟩ := D.isIrreducible.nonempty
    exact hBs hx (hD hy) ▸ hy
  · rw [Order.one_le_krullDim_iff]
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hSn
    let a : S := ⟨x, hx⟩
    let b : S := ⟨y, hy⟩
    let A : IrreducibleCloseds S := ⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩
    let B : IrreducibleCloseds S := ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hAB : A ≠ B := by
      intro h
      have h' : closure ({a} : Set S) = closure {b} :=
        congrArg (fun U : IrreducibleCloseds S => (U : Set S)) h
      have ha : a ⤳ b := specializes_iff_mem_closure.mpr (h' ▸ subset_closure (Set.mem_singleton b))
      have hb : b ⤳ a := specializes_iff_mem_closure.mpr (h'.symm ▸ subset_closure (Set.mem_singleton a))
      exact hxy (congrArg Subtype.val (ha.antisymm hb).eq)
    by_cases ha : A = ⊤
    · exact ⟨B, ⊤, lt_top_iff_ne_top.mpr (ha ▸ Ne.symm hAB)⟩
    · exact ⟨A, ⊤, lt_top_iff_ne_top.mpr ha⟩

private lemma has_integral_curve (F : Scheme.{u}) [NoetherianSpace F] (hF : ¬ Finite F) :
    ∃ (C : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral C) (c : C ⟶ F),
      IsClosedImmersion c ∧ topologicalKrullDim C = 1 := by
  classical
  have h : ¬ (↑(⊤ : Closeds F) : Set F).Finite := by simpa [Set.infinite_univ_iff] using hF
  obtain ⟨S, -, hSi, hSd⟩ := has_curve_closed_subset (⊤ : Closeds F) h
  let I := Scheme.IdealSheafData.vanishingIdeal S
  letI : IrreducibleSpace I.subscheme := by
    change IrreducibleSpace I.support
    apply Subtype.irreducibleSpace
    simpa [I] using hSi
  letI : AlgebraicGeometry.IsReduced I.subscheme := by
    letI : ∀ U, AlgebraicGeometry.IsReduced (I.subschemeCover.openCover.X U) := fun U => by
      change AlgebraicGeometry.IsReduced (Spec (.of (Γ(F, U.1) ⧸ I.ideal U)))
      exact (affine_isReduced_iff _).mpr
        ((Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _))
    exact AlgebraicGeometry.IsReduced.of_openCover I.subscheme I.subschemeCover.openCover
  refine ⟨I.subscheme, isIntegral_of_irreducibleSpace_of_isReduced I.subscheme, I.subschemeι,
    inferInstance, ?_⟩
  change topologicalKrullDim I.support = 1
  have hs : I.support = S := SetLike.coe_injective (by simp [I])
  rwa [hs]

private lemma finite_of_closed_fibers {Y X : Scheme.{u}} (p : Y ⟶ X)
    [IsProper p] [JacobsonSpace X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → (p ⁻¹' {x}).Finite) : IsFinite p := by
  classical
  let U : {U : X.Opens // IsFinite (p ∣_ U)} → X.Opens := Subtype.val
  have hU : (⨆ v, U v) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    by_contra hx
    have hne : ((↑(⨆ v, U v) : Set X)ᶜ).Nonempty := ⟨x, hx⟩
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hne
      (⨆ v, U v).isOpen.isClosed_compl.isLocallyClosed
    obtain ⟨V, hzV, hV⟩ :=
      exists_isFinite_morphismRestrict_of_finite_preimage_singleton p z (h z hzc)
    exact hz ((le_iSup U ⟨V, hV⟩) hzV)
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite p).mpr
    ⟨inferInstance, LocallyQuasiFinite.of_finite_preimage_singleton p ?_⟩
  intro x
  have hx : x ∈ (⨆ v, U v) := by rw [hU]; trivial
  obtain ⟨V, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  letI : IsFinite (p ∣_ U V) := V.prop
  refine (((p ∣_ U V).finite_preimage_singleton ⟨x, hxV⟩).image Subtype.val).subset ?_
  intro y hy
  change p y = x at hy
  let y' : (p ⁻¹ᵁ U V : Y.Opens) := ⟨y, show p y ∈ U V from hy.symm ▸ hxV⟩
  refine ⟨y', ?_, rfl⟩
  change (p ∣_ U V) y' = ⟨x, hxV⟩
  apply Subtype.ext
  exact (morphismRestrict_base_coe p (U V) y').trans hy

private lemma graph_proper {Y X S : Scheme.{u}} (s : X ⟶ S) [IsProper s]
    (p q : Y ⟶ X) (hbase : p ≫ s = q ≫ s)
    [IsClosedImmersion (pullback.lift p q hbase)] : IsProper p := by
  rw [← pullback.lift_fst p q hbase]
  infer_instance

private lemma graph_fiber_finite {k : Type u} [Field k] {Y X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (p q : Y ⟶ X) (hbase : p ≫ s = q ≫ s)
    [IsClosedImmersion (pullback.lift p q hbase)] (x : X) (hx : IsClosed ({x} : Set X)) :
    IsFinite (p.fiberι x ≫ q) := by
  let r := X.fromSpecResidueField x
  letI : IsClosedImmersion r := isClosed_singleton_iff_isClosedImmersion.mp hx
  let base := r ≫ s
  letI : IsFinite base := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  let F := pullback base s
  let f : p.fiber x ⟶ F := pullback.lift (p.fiberToSpecResidueField x) (p.fiberι x ≫ q) (by
    simp only [base, Category.assoc, ← hbase]
    rw [← Category.assoc, ← p.fiber_fac x, Category.assoc])
  let g : F ⟶ pullback s s := pullback.lift (pullback.fst base s ≫ r) (pullback.snd base s)
    (by rw [Category.assoc, pullback.condition])
  have hg : g ≫ pullback.snd s s = pullback.snd base s := pullback.lift_snd _ _ _
  letI : IsSeparated (g ≫ pullback.snd s s) := hg ▸ inferInstance
  letI : IsSeparated g := IsSeparated.of_comp g (pullback.snd s s)
  have hfg : f ≫ g = p.fiberι x ≫ pullback.lift p q hbase := by
    apply pullback.hom_ext
    · rw [Category.assoc, show g ≫ pullback.fst s s = pullback.fst base s ≫ r from
        pullback.lift_fst _ _ _, ← Category.assoc, show f ≫ pullback.fst base s =
        p.fiberToSpecResidueField x from pullback.lift_fst _ _ _,
        Category.assoc, pullback.lift_fst]
      exact (p.fiber_fac x).symm
    · rw [Category.assoc, hg, Category.assoc, pullback.lift_snd]
      rw [pullback.lift_snd]
  letI : IsClosedImmersion (p.fiberι x) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst p r))
  letI : IsClosedImmersion (f ≫ g) := hfg ▸ inferInstance
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp f g
  have hf : f ≫ pullback.snd base s = p.fiberι x ≫ q := pullback.lift_snd _ _ _
  rw [← hf]
  infer_instance

private lemma closed_fiber_finite {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s]
    (i : X ⟶ ProjectiveSpace k n) [IsClosedImmersion i]
    (p q : Y ⟶ X) (hbase : p ≫ s = q ≫ s)
    [IsClosedImmersion (pullback.lift p q hbase)]
    (hfix : ∀ (C : Scheme.{u}) [AlgebraicGeometry.IsIntegral C] (c : C ⟶ Y),
      IsClosedImmersion c → topologicalKrullDim C = 1 →
      ∃ d, HasHyperplaneDegree (c ≫ p ≫ s) (c ≫ p ≫ i) d ∧
        HasHyperplaneDegree (c ≫ p ≫ s) (c ≫ q ≫ i) d)
    (x : X) (hx : IsClosed ({x} : Set X)) : (p ⁻¹' {x}).Finite := by
  letI : IsProper p := graph_proper s p q hbase
  let r := p.fiberToSpecResidueField x
  letI : IsProper r := inferInstanceAs (IsProper (pullback.snd p (X.fromSpecResidueField x)))
  letI : IsLocallyNoetherian (p.fiber x) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : CompactSpace (p.fiber x) := QuasiCompact.compactSpace_of_compactSpace r
  letI : AlgebraicGeometry.IsNoetherian (p.fiber x) := AlgebraicGeometry.IsNoetherian.mk
  by_contra h
  have h' : ¬ Finite (p.fiber x) := fun hf => by
    letI : Finite (p.fiber x) := hf
    letI : Finite ↥(p ⁻¹' {x}) := Finite.of_equiv _ (p.fiberHomeo x).toEquiv
    exact h (Set.toFinite _)
  obtain ⟨C, hC, c, hc, hdim⟩ := has_integral_curve (p.fiber x) h'
  letI : AlgebraicGeometry.IsIntegral C := hC
  letI : IsClosedImmersion c := hc
  letI : IsClosedImmersion (p.fiberι x) :=
    letI : IsClosedImmersion (X.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    inferInstanceAs (IsClosedImmersion (pullback.fst p (X.fromSpecResidueField x)))
  let a := c ≫ p.fiberι x
  have ha : ∀ t : C, (a ≫ p ≫ i) t = i x := by
    intro t
    have ht : p.fiberι x (c t) ∈ Set.range (p.fiberι x) := ⟨c t, rfl⟩
    rw [p.range_fiberι x] at ht
    change p (p.fiberι x (c t)) = x at ht
    simp only [a, Scheme.Hom.comp_apply, ht]
  obtain ⟨d, hd, hd'⟩ := hfix C a inferInstance hdim
  have hz : d = 0 := degree_of_constant (a ≫ p ≫ s) (a ≫ p ≫ i) (i x) ha hd
  letI : IsFinite (p.fiberι x ≫ q) := graph_fiber_finite s p q hbase x hx
  letI : IsFinite (a ≫ q ≫ i) := by
    change IsFinite ((c ≫ p.fiberι x) ≫ q ≫ i)
    rw [Category.assoc, ← Category.assoc (p.fiberι x) q i]
    infer_instance
  letI : IsAffine C := affine_of_degree_zero (a ≫ p ≫ s) (a ≫ q ≫ i) (hz ▸ hd')
  letI : IsProper (a ≫ p ≫ s) := inferInstance
  have hzdim := dim_nonpos_of_proper_affine (a ≫ p ≫ s)
  rw [hdim] at hzdim
  exact (not_le_of_gt zero_lt_one) hzdim

private lemma integrallyClosed_of_etale_domain (A B : Type u) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [IsIntegrallyClosed A] [Algebra.Etale A B] :
    IsIntegrallyClosed B := by
  let K := FractionRing A
  let T := B ⊗[A] K
  let M := Algebra.algebraMapSubmonoid B A⁰
  have hi : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hm : M ≤ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  letI : IsLocalization M T := IsLocalization.tensor K A⁰
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hm
  letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra.Etale K T := Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight A K B)
  letI : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  letI : Field T := (isField_of_isIntegral_of_isField' (Field.toIsField K)).toField
  letI : FaithfulSMul B T :=
    (faithfulSMul_iff_algebraMap_injective B T).mpr (IsLocalization.injective T hm)
  letI : IsFractionRing B T := IsFractionRing.of_field B T fun z => by
    obtain ⟨⟨b, a⟩, h⟩ := IsLocalization.surj M z
    exact ⟨b, a, (eq_div_iff (IsLocalization.map_units T a).ne_zero).mpr h⟩
  apply (isIntegrallyClosed_iff T).mpr
  intro z hz
  let F := TensorProduct.toIntegralClosure A B K
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := A) (S := B) (B := K)).surjective ⟨z, hz⟩
  have hF : ∀ x, ∃ b, algebraMap B T b = (F x : T) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b y =>
      obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp
        (inferInstance : IsIntegrallyClosed A) y.property
      refine ⟨a • b, ?_⟩
      change (a • b) ⊗ₜ[A] (1 : K) = b ⊗ₜ[A] (y : K)
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp [ha, hb]⟩
  obtain ⟨b, hb⟩ := hF t
  exact ⟨b, hb.trans (congrArg Subtype.val ht)⟩

private lemma integrallyClosed_of_smooth_domain (k R : Type u) [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.Smooth k R] : IsIntegrallyClosed R := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  letI : p.IsMaximal := hp
  obtain ⟨f, hf, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  letI := hAlg
  letI := hTower
  letI := hEtale
  have hf0 : f ≠ 0 := fun e => hf (e ▸ p.zero_mem)
  let L := Localization.Away f
  letI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hf0))
  letI : IsIntegrallyClosed L := integrallyClosed_of_etale_domain (MvPolynomial (Fin n) k) L
  have hm : Submonoid.powers f ≤ p.primeCompl := Submonoid.powers_le.mpr hf
  letI : Algebra L (Localization.AtPrime p) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L _ _ _ hm
  letI : IsScalarTower R L (Localization.AtPrime p) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L _ _ _ hm
  letI : IsLocalization (p.primeCompl.map (algebraMap R L)) (Localization.AtPrime p) :=
    IsLocalization.isLocalization_of_submonoid_le L _ _ _ hm
  exact isIntegrallyClosed_of_isLocalization (Localization.AtPrime p)
    (p.primeCompl.map (algebraMap R L)) (by
      rintro _ ⟨x, hx, rfl⟩
      have hinj : Function.Injective (algebraMap R L) :=
        IsLocalization.injective L (hm.trans p.primeCompl_le_nonZeroDivisors)
      exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (p.primeCompl_le_nonZeroDivisors hx))))

private lemma finite_birational_iso {k : Type u} [Field k] {Y X : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral X]
    (s : X ⟶ Spec (.of k)) [Smooth s] (p : Y ⟶ X) [AlgebraicGeometry.IsFinite p]
    (hp : BirationalMorphism p) : IsIso p := by
  obtain ⟨V, hV, hIso, -⟩ := hp
  letI : IsIso (p ∣_ V) := hIso
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme.{u}) (f := p)
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ⟨x, hxU⟩)
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hV.nonempty)
  have hη : genericPoint X ∈ U ⊓ V := ⟨hηU, hηV⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, hWUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hη (U ⊓ V).isOpen
  have hWU : W ≤ U := hWUV.trans inf_le_left
  have hWV : W ≤ V := hWUV.trans inf_le_right
  have hImage : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
    apply TopologicalSpace.Opens.ext
    change V.ι '' (V.ι ⁻¹' (W : Set X)) = W
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_eq_left.mpr hWV]
  letI : IsIso (p ∣_ W) :=
    ((MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
      (morphismRestrictRestrict p V (V.ι ⁻¹ᵁ W) ≪≫ morphismRestrictEq p hImage)).mp
      (inferInstance : IsIso ((p ∣_ V) ∣_ (V.ι ⁻¹ᵁ W)))
  letI : IsIso (p.app W) := (isIso_morphismRestrict_iff_isIso_app p hW).mp inferInstance
  letI : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
  letI : Nonempty (p ⁻¹ᵁ W : Y.Opens) := ⟨(inv (p ∣_ W)) ⟨genericPoint X, hηW⟩⟩
  let g : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(X, U) := s.appLE ⊤ U (by simp)
  let a := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g
  have hs : a.hom.Smooth := by
    have hs' : g.hom.Smooth := s.smooth_appLE (isAffineOpen_top _) hU (by simp)
    have hΓ : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.Smooth :=
      RingHom.Smooth.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)
    exact RingHom.Smooth.comp hΓ hs'
  letI : Algebra k Γ(X, U) := a.hom.toAlgebra
  letI : Algebra.Smooth k Γ(X, U) := hs
  letI : IsIntegrallyClosed Γ(X, U) := integrallyClosed_of_smooth_domain k Γ(X, U)
  letI : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  let j := homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ h => hWU h)
  let b : Γ(Y, p ⁻¹ᵁ U) ⟶ X.functionField :=
    Y.presheaf.map j.op ≫ inv (p.app W) ≫ X.germToFunctionField W
  have hb : p.app U ≫ b = X.germToFunctionField U := by
    have hnat : p.app U ≫ Y.presheaf.map j.op =
        X.presheaf.map (homOfLE hWU).op ≫ p.app W :=
      (p.naturality (homOfLE hWU).op).symm
    dsimp only [b]
    rw [← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id_assoc]
    exact X.presheaf.germ_res (homOfLE hWU) (genericPoint X) hηW
  have hbi : Function.Injective b := (X.germToFunctionField_injective W).comp
    ((ConcreteCategory.bijective_of_isIso (inv (p.app W))).injective.comp
      (map_injective_of_isIntegral Y j))
  refine ⟨U, hxU, (isIso_morphismRestrict_iff_isIso_app p hU).mpr ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro y z hyz
    apply X.germToFunctionField_injective U
    rw [← hb]
    change b (p.app U y) = b (p.app U z)
    rw [hyz]
  · intro y
    have hi := (p.isIntegral_app U hU y).map b.hom
    have hb' : b.hom.comp (p.app U).hom = algebraMap Γ(X, U) X.functionField :=
      congrArg CommRingCat.Hom.hom hb
    rw [hb'] at hi
    obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff X.functionField).mp
      (inferInstance : IsIntegrallyClosed Γ(X, U)) hi
    refine ⟨z, hbi ?_⟩
    change (p.app U ≫ b) z = b y
    rw [hb]
    exact hz

theorem OMA.solution : type_of% @OMA.S_mo_321517.main := by
  intro k _ _ X _ s _ _ n i _ hi Y _ p q hbase hp hq hgraph hfix
  letI : IsClosedImmersion (pullback.lift p q hbase) := hgraph
  letI : IsProper (projectiveBase k n) := projective_proper k n
  letI : IsProper s := by
    rw [← hi]
    infer_instance
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  have hsym : pullback.lift q p hbase.symm =
      pullback.lift p q hbase ≫ (pullbackSymmetry s s).hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
    · rw [pullback.lift_snd, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst]
  letI : IsClosedImmersion (pullback.lift q p hbase.symm) := by
    rw [hsym]
    infer_instance
  letI : IsProper p := graph_proper s p q hbase
  letI : IsProper q := graph_proper s q p hbase.symm
  letI : AlgebraicGeometry.IsFinite p := finite_of_closed_fibers p
    (closed_fiber_finite s i p q hbase hfix)
  letI : AlgebraicGeometry.IsFinite q := finite_of_closed_fibers q
    (closed_fiber_finite s i q p hbase.symm (fun C _ c hc hC => by
      obtain ⟨d, hd, hd'⟩ := hfix C c hc hC
      rw [← hbase]
      exact ⟨d, hd', hd⟩))
  letI : IsIso p := finite_birational_iso s p hp
  letI : IsIso q := finite_birational_iso s q hq
  let e := (asIso p).symm ≪≫ asIso q
  have he : p ≫ e.hom = q := by simp [e]
  refine ⟨e, ?_, he⟩
  rw [← cancel_epi p, ← Category.assoc, he, hbase]
