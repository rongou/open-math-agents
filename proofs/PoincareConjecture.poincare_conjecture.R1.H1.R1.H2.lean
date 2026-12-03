import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1
import Mathlib

/-!
Integral sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and applies the sphere recurrence in all positive degrees.
-/

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev zq110 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev zq100 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    zq110

abbrev zq114 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  zq100.obj (TopCat.of X)

abbrev zq112 (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (zq114 X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zq97 (A : Set X) : zq114 A ⟶ zq114 X :=
  zq100.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem zq71 (A : Set X) : Mono (zq97 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (zq100.map i)
  infer_instance

abbrev zq98 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zq97 A)

abbrev zq92 (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (zq98 A).homology n

abbrev zq80 (A : Set X) :
    zq114 X ⟶ zq98 A :=
  cokernel.π (zq97 A)

abbrev zq74 (A : Set X) (n : Nat) :
    zq112 X n ⟶ zq92 A n :=
  HomologicalComplex.homologyMap (zq80 A) n

def zq107 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : zq98 A ⟶ zq98 B :=
  cokernel.map (zq97 A) (zq97 B)
    (zq100.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (zq100.map (TopCat.ofHom f)) (by
      simp only [zq97, ← Functor.map_comp]
      rfl)

theorem zq54 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (zq80 A ) ( zq107 f hf)) =
      (CategoryStruct.comp (zq100.map (TopCat.ofHom f) ) ( zq80 B)) :=
  cokernel.π_desc _ _ _

abbrev zq104 (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (zq97 A)

theorem zq42 (A : Set X) :
    (zq104 A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (zq97 A)
  mono_f := zq71 A

theorem zq17
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (zq112 X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (zq112 (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n zq110 (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor zq110 n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (zq100.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (zq100.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (zq100.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology
end 

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev zq113 (n : Nat) := stdSimplex Real (Fin (n + 1))

def zq108 (n : Nat) (i : Fin (n + 2)) :
    C(zq113 n, zq113 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zq86 {n : Nat} (s : C(zq113 n, X)) :
    zq110.{u} ⟶ (zq114 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def zq93 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (zq114 X).X n ≃ₗ[Int]
      (C(zq113 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan zq110 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem zq24 {n : Nat}
    (s : C(zq113 n, X)) (a : ULift.{u} Int) :
    zq93 X n (zq86 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan zq110 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan zq110 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (zq86 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (zq86 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem zq27 {n : Nat}
    (s : C(zq113 (n + 1), X)) :
    (CategoryStruct.comp (zq86 s ) ( (zq114 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        zq86 (s.comp (zq108 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex zq110).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (zq108 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := zq110) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (zq108 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem zq60 {n : Nat}
    (s : C(zq113 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (zq86 s ) (
      (zq100.map (TopCat.ofHom f)).f n)) =
        zq86 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zq110).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem zq67 (A : Set X) (n : Nat)
    (c : (zq114 X).X n) :
    c ∈ LinearMap.range ((zq97 A).f n).hom ↔
      ∀ s ∈ (zq93 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(zq113 n, A) → C(zq113 n, X) := fun s => v.comp s
  let i := (zq97 A).f n
  let EA := zq93 A n
  let EX := zq93 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(zq113 n, X) => k z) h
  have hgen (s : C(zq113 n, A)) :
      (CategoryStruct.comp (zq86 s ) ( i)) = zq86 (f s) :=
    zq60 s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = zq86 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (zq24 s a).symm
    have hg : i (zq86 s a) = zq86 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, zq24, Finsupp.mapDomain_single]
  have happ (a : (zq114 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(zq113 n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem zq19 (n : Nat)
    (c : (zq114 X).X n) :
    c = ∑ s ∈ (zq93 X n c).support,
      zq86 s (zq93 X n c s) := by
  apply (zq93 X n).injective
  simp only [map_sum]
  calc
    zq93 X n c =
        ∑ s ∈ (zq93 X n c).support,
          Finsupp.single s (zq93 X n c s) :=
      (Finsupp.sum_single (zq93 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (zq24 s _).symm

end Poincare.Topology
end 

end FzIntegralChainCoordinates

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def zq105 (U : I → Set X) {n : Nat}
    (s : C(zq113 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def zq106 (U : I → Set X) (n : Nat) :
    Submodule Int ((zq114 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(zq113 n, X) //
    zq105 U s} => zq86 s.val (ULift.up 1)))

def zq87 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : zq106 U i) :
      (zq114 X).d i j c.val ∈ zq106 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : zq106 U (j + 1) ≤
          (zq106 U j).comap ((zq114 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zq114 X).d (j + 1) j
          (zq86 s.val (ULift.up 1)) ∈ zq106 U j
        let ev : (zq110.{u} ⟶ (zq114 X).X j) →+
            (zq114 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (zq27 s.val)
        rw [map_sum] at he
        change (zq114 X).d (j + 1) j
          (zq86 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (zq106 U j).toAddSubgroup.zsmul_mem
        change zq86 (s.val.comp (zq108 j k))
          (ULift.up 1) ∈ zq106 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (zq108 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨zq108 j k z, rfl⟩
      exact hle c.property
    · rw [(zq114 X).shape i j hij]
      exact (zq106 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (zq106 U n) := (zq106 U n).module
    ModuleCat.of Int (zq106 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (zq106 U i) := (zq106 U i).module
    letI : Module Int (zq106 U j) := (zq106 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zq106 U j)
      (((zq114 X).d i j).hom.domRestrict (zq106 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zq114 X).d i j c.val = 0
    rw [(zq114 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zq114 X).d j k ((zq114 X).d i j c.val) = 0
    exact congrArg (fun f : (zq114 X).X i ⟶ (zq114 X).X k =>
      f c.val) ((zq114 X).d_comp_d i j k)

def zq72 (U : I → Set X) :
    zq87 U ⟶ zq114 X where
  f n := by
    letI : Module Int (zq106 U n) := (zq106 U n).module
    exact ModuleCat.ofHom (zq106 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem zq35 (U : I → Set X) :
    Mono (zq72 U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology
end 

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem zq63 (f : C(X, Y)) (n : Nat)
    (c : (zq114 X).X n) :
    zq93 Y n ((zq100.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (zq93 X n c) := by
  let EX := zq93 X n
  let EY := zq93 Y n
  let q := (zq100.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = zq86 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (zq24 s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (zq86 s a) = zq86 (f.comp s) a :=
      congrArg (fun k => k a) (zq60 s f)
    rw [hq, zq24, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem zq22 (U : I → Set X) {n : Nat}
    (s : C(zq113 n, X)) (hs : zq105 U s)
    (a : ULift.{u} Int) : zq86 s a ∈ zq106 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (zq106 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem zq48 (U : I → Set X) (n : Nat)
    (c : (zq114 X).X n)
    (hc : ∀ s ∈ (zq93 X n c).support, zq105 U s) :
    c ∈ zq106 U n := by
  rw [zq19 n c]
  apply Submodule.sum_mem
  intro s hs
  exact zq22 U s (hc s hs) _

theorem zq23 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : zq106 U n = ⊤ := by
  apply top_unique
  intro c _
  apply zq48 U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem zq6 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (zq72 U) := by
  have hdeg (n : Nat) : IsIso ((zq72 U).f n) := by
    let : Mono ((zq72 U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((zq72 U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [zq23 U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem zq13 (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((zq97 A).f n).hom ≤ zq106 U n := by
  rintro _ ⟨c, rfl⟩
  apply zq48
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := zq63 v n c
  change zq93 X n ((zq97 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem zq9 (A : Set X) {n : Nat}
    (s : C(zq113 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    zq86 s a ∈ LinearMap.range ((zq97 A).f n).hom := by
  classical
  apply (zq67 A n _).mpr
  rw [zq24]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem zq12 (A B : Set X) (n : Nat)
    (c : (zq114 B).X n) :
    (zq97 B).f n c ∈ LinearMap.range ((zq97 A).f n).hom ↔
      c ∈ LinearMap.range
        ((zq97 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(zq113 n, B) → C(zq113 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(zq113 n, X) => q z) h
  rw [zq67, zq67]
  have hcoord := zq63 v n c
  change zq93 X n ((zq97 B).f n c) =
    Finsupp.mapDomain g (zq93 B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (zq93 B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (zq93 B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem zq49 (A B : Set X) (n : Nat) :
    zq106 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((zq97 A).f n).hom ⊔
        LinearMap.range ((zq97 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (zq9 B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (zq9 A s.val hb _)
  · apply sup_le
    · exact zq13 _ A true (fun _ h => h) n
    · exact zq13 _ B false (fun _ h => h) n

end Poincare.Topology
end 

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


section
open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev zq101 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def zq94 (V : Type u) (k : Nat) :
    zq101 V (k + 1) →ₗ[Int] zq101 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def zq109 {V : Type u} (k : Nat) (b : V) :
    zq101 V k →ₗ[Int] zq101 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def zq111 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    zq101 V k →ₗ[Int] zq101 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem zq51 {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    zq94 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [zq94, Finsupp.lmapDomain_apply]

theorem zq77 {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    zq109 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [zq109, Finsupp.lmapDomain_apply]

theorem zq81 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    zq111 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [zq111, Finsupp.lmapDomain_apply]

theorem zq32 {V : Type u} (b : V)
    (c : zq101 V 0) :
    zq94 V 0 (zq109 0 b c) = c := by
  have h : (zq94 V 0).comp (zq109 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change zq94 V 0 (zq109 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [zq77, zq51, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem zq30 {V : Type u} (k : Nat) (b : V)
    (c : zq101 V (k + 1)) :
    zq94 V (k + 1) (zq109 (k + 1) b c) =
      c - zq109 k b (zq94 V k c) := by
  have h : (zq94 V (k + 1)).comp (zq109 (k + 1) b) =
      LinearMap.id - (zq109 k b).comp (zq94 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq94 V (k + 1)
        (zq109 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - zq109 k b
        (zq94 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [zq77, zq51,
      zq51, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, zq77,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem zq36 {V : Type u} (k : Nat)
    (c : zq101 V (k + 2)) :
    zq94 V k (zq94 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (zq94 V 0).comp (zq94 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zq94 V 0
          (zq94 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zq109 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zq77, Fin.cons_self_tail]
        rw [hv, zq30, map_sub,
          zq32, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq94 V (k + 1)).comp
          (zq94 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zq94 V (k + 1)
          (zq94 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zq109 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zq77, Fin.cons_self_tail]
        rw [hv, zq30, map_sub,
          zq30, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem zq70 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : zq101 V (k + 1)) :
    zq111 k f (zq94 V k c) =
      zq94 W k (zq111 (k + 1) f c) := by
  have h : (zq111 k f).comp (zq94 V k) =
      (zq94 W k).comp (zq111 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq111 k f (zq94 V k (Finsupp.single v a)) =
      zq94 W k (zq111 (k + 1) f (Finsupp.single v a))
    rw [zq51, map_sum, zq81,
      zq51]
    simp only [map_smul, zq81, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem zq95 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : zq101 V k) :
    zq111 (k + 1) f (zq109 k b c) =
      zq109 k (f b) (zq111 k f c) := by
  have h : (zq111 (k + 1) f).comp (zq109 k b) =
      (zq109 k (f b)).comp (zq111 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq111 (k + 1) f (zq109 k b (Finsupp.single v a)) =
      zq109 k (f b) (zq111 k f (Finsupp.single v a))
    rw [zq77, zq81,
      zq81, zq77]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology
end 

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


section
open scoped BigOperators

universe u v

namespace Poincare.Topology

def zq78 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zq101 V k →ₗ[Int] zq101 V k :=
  Nat.rec (motive := fun k => zq101 V k →ₗ[Int] zq101 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zq109 k (b k v)
          (S (zq94 V k (Finsupp.single v 1)))))) k

def zq103 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zq101 V k →ₗ[Int] zq101 V (k + 1) :=
  Nat.rec (motive := fun k =>
      zq101 V k →ₗ[Int] zq101 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zq109 (k + 1) (b k v)
          (Finsupp.single v 1 -
            zq78 b (k + 1) (Finsupp.single v 1) -
            T (zq94 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem zq45 :
    zq78 b 0 = LinearMap.id := rfl

theorem zq11 (k : Nat)
    (v : Fin (k + 1) → V) :
    zq78 b (k + 1) (Finsupp.single v 1) =
      zq109 k (b k v)
        (zq78 b k
          (zq94 V k (Finsupp.single v 1))) := by
  simp [zq78, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq83 : zq103 b 0 = 0 := rfl

theorem zq39 (k : Nat)
    (v : Fin (k + 1) → V) :
    zq103 b (k + 1) (Finsupp.single v 1) =
      zq109 (k + 1) (b k v)
        (Finsupp.single v 1 -
          zq78 b (k + 1) (Finsupp.single v 1) -
          zq103 b k
            (zq94 V k (Finsupp.single v 1))) := by
  simp [zq103, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq47
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zq78 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zq78 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [zq11, zq45]
  change zq109 0 (b 0 v)
    (zq94 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [zq51, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, zq77, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem zq90
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zq103 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zq103 b 1 (Finsupp.single v 1) = 0
  rw [zq39, zq47 b hb,
    zq83]
  simp

theorem zq21 (k : Nat)
    (c : zq101 V (k + 1)) :
    zq94 V k (zq78 b (k + 1) c) =
      zq78 b k (zq94 V k c) := by
  induction k with
  | zero =>
      have h : (zq94 V 0).comp (zq78 b 1) =
          (zq78 b 0).comp (zq94 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq94 V 0
          (zq78 b 1 (Finsupp.single v 1)) =
            zq78 b 0
              (zq94 V 0 (Finsupp.single v 1))
        rw [zq11, zq32]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq94 V (k + 1)).comp
          (zq78 b (k + 2)) =
          (zq78 b (k + 1)).comp
            (zq94 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq94 V (k + 1)
          (zq78 b (k + 2) (Finsupp.single v 1)) =
            zq78 b (k + 1)
              (zq94 V (k + 1) (Finsupp.single v 1))
        rw [zq11, zq30,
          ih, zq36, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem zq59 (k : Nat)
    (c : zq101 V (k + 1)) :
    zq94 V (k + 1) (zq103 b (k + 1) c) +
      zq103 b k (zq94 V k c) =
        c - zq78 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (zq94 V 1).comp (zq103 b 1) +
          (zq103 b 0).comp (zq94 V 0) =
          LinearMap.id - zq78 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq94 V 1
            (zq103 b 1 (Finsupp.single v 1)) +
          zq103 b 0 (zq94 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - zq78 b 1 (Finsupp.single v 1)
        rw [zq39, zq83]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : zq94 V 0
            (Finsupp.single v 1 - zq78 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, zq21, zq45]
          exact sub_self _
        rw [zq30, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq94 V (k + 2)).comp
          (zq103 b (k + 2)) +
          (zq103 b (k + 1)).comp (zq94 V (k + 1)) =
          LinearMap.id - zq78 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq94 V (k + 2)
            (zq103 b (k + 2) (Finsupp.single v 1)) +
          zq103 b (k + 1)
            (zq94 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - zq78 b (k + 2) (Finsupp.single v 1)
        have ht := ih (zq94 V (k + 1) (Finsupp.single v 1))
        rw [zq36, map_zero, add_zero] at ht
        have hz : zq94 V (k + 1)
            (Finsupp.single v 1 - zq78 b (k + 2) (Finsupp.single v 1) -
              zq103 b (k + 1)
                (zq94 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, zq21, ht, sub_self]
        rw [zq39, zq30,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem zq53 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zq101 V k) :
    zq111 k f (zq78 b k c) =
      zq78 bW k (zq111 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (zq111 (k + 1) f).comp (zq78 b (k + 1)) =
          (zq78 bW (k + 1)).comp (zq111 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq111 (k + 1) f
            (zq78 b (k + 1) (Finsupp.single v 1)) =
          zq78 bW (k + 1)
            (zq111 (k + 1) f (Finsupp.single v 1))
        rw [zq11, zq95, ih,
          zq70, zq81,
          zq11, hb]
      exact LinearMap.congr_fun h c

theorem zq89 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zq101 V k) :
    zq111 (k + 1) f (zq103 b k c) =
      zq103 bW k (zq111 k f c) := by
  induction k with
  | zero => simp only [zq83, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (zq111 (k + 2) f).comp (zq103 b (k + 1)) =
          (zq103 bW (k + 1)).comp (zq111 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq111 (k + 2) f
            (zq103 b (k + 1) (Finsupp.single v 1)) =
          zq103 bW (k + 1)
            (zq111 (k + 1) f (Finsupp.single v 1))
        rw [zq39, zq95,
          (zq111 (k + 1) f).map_sub,
          (zq111 (k + 1) f).map_sub,
          zq81, zq53 b bW f hb,
          ih, zq70, zq81,
          zq39, hb]
      exact LinearMap.congr_fun h c

theorem zq25 (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : zq101 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (zq78 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (zq94 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [zq51] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • zq109 k (b k v)
        (zq78 b k
          (zq94 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (zq78 b k
          (zq94 V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology
end 

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


section
open scoped BigOperators

namespace Poincare.Topology

def zq96 (n : Nat) : Fin (n + 1) → zq113 n :=
  fun i => stdSimplex.vertex (S := Real) i

def zq84 (d n : Nat)
    (v : Fin (n + 1) → zq113 d) : zq113 d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def zq102 {d n : Nat}
    (v : Fin (n + 1) → zq113 d) :
    C(zq113 n, zq113 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem zq62 (d n : Nat)
    (v : Fin (n + 1) → zq113 d) :
    (zq84 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem zq58 (d : Nat) (v : Fin 1 → zq113 d) :
    zq84 d 0 v = v 0 := by
  apply Subtype.ext
  simp [zq62]

theorem zq69 {d n : Nat}
    (v : Fin (n + 1) → zq113 d) (x : zq113 n) :
    (zq102 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem zq65 {d n : Nat}
    (v : Fin (n + 1) → zq113 d) (i : Fin (n + 1)) :
    zq102 v (zq96 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [zq102, zq96, stdSimplex.vertex,
    Pi.single_apply]

theorem zq55 (n : Nat) :
    zq102 (zq96 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [zq102, zq96, stdSimplex.vertex,
    Pi.single_apply]

theorem zq79 {d n k : Nat}
    (v : Fin (n + 1) → zq113 d)
    (w : Fin (k + 1) → zq113 n) :
    (zq102 v).comp (zq102 w) =
      zq102 (fun i => zq102 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zq69]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zq38 {d n k : Nat}
    (v : Fin (n + 1) → zq113 d)
    (w : Fin (k + 1) → zq113 n) :
    zq102 v (zq84 n k w) =
      zq84 d k (fun i => zq102 v (w i)) := by
  apply Subtype.ext
  simp only [zq69, zq62]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zq75 {d n : Nat}
    (v : Fin (n + 2) → zq113 d) (i : Fin (n + 2)) :
    (zq102 v).comp (zq108 n i) =
      zq102 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zq69]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem zq28 {d n : Nat}
    (v : Fin (n + 1) → zq113 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : zq113 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (zq84 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (zq84 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [zq62]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (zq84 d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (zq84 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (zq84 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem zq61 {d n : Nat}
    (v : Fin (n + 1) → zq113 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : zq113 n) : dist (zq102 v x)
      (zq102 v y) ≤ D := by
  have _ := hD
  have hmem (z : zq113 n) :
      (zq102 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [zq69]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem zq44 {d n : Nat}
    (v : Fin (n + 1) → zq113 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zq113 d)
    (hw : w ∈ (zq78 (zq84 d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [zq11] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → zq113 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => zq113 d)
            (zq84 d (n + 1) v) t)
        (zq78 (zq84 d) (n + 1)
          (zq94 (zq113 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [zq51, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (zq113 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → zq113 d)
          (hu : Set.range u ⊆ A) : zq84 d m u ∈ A := by
        change (zq84 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [zq62, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        zq25 (zq84 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (zq84 d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        zq28 v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem zq8 {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → zq113 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zq113 d)
    (hw : w ∈ (((zq78 (zq84 d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((zq78 (zq84 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • zq109 n
        (zq84 d n u)
        (zq78 (zq84 d) n
          (zq94 (zq113 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (zq78 (zq84 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [zq11]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := zq44 u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology
end 

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def zq91 (d n : Nat) (s : C(zq113 d, X)) :
    zq101 (zq113 d) (n + 1) →ₗ[Int]
      (zq114 X).X n :=
  letI : MulAction Int ((zq114 X).X n) :=
    ((zq114 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (zq114 X).X n) Int
    (fun v : Fin (n + 1) → zq113 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (zq114 X).X n)
        (zq86 (s.comp (zq102 v)) (ULift.up 1)))

theorem zq43 (d n : Nat)
    (s : C(zq113 d, X))
    (v : Fin (n + 1) → zq113 d) (a : Int) :
    zq91 d n s (Finsupp.single v a) =
      a • zq86 (s.comp (zq102 v)) (ULift.up 1) := by
  simp only [zq91, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((zq114 X).X n).isModule a _

theorem zq29 (d n : Nat)
    (s : C(zq113 d, X))
    (c : zq101 (zq113 d) (n + 2)) :
    (zq114 X).d (n + 1) n (zq91 d (n + 1) s c) =
      zq91 d n s
        (zq94 (zq113 d) (n + 1) c) := by
  have h : ((zq114 X).d (n + 1) n).hom.comp
        (zq91 d (n + 1) s) =
      (zq91 d n s).comp
        (zq94 (zq113 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (zq114 X).d (n + 1) n
        (zq91 d (n + 1) s (Finsupp.single v 1)) =
      zq91 d n s
        (zq94 (zq113 d) (n + 1) (Finsupp.single v 1))
    rw [zq43, one_smul,
      zq51, map_sum]
    simp only [map_zsmul, zq43, one_smul]
    let ev : (zq110.{u} ⟶ (zq114 X).X n) →+
        (zq114 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (zq27 (s.comp (zq102 v)))
    rw [map_sum] at hg
    change (zq114 X).d (n + 1) n
      (zq86 (s.comp (zq102 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (zq114 X).X n => ((-1 : Int) ^ i.val) • x)
    change zq86
        (s.comp ((zq102 v).comp (zq108 n i)))
          (ULift.up 1) =
      zq86 (s.comp (zq102 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [zq75]
  exact LinearMap.congr_fun h c

theorem zq40 {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → zq113 e) (s : C(zq113 e, X))
    (c : zq101 (zq113 d) (n + 1)) :
    zq91 d n (s.comp (zq102 v)) c =
      zq91 e n s
        (zq111 (n + 1) (zq102 v) c) := by
  have h : zq91 d n (s.comp (zq102 v)) =
      (zq91 e n s).comp
        (zq111 (n + 1) (zq102 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change zq91 d n (s.comp (zq102 v))
        (Finsupp.single w a) =
      zq91 e n s
        (zq111 (n + 1) (zq102 v) (Finsupp.single w a))
    rw [zq81, zq43,
      zq43]
    apply congrArg (fun x : (zq114 X).X n => a • x)
    change zq86
        (s.comp ((zq102 v).comp (zq102 w)))
          (ULift.up 1) =
      zq86
        (s.comp (zq102 ((zq102 v) ∘ w))) (ULift.up 1)
    rw [zq79]
    rfl
  exact LinearMap.congr_fun h c

theorem zq56 (U : I → Set X) (d n : Nat)
    (s : C(zq113 d, X)) (hs : zq105 U s)
    (c : zq101 (zq113 d) (n + 1)) :
    zq91 d n s c ∈ zq106 U n := by
  classical
  have hgen (v : Fin (n + 1) → zq113 d) (a : Int) :
      zq91 d n s (Finsupp.single v a) ∈
        zq106 U n := by
    rw [zq43]
    apply (zq106 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (zq102 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨zq102 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change zq91 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ zq106 U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology
end 

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def zq52 (X : Type u) [TopologicalSpace X] :
    zq114 X ⟶ zq114 X := by
  classical
  let R (n : Nat) (s : C(zq113 n, X)) :=
    zq91 n n s
      (zq78 (zq84 n) (n + 1)
        (Finsupp.single (zq96 n) 1))
  let F (n : Nat) : (zq114 X).X n ⟶ (zq114 X).X n :=
    letI : MulAction Int ((zq114 X).X n) :=
      ((zq114 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zq114 X).X n) Int
        (fun s : C(zq113 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq114 X).X n) (R n s))).comp
        (zq93 X n).toLinearMap)
  have hF (n : Nat) (s : C(zq113 n, X)) (a : ULift.{u} Int) :
      F n (zq86 s a) = a.down • R n s := by
    let : MulAction Int ((zq114 X).X n) :=
      ((zq114 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq114 X).X n) Int
      (fun t : C(zq113 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq114 X).X n) (R n t)))
      (zq93 X n (zq86 s a)) = _
    rw [zq24, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zq114 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(zq113 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zq108 n i)) =
        zq91 (n + 1) n s
          (zq78 (zq84 (n + 1)) (n + 1)
            (Finsupp.single (zq96 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zq96 (n + 1) ∘ i.succAbove
    have hw : zq102 w = zq108 n i := by
      simpa only [w, zq55, ContinuousMap.id_comp] using
        (zq75 (zq96 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zq113 n) :
        zq102 w (zq84 n k v) =
          zq84 (n + 1) k (zq102 w ∘ v) :=
      zq38 w v
    have hvertex : zq102 w ∘ zq96 n = w := by
      funext j
      exact zq65 w j
    dsimp only [R]
    rw [← hw, zq40,
      zq53 (zq84 n)
        (zq84 (n + 1)) (zq102 w) hb,
      zq81, hvertex]
  have hunit (n : Nat) (s : C(zq113 (n + 1), X)) :
      (zq114 X).d (n + 1) n
          (F (n + 1) (zq86 s (ULift.up 1))) =
        F n ((zq114 X).d (n + 1) n
          (zq86 s (ULift.up 1))) := by
    let ev : (zq110.{u} ⟶ (zq114 X).X n) →+
        (zq114 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (zq27 s)
    rw [map_sum] at hd
    change (zq114 X).d (n + 1) n
      (zq86 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [zq29, zq21,
      zq51, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (zq86 (s.comp (zq108 n i)))) =
        R n (s.comp (zq108 n i)) := by
      change F n (zq86 (s.comp (zq108 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (zq114 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (zq86 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (zq114 X).d (j + 1) j))))) =
    (CategoryStruct.comp (zq86 s ) ( ((CategoryStruct.comp ((zq114 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (zq114 X).d (j + 1) j (F (j + 1) (zq86 s a)) =
    F j ((zq114 X).d (j + 1) j (zq86 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (zq114 X).X j => a.down • c) (hunit j s)

def zq88 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (zq114 X)) (zq52 X) := by
  classical
  let R (n : Nat) (s : C(zq113 n, X)) :=
    zq91 n (n + 1) s
      (zq103 (zq84 n) (n + 1)
        (Finsupp.single (zq96 n) 1))
  let T (n : Nat) : (zq114 X).X n ⟶ (zq114 X).X (n + 1) :=
    letI : MulAction Int ((zq114 X).X (n + 1)) :=
      ((zq114 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zq114 X).X (n + 1)) Int
        (fun s : C(zq113 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq114 X).X (n + 1)) (R n s))).comp
        (zq93 X n).toLinearMap)
  let P (i j : Nat) : (zq114 X).X i ⟶ (zq114 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (zq114 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(zq113 n, X)) (a : ULift.{u} Int) :
      T n (zq86 s a) = a.down • R n s := by
    let : MulAction Int ((zq114 X).X (n + 1)) :=
      ((zq114 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq114 X).X (n + 1)) Int
      (fun t : C(zq113 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq114 X).X (n + 1)) (R n t)))
      (zq93 X n (zq86 s a)) = _
    rw [zq24, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zq114 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(zq113 n, X)) :
      (zq52 X).f n (zq86 s (ULift.up 1)) =
        zq91 n n s
          (zq78 (zq84 n) (n + 1)
            (Finsupp.single (zq96 n) 1)) := by
    let Q (t : C(zq113 n, X)) :=
      zq91 n n t
        (zq78 (zq84 n) (n + 1)
          (Finsupp.single (zq96 n) 1))
    let : MulAction Int ((zq114 X).X n) :=
      ((zq114 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq114 X).X n) Int
      (fun t : C(zq113 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq114 X).X n) (Q t)))
      (zq93 X n (zq86 s (ULift.up 1))) = Q s
    rw [zq24, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zq114 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(zq113 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zq108 n i)) =
        zq91 (n + 1) (n + 1) s
          (zq103 (zq84 (n + 1)) (n + 1)
            (Finsupp.single (zq96 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zq96 (n + 1) ∘ i.succAbove
    have hw : zq102 w = zq108 n i := by
      simpa only [w, zq55, ContinuousMap.id_comp] using
        (zq75 (zq96 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zq113 n) :
        zq102 w (zq84 n k v) =
          zq84 (n + 1) k (zq102 w ∘ v) :=
      zq38 w v
    have hvertex : zq102 w ∘ zq96 n = w := by
      funext j
      exact zq65 w j
    dsimp only [R]
    rw [← hw, zq40,
      zq89 (zq84 n)
        (zq84 (n + 1)) (zq102 w) hb,
      zq81, hvertex]
  have hunit (n : Nat) (s : C(zq113 n, X)) :
      zq86 s (ULift.up 1) =
        (dNext n P + prevD n P + (zq52 X).f n)
          (zq86 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (zq86 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [zq90 _ (zq58 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zq86 s (ULift.up 1) =
          0 + (zq114 X).d 1 0 (T 0 (zq86 s (ULift.up 1))) +
            (zq52 X).f 0 (zq86 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [zq47 _ (zq58 0)]
        simp only [LinearMap.id_apply, zq43,
          one_smul, zq55, ContinuousMap.comp_id]
    | succ n =>
        let ev : (zq110.{u} ⟶ (zq114 X).X n) →+
            (zq114 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (zq27 s)
        rw [map_sum] at hd
        change (zq114 X).d (n + 1) n
          (zq86 s (ULift.up 1)) = _ at hd
        have htd : T n ((zq114 X).d (n + 1) n
            (zq86 s (ULift.up 1))) =
          zq91 (n + 1) (n + 1) s
            (zq103 (zq84 (n + 1)) (n + 1)
              (zq94 (zq113 (n + 1)) (n + 1)
                (Finsupp.single (zq96 (n + 1)) 1))) := by
          rw [hd, map_sum, zq51, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (zq86 (s.comp (zq108 n i)))) =
              R n (s.comp (zq108 n i)) := by
            change T n
              (zq86 (s.comp (zq108 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (zq114 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (zq91 (n + 1) (n + 1) s)
          (zq59 (zq84 (n + 1))
            (n + 1) (Finsupp.single (zq96 (n + 1)) 1))
        rw [map_add, map_sub, zq43, one_smul,
          zq55, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zq86 s (ULift.up 1) =
          T n ((zq114 X).d (n + 1) n (zq86 s (ULift.up 1))) +
            (zq114 X).d (n + 2) (n + 1)
              (T (n + 1) (zq86 s (ULift.up 1))) +
            (zq52 X).f (n + 1)
              (zq86 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [zq29]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (zq86 s ) ( 𝟙 ((zq114 X).X n))) =
      (CategoryStruct.comp (zq86 s ) (
        (dNext n P + prevD n P + (zq52 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change zq86 s a =
      (dNext n P + prevD n P + (zq52 X).f n)
        (zq86 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (zq114 X).X n => a.down • c) (hunit n s)

def zq76 (X : Type u) [TopologicalSpace X] (k : Nat) :
    zq114 X ⟶ zq114 X :=
  let S : CategoryTheory.End (zq114 X) :=
    CategoryTheory.End.of (zq52 X)
  CategoryTheory.End.asHom (S ^ k)

def zq37 (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (zq114 X)) (zq76 X k) := by
  classical
  let S : CategoryTheory.End (zq114 X) :=
    CategoryTheory.End.of (zq52 X)
  let T := zq88 X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((zq114 X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem zq85 (U : I → Set X) (n : Nat)
    (c : (zq114 X).X n) (hc : c ∈ zq106 U n) :
    (zq52 X).f n c ∈ zq106 U n := by
  have hle : zq106 U n ≤
      (zq106 U n).comap ((zq52 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (zq52 X).f n
      (zq86 s.val (ULift.up 1)) ∈ zq106 U n
    have hS : (zq52 X).f n
        (zq86 s.val (ULift.up 1)) =
      zq91 n n s.val
        (zq78 (zq84 n) (n + 1)
          (Finsupp.single (zq96 n) 1)) := by
      let Q (t : C(zq113 n, X)) :=
        zq91 n n t
          (zq78 (zq84 n) (n + 1)
            (Finsupp.single (zq96 n) 1))
      let : MulAction Int ((zq114 X).X n) :=
        ((zq114 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (zq114 X).X n) Int
        (fun t : C(zq113 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq114 X).X n) (Q t)))
        (zq93 X n (zq86 s.val (ULift.up 1))) = Q s.val
      rw [zq24, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((zq114 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact zq56 U n n s.val s.property _
  exact hle hc

theorem zq10 (U : I → Set X) (k i j : Nat)
    (c : (zq114 X).X i) (hc : c ∈ zq106 U i) :
    (zq37 X k).hom i j c ∈ zq106 U j := by
  let S : CategoryTheory.End (zq114 X) :=
    CategoryTheory.End.of (zq52 X)
  have hpow (r n : Nat) (c : (zq114 X).X n)
      (hc : c ∈ zq106 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ zq106 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zq85 U n _ ih
  have hT (a b : Nat) (c : (zq114 X).X a)
      (hc : c ∈ zq106 U a) :
      (zq88 X).hom a b c ∈ zq106 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : zq106 U a ≤ (zq106 U (a + 1)).comap
          ((zq88 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zq88 X).hom a (a + 1)
          (zq86 s.val (ULift.up 1)) ∈ zq106 U (a + 1)
        have hgen : (zq88 X).hom a (a + 1)
            (zq86 s.val (ULift.up 1)) =
          zq91 a (a + 1) s.val
            (zq103 (zq84 a) (a + 1)
              (Finsupp.single (zq96 a) 1)) := by
          let Q (t : C(zq113 a, X)) :=
            zq91 a (a + 1) t
              (zq103 (zq84 a) (a + 1)
                (Finsupp.single (zq96 a) 1))
          let : MulAction Int ((zq114 X).X (a + 1)) :=
            ((zq114 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [zq88, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (zq114 X).X (a + 1)) Int
            (fun t : C(zq113 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (zq114 X).X (a + 1)) (Q t)))
            (zq93 X a (zq86 s.val (ULift.up 1))) = Q s.val
          rw [zq24, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((zq114 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact zq56 U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(zq88 X).zero a b hab]
      exact (zq106 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (zq88 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem zq16 (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (zq114 X).X n) :
    ∃ k : Nat, (zq76 X k).f n c ∈ zq106 U n := by
  let S : CategoryTheory.End (zq114 X) :=
    CategoryTheory.End.of (zq52 X)
  have hS (m : Nat) (s : C(zq113 m, X)) :
      (zq52 X).f m (zq86 s (ULift.up 1)) =
        zq91 m m s
          (zq78 (zq84 m) (m + 1)
            (Finsupp.single (zq96 m) 1)) := by
    let Q (t : C(zq113 m, X)) :=
      zq91 m m t
        (zq78 (zq84 m) (m + 1)
          (Finsupp.single (zq96 m) 1))
    let : MulAction Int ((zq114 X).X m) :=
      ((zq114 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq114 X).X m) Int
      (fun t : C(zq113 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq114 X).X m) (Q t)))
      (zq93 X m (zq86 s (ULift.up 1))) = Q s
    rw [zq24, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zq114 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(zq113 d, X))
      (b : zq101 (zq113 d) (m + 1)) :
      (zq52 X).f m (zq91 d m s b) =
        zq91 d m s
          (zq78 (zq84 d) (m + 1) b) := by
    have he : ((zq52 X).f m).hom.comp
          (zq91 d m s) =
        (zq91 d m s).comp
          (zq78 (zq84 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (zq52 X).f m
          (zq91 d m s (Finsupp.single w 1)) =
        zq91 d m s
          (zq78 (zq84 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → zq113 m) :
          zq102 w (zq84 m k v) =
            zq84 d k (zq102 w ∘ v) :=
        zq38 w v
      have hvertex : zq102 w ∘ zq96 m = w := by
        funext i
        exact zq65 w i
      rw [zq43, one_smul, hS,
        zq40,
        zq53 (zq84 m)
          (zq84 d) (zq102 w) hb,
        zq81, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(zq113 d, X))
      (b : zq101 (zq113 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (zq91 d m s b) =
        zq91 d m s
          ((zq78 (zq84 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (zq52 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (zq91 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (zq114 X).X m)
      (hb : b ∈ zq106 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ zq106 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zq85 U m _ ih
  have hgen (s : C(zq113 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (zq86 s (ULift.up 1)) ∈ zq106 U n := by
    cases n with
    | zero =>
        have hx : s (zq96 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : zq105 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (zq96 0 0)] using hi
        refine ⟨0, ?_⟩
        change zq86 s (ULift.up 1) ∈ zq106 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (zq113 (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (zq78 (zq84 (m + 1))
          (m + 2) ^ r) (Finsupp.single (zq96 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (zq96 (m + 1) i)
              (zq96 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (zq96 (m + 1) i).property
            (zq96 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → zq113 (m + 1)) (hw : w ∈ b.support) :
            zq105 U (s.comp (zq102 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              zq8 r (zq96 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (zq102 w z) (w 0) < δ
          have hd := zq61 w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (zq96 (m + 1) 0)
          rw [zq65] at hd
          exact hd.trans_lt hr
        have hbase : zq91 (m + 1) (m + 1) s
            (Finsupp.single (zq96 (m + 1)) 1) =
              zq86 s (ULift.up 1) := by
          rw [zq43, one_smul,
            zq55, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change zq91 (m + 1) (m + 1) s b ∈ zq106 U (m + 1)
        rw [← Finsupp.sum_single b]
        change zq91 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ zq106 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [zq43]
        apply (zq106 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (zq93 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ zq106 U n
  rw [zq19 n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := zq93 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (zq86 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (zq106 U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology
end 

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem zq57
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem zq99
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (zq114 X).X n)
    (hc : (zq114 X).d n (n - 1) c = 0)
    (hsmall : c ∈ zq106 U n)
    (b : (zq114 X).X (n + 1))
    (hb : (zq114 X).d (n + 1) n b = c) :
    ∃ b' : (zq114 X).X (n + 1),
      b' ∈ zq106 U (n + 1) ∧
      (zq114 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := zq16 U hU hcover (n + 1) b
  let K := zq114 X
  let S := zq76 X k
  let H := zq37 X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (zq106 U (n + 1)).add_mem hk
      (zq10 U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem zq5
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zq72 U) n) := by
  let K := zq114 X
  let L := zq87 U
  let f := zq72 U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (zq57 K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := zq99 U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (zq57 L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := zq16 U hU hcover n (K.iCycles n z)
    let S := zq76 X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (zq37 X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem zq20
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (zq72 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact zq5 U hU hcover n

end Poincare.Topology
end 

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem zq66 (U : I → Set X) (A : Set X)
    (n : Nat) (c : (zq114 A).X n)
    (hc : c ∈ zq106 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (zq97 A).f n c ∈ zq106 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : zq106 V n ≤
      (zq106 U n).comap ((zq97 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (zq60 s.val v)
    change (zq97 A).f n (zq86 s.val (ULift.up 1)) =
      zq86 (v.comp s.val) (ULift.up 1) at he
    change (zq97 A).f n (zq86 s.val (ULift.up 1))
      ∈ zq106 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def zq68 (U : I → Set X) (A : Set X) :
    zq87 (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      zq87 U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (zq106 V n) := (zq106 V n).module
    letI : Module Int (zq106 U n) := (zq106 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zq106 U n)
      (((zq97 A).f n).hom.domRestrict (zq106 V n))
      (fun c => zq66 U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((zq97 A).comm i j)

theorem zq14 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zq68 U A ) ( zq72 U)) =
      (CategoryStruct.comp (zq72 (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        zq97 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem zq34 (U : I → Set X) (A : Set X) :
    Mono (zq68 U A) := by
  let : Mono (zq97 A) := zq71 A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((zq97 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev zq73 (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zq68 U A)

abbrev zq46 (U : I → Set X) (A : Set X) :
    zq87 U ⟶ zq73 U A :=
  cokernel.π (zq68 U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def zq41 (U : I → Set X) (A : Set X) :
    zq73 U A ⟶ zq98 A :=
  cokernel.map (zq68 U A) (zq97 A)
    (zq72 (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (zq72 U) (zq14 U A)

theorem zq4 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zq46 U A ) ( zq41 U A)) =
      (CategoryStruct.comp (zq72 U ) ( zq80 A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem zq7
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (zq41 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (zq68 U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := zq34 U A }
  let φ : S ⟶ zq104 A :=
    { τ₁ := zq72 V
      τ₂ := zq72 U
      τ₃ := zq41 U A
      comm₁₂ := zq14 U A
      comm₂₃ := (zq4 U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (zq42 A)
    (zq20 V hV hcoverV)
    (zq20 U hU hcover)

theorem zq3
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zq41 U A) n) := by
  let := zq7 U hU hcover A
  infer_instance

end Poincare.Topology
end 

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem zq82
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem zq64
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (zq107 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := zq72 UA
  let jB := zq72 UB
  let j := zq72 U
  let : IsIso jA := zq6 UA true hUA
  let : IsIso jB := zq6 UB false hUB
  let f := zq97 AB
  let g := zq68 U A
  let q := (CategoryStruct.comp (inv jB ) ( zq68 U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := zq100.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( zq97 A)) :=
    zq14 U A
  have hq : (CategoryStruct.comp (q ) ( j)) = zq97 B := by
    dsimp only [q]
    rw [Category.assoc, zq14 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( zq97 B)) = (CategoryStruct.comp (t ) ( zq97 A)) := by
    change (CategoryStruct.comp (zq100.map _ ) ( zq100.map _)) =
      (CategoryStruct.comp (zq100.map _ ) ( zq100.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := zq35 U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (zq114 B).X m) :
      j.f m (q.f m b) = (zq97 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (zq87 UA).X m) :
      j.f m (g.f m a') = (zq97 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (zq87 U).X m) :
      ∃ (b : (zq114 B).X m) (c : (zq87 UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((zq97 A).f m).hom ⊔
        LinearMap.range ((zq97 B).f m).hom := by
      rw [← zq49 A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (zq114 B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (zq12 A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := zq82 f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := zq41 U A
  have hr : (CategoryStruct.comp (zq80 AB ) ( r)) = (CategoryStruct.comp (q ) ( zq46 U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = zq107
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (zq80 AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      zq4, ← Category.assoc, hq]
    exact (zq54
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    zq3 U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology
end 

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem zq1
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (zq97 A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor zq110 n
  change HomologicalComplex.homologyMap (zq100.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (zq100.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem zq2
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (zq74 A (n + 1)) := by
  let S := zq42 A
  have hA := zq17 A (n + 1) (by omega)
  let : Mono (zq74 A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (zq97 A) n) :=
    zq1 A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (zq97 A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (zq74 A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def zq18
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    zq112 X (n + 2) ≅
      zq112 ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := zq107 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (zq74 A (n + 2)) :=
    zq2 A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    zq64 A B hA hB hcover (n + 2)
  exact asIso (zq74 A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (zq42 AB).δIso (n + 2) (n + 1) rfl
      (zq17 B (n + 2) (by omega))
      (zq17 B (n + 1) (by omega))

end Poincare.Topology
end 

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def zq26
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : zq112 X n ≅ zq112 Y n where
  hom := HomologicalComplex.homologyMap
    (zq100.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (zq100.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor zq110 n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor zq110 n

end Poincare.Topology
end 

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def zq33
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem zq31
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem zq15 (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := zq31 (n + 1) p
  obtain ⟨hB, _⟩ := zq31 (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (zq33 (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology
end 

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


section
open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def zq50
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def integralSphereHomologySuccIso (n : Nat) :
    zq112 (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      zq112 (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    zq15 (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨zq18 A B hA hB hcover n ≪≫
    zq26
      (((zq50 A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology
end 

end FzIntegralSphereHomology

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
section
namespace IntegralComparison
abbrev U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
abbrev R := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev zq117 : U.obj R ≅ AddCommGrpCat.of ℤ := (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso

def zq116 : sigmaConst.{0}.obj (U.obj R) ≅ sigmaConst.obj R ⋙ U := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso U (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (CategoryStruct.comp (Sigma.ι _ i) (CategoryStruct.comp (Sigma.map' f (fun _ => 𝟙 _))
    (sigmaComparison U (fun _ : J => R)))) = CategoryStruct.comp (Sigma.ι _ i)
    (CategoryStruct.comp (sigmaComparison U (fun _ : I => R)) (U.map (Sigma.map' f (fun _ => 𝟙 _))))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← U.map_comp, Sigma.ι_comp_map', Category.id_comp]

def zq115 (X : TopCat.{0}) :
    ((singularChainComplexFunctor AddCommGrpCat).obj (U.obj R)).obj X ≅
    (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex AddCommGrpCat).mapIso (Functor.isoWhiskerLeft S zq116)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex U) A
  exact e ≪≫ (eqToIso q).symm

def homologyIso (X : TopCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj X ≅
    U.obj (((singularHomologyFunctor (ModuleCat ℤ) n).obj R).obj X) := by
  let C := ((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X
  let e := ((singularHomologyFunctor AddCommGrpCat n).mapIso zq117.symm).app X
  let q := (HomologicalComplex.homologyFunctor AddCommGrpCat _ n).mapIso (zq115 X)
  exact e ≪≫ q ≪≫ (C.sc n).mapHomologyIso U

end IntegralComparison
end 

end CoeffBridge

open CategoryTheory AlgebraicTopology Poincare.Topology

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1.H2 := by
  exact ⟨IntegralComparison.homologyIso _ 2 ≪≫
    IntegralComparison.U.mapIso (integralSphereHomologySuccIso 0) ≪≫
    (IntegralComparison.homologyIso _ 1).symm⟩

