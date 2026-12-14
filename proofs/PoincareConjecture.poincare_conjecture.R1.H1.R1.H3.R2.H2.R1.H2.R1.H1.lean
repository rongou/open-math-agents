import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
The chain pushout associated to an open cover computes the homology of the union.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and obtains the pushout comparison from relative excision and the long exact sequence.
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

abbrev zq28 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev zq20 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    zq28

abbrev zq2 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  zq20.obj (TopCat.of X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zq10 (A : Set X) : zq2 A ⟶ zq2 X :=
  zq20.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem zq74 (A : Set X) : Mono (zq10 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (zq20.map i)
  infer_instance

abbrev zq37 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zq10 A)

abbrev zq26 (A : Set X) :
    zq2 X ⟶ zq37 A :=
  cokernel.π (zq10 A)

def zq65 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : zq37 A ⟶ zq37 B :=
  cokernel.map (zq10 A) (zq10 B)
    (zq20.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (zq20.map (TopCat.ofHom f)) (by
      simp only [zq10, ← Functor.map_comp]
      rfl)

theorem zq67 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (zq26 A ) ( zq65 f hf)) =
      (CategoryStruct.comp (zq20.map (TopCat.ofHom f) ) ( zq26 B)) :=
  cokernel.π_desc _ _ _

abbrev zq78 (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (zq10 A)

theorem integralPairSequence_shortExact (A : Set X) :
    (zq78 A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (zq10 A)
  mono_f := zq74 A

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

abbrev zq4 (n : Nat) := stdSimplex Real (Fin (n + 1))

def zq22 (n : Nat) (i : Fin (n + 2)) :
    C(zq4 n, zq4 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zq1 {n : Nat} (s : C(zq4 n, X)) :
    zq28.{u} ⟶ (zq2 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def zq12 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (zq2 X).X n ≃ₗ[Int]
      (C(zq4 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan zq28 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem zq19 {n : Nat}
    (s : C(zq4 n, X)) (a : ULift.{u} Int) :
    zq12 X n (zq1 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan zq28 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan zq28 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (zq1 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (zq1 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem zq38 {n : Nat}
    (s : C(zq4 (n + 1), X)) :
    (CategoryStruct.comp (zq1 s ) ( (zq2 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        zq1 (s.comp (zq22 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex zq28).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (zq22 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := zq28) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (zq22 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem zq51 {n : Nat}
    (s : C(zq4 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (zq1 s ) (
      (zq20.map (TopCat.ofHom f)).f n)) =
        zq1 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zq28).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem zq57 (A : Set X) (n : Nat)
    (c : (zq2 X).X n) :
    c ∈ LinearMap.range ((zq10 A).f n).hom ↔
      ∀ s ∈ (zq12 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(zq4 n, A) → C(zq4 n, X) := fun s => v.comp s
  let i := (zq10 A).f n
  let EA := zq12 A n
  let EX := zq12 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(zq4 n, X) => k z) h
  have hgen (s : C(zq4 n, A)) :
      (CategoryStruct.comp (zq1 s ) ( i)) = zq1 (f s) :=
    zq51 s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = zq1 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (zq19 s a).symm
    have hg : i (zq1 s a) = zq1 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, zq19, Finsupp.mapDomain_single]
  have happ (a : (zq2 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(zq4 n, X)) :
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

theorem zq56 (n : Nat)
    (c : (zq2 X).X n) :
    c = ∑ s ∈ (zq12 X n c).support,
      zq1 s (zq12 X n c s) := by
  apply (zq12 X n).injective
  simp only [map_sum]
  calc
    zq12 X n c =
        ∑ s ∈ (zq12 X n c).support,
          Finsupp.single s (zq12 X n c s) :=
      (Finsupp.sum_single (zq12 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (zq19 s _).symm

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

def zq42 (U : I → Set X) {n : Nat}
    (s : C(zq4 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def zq7 (U : I → Set X) (n : Nat) :
    Submodule Int ((zq2 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(zq4 n, X) //
    zq42 U s} => zq1 s.val (ULift.up 1)))

def zq31 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : zq7 U i) :
      (zq2 X).d i j c.val ∈ zq7 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : zq7 U (j + 1) ≤
          (zq7 U j).comap ((zq2 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zq2 X).d (j + 1) j
          (zq1 s.val (ULift.up 1)) ∈ zq7 U j
        let ev : (zq28.{u} ⟶ (zq2 X).X j) →+
            (zq2 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (zq38 s.val)
        rw [map_sum] at he
        change (zq2 X).d (j + 1) j
          (zq1 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (zq7 U j).toAddSubgroup.zsmul_mem
        change zq1 (s.val.comp (zq22 j k))
          (ULift.up 1) ∈ zq7 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (zq22 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨zq22 j k z, rfl⟩
      exact hle c.property
    · rw [(zq2 X).shape i j hij]
      exact (zq7 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (zq7 U n) := (zq7 U n).module
    ModuleCat.of Int (zq7 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (zq7 U i) := (zq7 U i).module
    letI : Module Int (zq7 U j) := (zq7 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zq7 U j)
      (((zq2 X).d i j).hom.domRestrict (zq7 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zq2 X).d i j c.val = 0
    rw [(zq2 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zq2 X).d j k ((zq2 X).d i j c.val) = 0
    exact congrArg (fun f : (zq2 X).X i ⟶ (zq2 X).X k =>
      f c.val) ((zq2 X).d_comp_d i j k)

def zq17 (U : I → Set X) :
    zq31 U ⟶ zq2 X where
  f n := by
    letI : Module Int (zq7 U n) := (zq7 U n).module
    exact ModuleCat.ofHom (zq7 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (zq17 U) := by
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

theorem zq71 (f : C(X, Y)) (n : Nat)
    (c : (zq2 X).X n) :
    zq12 Y n ((zq20.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (zq12 X n c) := by
  let EX := zq12 X n
  let EY := zq12 Y n
  let q := (zq20.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = zq1 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (zq19 s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (zq1 s a) = zq1 (f.comp s) a :=
      congrArg (fun k => k a) (zq51 s f)
    rw [hq, zq19, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(zq4 n, X)) (hs : zq42 U s)
    (a : ULift.{u} Int) : zq1 s a ∈ zq7 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (zq7 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem zq68 (U : I → Set X) (n : Nat)
    (c : (zq2 X).X n)
    (hc : ∀ s ∈ (zq12 X n c).support, zq42 U s) :
    c ∈ zq7 U n := by
  rw [zq56 n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : zq7 U n = ⊤ := by
  apply top_unique
  intro c _
  apply zq68 U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem zq48 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (zq17 U) := by
  have hdeg (n : Nat) : IsIso ((zq17 U).f n) := by
    let : Mono ((zq17 U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((zq17 U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem zq53 (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((zq10 A).f n).hom ≤ zq7 U n := by
  rintro _ ⟨c, rfl⟩
  apply zq68
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := zq71 v n c
  change zq12 X n ((zq10 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem zq52 (A : Set X) {n : Nat}
    (s : C(zq4 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    zq1 s a ∈ LinearMap.range ((zq10 A).f n).hom := by
  classical
  apply (zq57 A n _).mpr
  rw [zq19]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (zq2 B).X n) :
    (zq10 B).f n c ∈ LinearMap.range ((zq10 A).f n).hom ↔
      c ∈ LinearMap.range
        ((zq10 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(zq4 n, B) → C(zq4 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(zq4 n, X) => q z) h
  rw [zq57, zq57]
  have hcoord := zq71 v n c
  change zq12 X n ((zq10 B).f n c) =
    Finsupp.mapDomain g (zq12 B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (zq12 B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (zq12 B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    zq7 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((zq10 A).f n).hom ⊔
        LinearMap.range ((zq10 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (zq52 B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (zq52 A s.val hb _)
  · apply sup_le
    · exact zq53 _ A true (fun _ h => h) n
    · exact zq53 _ B false (fun _ h => h) n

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

abbrev zq13 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def zq3 (V : Type u) (k : Nat) :
    zq13 V (k + 1) →ₗ[Int] zq13 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def zq18 {V : Type u} (k : Nat) (b : V) :
    zq13 V k →ₗ[Int] zq13 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def zq16 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    zq13 V k →ₗ[Int] zq13 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem zq21 {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    zq3 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [zq3, Finsupp.lmapDomain_apply]

theorem zq30 {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    zq18 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [zq18, Finsupp.lmapDomain_apply]

theorem zq25 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    zq16 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [zq16, Finsupp.lmapDomain_apply]

theorem zq59 {V : Type u} (b : V)
    (c : zq13 V 0) :
    zq3 V 0 (zq18 0 b c) = c := by
  have h : (zq3 V 0).comp (zq18 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change zq3 V 0 (zq18 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [zq30, zq21, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem zq29 {V : Type u} (k : Nat) (b : V)
    (c : zq13 V (k + 1)) :
    zq3 V (k + 1) (zq18 (k + 1) b c) =
      c - zq18 k b (zq3 V k c) := by
  have h : (zq3 V (k + 1)).comp (zq18 (k + 1) b) =
      LinearMap.id - (zq18 k b).comp (zq3 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq3 V (k + 1)
        (zq18 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - zq18 k b
        (zq3 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [zq30, zq21,
      zq21, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, zq30,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem zq62 {V : Type u} (k : Nat)
    (c : zq13 V (k + 2)) :
    zq3 V k (zq3 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (zq3 V 0).comp (zq3 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zq3 V 0
          (zq3 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zq18 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zq30, Fin.cons_self_tail]
        rw [hv, zq29, map_sub,
          zq59, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq3 V (k + 1)).comp
          (zq3 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zq3 V (k + 1)
          (zq3 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zq18 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zq30, Fin.cons_self_tail]
        rw [hv, zq29, map_sub,
          zq29, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem zq72 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : zq13 V (k + 1)) :
    zq16 k f (zq3 V k c) =
      zq3 W k (zq16 (k + 1) f c) := by
  have h : (zq16 k f).comp (zq3 V k) =
      (zq3 W k).comp (zq16 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq16 k f (zq3 V k (Finsupp.single v a)) =
      zq3 W k (zq16 (k + 1) f (Finsupp.single v a))
    rw [zq21, map_sum, zq25,
      zq21]
    simp only [map_smul, zq25, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem zq77 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : zq13 V k) :
    zq16 (k + 1) f (zq18 k b c) =
      zq18 k (f b) (zq16 k f c) := by
  have h : (zq16 (k + 1) f).comp (zq18 k b) =
      (zq18 k (f b)).comp (zq16 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq16 (k + 1) f (zq18 k b (Finsupp.single v a)) =
      zq18 k (f b) (zq16 k f (Finsupp.single v a))
    rw [zq30, zq25,
      zq25, zq30]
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

def zq5 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zq13 V k →ₗ[Int] zq13 V k :=
  Nat.rec (motive := fun k => zq13 V k →ₗ[Int] zq13 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zq18 k (b k v)
          (S (zq3 V k (Finsupp.single v 1)))))) k

def zq15 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zq13 V k →ₗ[Int] zq13 V (k + 1) :=
  Nat.rec (motive := fun k =>
      zq13 V k →ₗ[Int] zq13 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zq18 (k + 1) (b k v)
          (Finsupp.single v 1 -
            zq5 b (k + 1) (Finsupp.single v 1) -
            T (zq3 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem zq63 :
    zq5 b 0 = LinearMap.id := rfl

theorem zq24 (k : Nat)
    (v : Fin (k + 1) → V) :
    zq5 b (k + 1) (Finsupp.single v 1) =
      zq18 k (b k v)
        (zq5 b k
          (zq3 V k (Finsupp.single v 1))) := by
  simp [zq5, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq61 : zq15 b 0 = 0 := rfl

theorem zq33 (k : Nat)
    (v : Fin (k + 1) → V) :
    zq15 b (k + 1) (Finsupp.single v 1) =
      zq18 (k + 1) (b k v)
        (Finsupp.single v 1 -
          zq5 b (k + 1) (Finsupp.single v 1) -
          zq15 b k
            (zq3 V k (Finsupp.single v 1))) := by
  simp [zq15, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq66
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zq5 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zq5 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [zq24, zq63]
  change zq18 0 (b 0 v)
    (zq3 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [zq21, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, zq30, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zq15 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zq15 b 1 (Finsupp.single v 1) = 0
  rw [zq33, zq66 b hb,
    zq61]
  simp

theorem zq40 (k : Nat)
    (c : zq13 V (k + 1)) :
    zq3 V k (zq5 b (k + 1) c) =
      zq5 b k (zq3 V k c) := by
  induction k with
  | zero =>
      have h : (zq3 V 0).comp (zq5 b 1) =
          (zq5 b 0).comp (zq3 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq3 V 0
          (zq5 b 1 (Finsupp.single v 1)) =
            zq5 b 0
              (zq3 V 0 (Finsupp.single v 1))
        rw [zq24, zq59]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq3 V (k + 1)).comp
          (zq5 b (k + 2)) =
          (zq5 b (k + 1)).comp
            (zq3 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq3 V (k + 1)
          (zq5 b (k + 2) (Finsupp.single v 1)) =
            zq5 b (k + 1)
              (zq3 V (k + 1) (Finsupp.single v 1))
        rw [zq24, zq29,
          ih, zq62, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : zq13 V (k + 1)) :
    zq3 V (k + 1) (zq15 b (k + 1) c) +
      zq15 b k (zq3 V k c) =
        c - zq5 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (zq3 V 1).comp (zq15 b 1) +
          (zq15 b 0).comp (zq3 V 0) =
          LinearMap.id - zq5 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq3 V 1
            (zq15 b 1 (Finsupp.single v 1)) +
          zq15 b 0 (zq3 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - zq5 b 1 (Finsupp.single v 1)
        rw [zq33, zq61]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : zq3 V 0
            (Finsupp.single v 1 - zq5 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, zq40, zq63]
          exact sub_self _
        rw [zq29, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq3 V (k + 2)).comp
          (zq15 b (k + 2)) +
          (zq15 b (k + 1)).comp (zq3 V (k + 1)) =
          LinearMap.id - zq5 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq3 V (k + 2)
            (zq15 b (k + 2) (Finsupp.single v 1)) +
          zq15 b (k + 1)
            (zq3 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - zq5 b (k + 2) (Finsupp.single v 1)
        have ht := ih (zq3 V (k + 1) (Finsupp.single v 1))
        rw [zq62, map_zero, add_zero] at ht
        have hz : zq3 V (k + 1)
            (Finsupp.single v 1 - zq5 b (k + 2) (Finsupp.single v 1) -
              zq15 b (k + 1)
                (zq3 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, zq40, ht, sub_self]
        rw [zq33, zq29,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem zq50 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zq13 V k) :
    zq16 k f (zq5 b k c) =
      zq5 bW k (zq16 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (zq16 (k + 1) f).comp (zq5 b (k + 1)) =
          (zq5 bW (k + 1)).comp (zq16 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq16 (k + 1) f
            (zq5 b (k + 1) (Finsupp.single v 1)) =
          zq5 bW (k + 1)
            (zq16 (k + 1) f (Finsupp.single v 1))
        rw [zq24, zq77, ih,
          zq72, zq25,
          zq24, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zq13 V k) :
    zq16 (k + 1) f (zq15 b k c) =
      zq15 bW k (zq16 k f c) := by
  induction k with
  | zero => simp only [zq61, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (zq16 (k + 2) f).comp (zq15 b (k + 1)) =
          (zq15 bW (k + 1)).comp (zq16 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq16 (k + 2) f
            (zq15 b (k + 1) (Finsupp.single v 1)) =
          zq15 bW (k + 1)
            (zq16 (k + 1) f (Finsupp.single v 1))
        rw [zq33, zq77,
          (zq16 (k + 1) f).map_sub,
          (zq16 (k + 1) f).map_sub,
          zq25, zq50 b bW f hb,
          ih, zq72, zq25,
          zq33, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : zq13 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (zq5 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (zq3 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [zq21] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • zq18 k (b k v)
        (zq5 b k
          (zq3 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (zq5 b k
          (zq3 V k (Finsupp.single v 1)))).support at hwcone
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

def zq11 (n : Nat) : Fin (n + 1) → zq4 n :=
  fun i => stdSimplex.vertex (S := Real) i

def zq6 (d n : Nat)
    (v : Fin (n + 1) → zq4 d) : zq4 d := by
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

def zq8 {d n : Nat}
    (v : Fin (n + 1) → zq4 d) :
    C(zq4 n, zq4 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem zq39 (d n : Nat)
    (v : Fin (n + 1) → zq4 d) :
    (zq6 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem zq70 (d : Nat) (v : Fin 1 → zq4 d) :
    zq6 d 0 v = v 0 := by
  apply Subtype.ext
  simp [zq39]

theorem zq43 {d n : Nat}
    (v : Fin (n + 1) → zq4 d) (x : zq4 n) :
    (zq8 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem zq41 {d n : Nat}
    (v : Fin (n + 1) → zq4 d) (i : Fin (n + 1)) :
    zq8 v (zq11 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [zq8, zq11, stdSimplex.vertex,
    Pi.single_apply]

theorem zq36 (n : Nat) :
    zq8 (zq11 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [zq8, zq11, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → zq4 d)
    (w : Fin (k + 1) → zq4 n) :
    (zq8 v).comp (zq8 w) =
      zq8 (fun i => zq8 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zq43]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zq45 {d n k : Nat}
    (v : Fin (n + 1) → zq4 d)
    (w : Fin (k + 1) → zq4 n) :
    zq8 v (zq6 n k w) =
      zq6 d k (fun i => zq8 v (w i)) := by
  apply Subtype.ext
  simp only [zq43, zq39]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zq58 {d n : Nat}
    (v : Fin (n + 2) → zq4 d) (i : Fin (n + 2)) :
    (zq8 v).comp (zq22 n i) =
      zq8 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zq43]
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

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → zq4 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : zq4 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (zq6 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (zq6 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [zq39]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (zq6 d n v).val (v j).val ≤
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
      Metric.closedBall (zq6 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (zq6 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → zq4 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : zq4 n) : dist (zq8 v x)
      (zq8 v y) ≤ D := by
  have _ := hD
  have hmem (z : zq4 n) :
      (zq8 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [zq43]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → zq4 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zq4 d)
    (hw : w ∈ (zq5 (zq6 d)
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
      rw [zq24] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → zq4 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => zq4 d)
            (zq6 d (n + 1) v) t)
        (zq5 (zq6 d) (n + 1)
          (zq3 (zq4 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [zq21, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (zq4 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → zq4 d)
          (hu : Set.range u ⊆ A) : zq6 d m u ∈ A := by
        change (zq6 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [zq39, Finset.smul_sum]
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
        integralOrderedSubdivision_support (zq6 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (zq6 d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → zq4 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zq4 d)
    (hw : w ∈ (((zq5 (zq6 d)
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
      let c := ((zq5 (zq6 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • zq18 n
        (zq6 d n u)
        (zq5 (zq6 d) n
          (zq3 (zq4 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (zq5 (zq6 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [zq24]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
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

def zq9 (d n : Nat) (s : C(zq4 d, X)) :
    zq13 (zq4 d) (n + 1) →ₗ[Int]
      (zq2 X).X n :=
  letI : MulAction Int ((zq2 X).X n) :=
    ((zq2 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (zq2 X).X n) Int
    (fun v : Fin (n + 1) → zq4 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (zq2 X).X n)
        (zq1 (s.comp (zq8 v)) (ULift.up 1)))

theorem zq23 (d n : Nat)
    (s : C(zq4 d, X))
    (v : Fin (n + 1) → zq4 d) (a : Int) :
    zq9 d n s (Finsupp.single v a) =
      a • zq1 (s.comp (zq8 v)) (ULift.up 1) := by
  simp only [zq9, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((zq2 X).X n).isModule a _

theorem zq60 (d n : Nat)
    (s : C(zq4 d, X))
    (c : zq13 (zq4 d) (n + 2)) :
    (zq2 X).d (n + 1) n (zq9 d (n + 1) s c) =
      zq9 d n s
        (zq3 (zq4 d) (n + 1) c) := by
  have h : ((zq2 X).d (n + 1) n).hom.comp
        (zq9 d (n + 1) s) =
      (zq9 d n s).comp
        (zq3 (zq4 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (zq2 X).d (n + 1) n
        (zq9 d (n + 1) s (Finsupp.single v 1)) =
      zq9 d n s
        (zq3 (zq4 d) (n + 1) (Finsupp.single v 1))
    rw [zq23, one_smul,
      zq21, map_sum]
    simp only [map_zsmul, zq23, one_smul]
    let ev : (zq28.{u} ⟶ (zq2 X).X n) →+
        (zq2 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (zq38 (s.comp (zq8 v)))
    rw [map_sum] at hg
    change (zq2 X).d (n + 1) n
      (zq1 (s.comp (zq8 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (zq2 X).X n => ((-1 : Int) ^ i.val) • x)
    change zq1
        (s.comp ((zq8 v).comp (zq22 n i)))
          (ULift.up 1) =
      zq1 (s.comp (zq8 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [zq58]
  exact LinearMap.congr_fun h c

theorem zq49 {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → zq4 e) (s : C(zq4 e, X))
    (c : zq13 (zq4 d) (n + 1)) :
    zq9 d n (s.comp (zq8 v)) c =
      zq9 e n s
        (zq16 (n + 1) (zq8 v) c) := by
  have h : zq9 d n (s.comp (zq8 v)) =
      (zq9 e n s).comp
        (zq16 (n + 1) (zq8 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change zq9 d n (s.comp (zq8 v))
        (Finsupp.single w a) =
      zq9 e n s
        (zq16 (n + 1) (zq8 v) (Finsupp.single w a))
    rw [zq25, zq23,
      zq23]
    apply congrArg (fun x : (zq2 X).X n => a • x)
    change zq1
        (s.comp ((zq8 v).comp (zq8 w)))
          (ULift.up 1) =
      zq1
        (s.comp (zq8 ((zq8 v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem zq69 (U : I → Set X) (d n : Nat)
    (s : C(zq4 d, X)) (hs : zq42 U s)
    (c : zq13 (zq4 d) (n + 1)) :
    zq9 d n s c ∈ zq7 U n := by
  classical
  have hgen (v : Fin (n + 1) → zq4 d) (a : Int) :
      zq9 d n s (Finsupp.single v a) ∈
        zq7 U n := by
    rw [zq23]
    apply (zq7 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (zq8 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨zq8 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change zq9 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ zq7 U n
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

def zq14 (X : Type u) [TopologicalSpace X] :
    zq2 X ⟶ zq2 X := by
  classical
  let R (n : Nat) (s : C(zq4 n, X)) :=
    zq9 n n s
      (zq5 (zq6 n) (n + 1)
        (Finsupp.single (zq11 n) 1))
  let F (n : Nat) : (zq2 X).X n ⟶ (zq2 X).X n :=
    letI : MulAction Int ((zq2 X).X n) :=
      ((zq2 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zq2 X).X n) Int
        (fun s : C(zq4 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq2 X).X n) (R n s))).comp
        (zq12 X n).toLinearMap)
  have hF (n : Nat) (s : C(zq4 n, X)) (a : ULift.{u} Int) :
      F n (zq1 s a) = a.down • R n s := by
    let : MulAction Int ((zq2 X).X n) :=
      ((zq2 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq2 X).X n) Int
      (fun t : C(zq4 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq2 X).X n) (R n t)))
      (zq12 X n (zq1 s a)) = _
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zq2 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(zq4 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zq22 n i)) =
        zq9 (n + 1) n s
          (zq5 (zq6 (n + 1)) (n + 1)
            (Finsupp.single (zq11 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zq11 (n + 1) ∘ i.succAbove
    have hw : zq8 w = zq22 n i := by
      simpa only [w, zq36, ContinuousMap.id_comp] using
        (zq58 (zq11 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zq4 n) :
        zq8 w (zq6 n k v) =
          zq6 (n + 1) k (zq8 w ∘ v) :=
      zq45 w v
    have hvertex : zq8 w ∘ zq11 n = w := by
      funext j
      exact zq41 w j
    dsimp only [R]
    rw [← hw, zq49,
      zq50 (zq6 n)
        (zq6 (n + 1)) (zq8 w) hb,
      zq25, hvertex]
  have hunit (n : Nat) (s : C(zq4 (n + 1), X)) :
      (zq2 X).d (n + 1) n
          (F (n + 1) (zq1 s (ULift.up 1))) =
        F n ((zq2 X).d (n + 1) n
          (zq1 s (ULift.up 1))) := by
    let ev : (zq28.{u} ⟶ (zq2 X).X n) →+
        (zq2 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (zq38 s)
    rw [map_sum] at hd
    change (zq2 X).d (n + 1) n
      (zq1 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [zq60, zq40,
      zq21, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (zq1 (s.comp (zq22 n i)))) =
        R n (s.comp (zq22 n i)) := by
      change F n (zq1 (s.comp (zq22 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (zq2 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (zq1 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (zq2 X).d (j + 1) j))))) =
    (CategoryStruct.comp (zq1 s ) ( ((CategoryStruct.comp ((zq2 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (zq2 X).d (j + 1) j (F (j + 1) (zq1 s a)) =
    F j ((zq2 X).d (j + 1) j (zq1 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (zq2 X).X j => a.down • c) (hunit j s)

def zq32 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (zq2 X)) (zq14 X) := by
  classical
  let R (n : Nat) (s : C(zq4 n, X)) :=
    zq9 n (n + 1) s
      (zq15 (zq6 n) (n + 1)
        (Finsupp.single (zq11 n) 1))
  let T (n : Nat) : (zq2 X).X n ⟶ (zq2 X).X (n + 1) :=
    letI : MulAction Int ((zq2 X).X (n + 1)) :=
      ((zq2 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zq2 X).X (n + 1)) Int
        (fun s : C(zq4 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq2 X).X (n + 1)) (R n s))).comp
        (zq12 X n).toLinearMap)
  let P (i j : Nat) : (zq2 X).X i ⟶ (zq2 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (zq2 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(zq4 n, X)) (a : ULift.{u} Int) :
      T n (zq1 s a) = a.down • R n s := by
    let : MulAction Int ((zq2 X).X (n + 1)) :=
      ((zq2 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq2 X).X (n + 1)) Int
      (fun t : C(zq4 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq2 X).X (n + 1)) (R n t)))
      (zq12 X n (zq1 s a)) = _
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zq2 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(zq4 n, X)) :
      (zq14 X).f n (zq1 s (ULift.up 1)) =
        zq9 n n s
          (zq5 (zq6 n) (n + 1)
            (Finsupp.single (zq11 n) 1)) := by
    let Q (t : C(zq4 n, X)) :=
      zq9 n n t
        (zq5 (zq6 n) (n + 1)
          (Finsupp.single (zq11 n) 1))
    let : MulAction Int ((zq2 X).X n) :=
      ((zq2 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq2 X).X n) Int
      (fun t : C(zq4 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq2 X).X n) (Q t)))
      (zq12 X n (zq1 s (ULift.up 1))) = Q s
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zq2 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(zq4 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zq22 n i)) =
        zq9 (n + 1) (n + 1) s
          (zq15 (zq6 (n + 1)) (n + 1)
            (Finsupp.single (zq11 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zq11 (n + 1) ∘ i.succAbove
    have hw : zq8 w = zq22 n i := by
      simpa only [w, zq36, ContinuousMap.id_comp] using
        (zq58 (zq11 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zq4 n) :
        zq8 w (zq6 n k v) =
          zq6 (n + 1) k (zq8 w ∘ v) :=
      zq45 w v
    have hvertex : zq8 w ∘ zq11 n = w := by
      funext j
      exact zq41 w j
    dsimp only [R]
    rw [← hw, zq49,
      integralOrderedPrism_map (zq6 n)
        (zq6 (n + 1)) (zq8 w) hb,
      zq25, hvertex]
  have hunit (n : Nat) (s : C(zq4 n, X)) :
      zq1 s (ULift.up 1) =
        (dNext n P + prevD n P + (zq14 X).f n)
          (zq1 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (zq1 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (zq70 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zq1 s (ULift.up 1) =
          0 + (zq2 X).d 1 0 (T 0 (zq1 s (ULift.up 1))) +
            (zq14 X).f 0 (zq1 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [zq66 _ (zq70 0)]
        simp only [LinearMap.id_apply, zq23,
          one_smul, zq36, ContinuousMap.comp_id]
    | succ n =>
        let ev : (zq28.{u} ⟶ (zq2 X).X n) →+
            (zq2 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (zq38 s)
        rw [map_sum] at hd
        change (zq2 X).d (n + 1) n
          (zq1 s (ULift.up 1)) = _ at hd
        have htd : T n ((zq2 X).d (n + 1) n
            (zq1 s (ULift.up 1))) =
          zq9 (n + 1) (n + 1) s
            (zq15 (zq6 (n + 1)) (n + 1)
              (zq3 (zq4 (n + 1)) (n + 1)
                (Finsupp.single (zq11 (n + 1)) 1))) := by
          rw [hd, map_sum, zq21, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (zq1 (s.comp (zq22 n i)))) =
              R n (s.comp (zq22 n i)) := by
            change T n
              (zq1 (s.comp (zq22 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (zq2 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (zq9 (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (zq6 (n + 1))
            (n + 1) (Finsupp.single (zq11 (n + 1)) 1))
        rw [map_add, map_sub, zq23, one_smul,
          zq36, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zq1 s (ULift.up 1) =
          T n ((zq2 X).d (n + 1) n (zq1 s (ULift.up 1))) +
            (zq2 X).d (n + 2) (n + 1)
              (T (n + 1) (zq1 s (ULift.up 1))) +
            (zq14 X).f (n + 1)
              (zq1 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [zq60]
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
    change (CategoryStruct.comp (zq1 s ) ( 𝟙 ((zq2 X).X n))) =
      (CategoryStruct.comp (zq1 s ) (
        (dNext n P + prevD n P + (zq14 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change zq1 s a =
      (dNext n P + prevD n P + (zq14 X).f n)
        (zq1 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (zq2 X).X n => a.down • c) (hunit n s)

def zq47 (X : Type u) [TopologicalSpace X] (k : Nat) :
    zq2 X ⟶ zq2 X :=
  let S : CategoryTheory.End (zq2 X) :=
    CategoryTheory.End.of (zq14 X)
  CategoryTheory.End.asHom (S ^ k)

def zq44 (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (zq2 X)) (zq47 X k) := by
  classical
  let S : CategoryTheory.End (zq2 X) :=
    CategoryTheory.End.of (zq14 X)
  let T := zq32 X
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
  have hc (r i : Nat) : 𝟙 ((zq2 X).X i) =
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

theorem zq75 (U : I → Set X) (n : Nat)
    (c : (zq2 X).X n) (hc : c ∈ zq7 U n) :
    (zq14 X).f n c ∈ zq7 U n := by
  have hle : zq7 U n ≤
      (zq7 U n).comap ((zq14 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (zq14 X).f n
      (zq1 s.val (ULift.up 1)) ∈ zq7 U n
    have hS : (zq14 X).f n
        (zq1 s.val (ULift.up 1)) =
      zq9 n n s.val
        (zq5 (zq6 n) (n + 1)
          (Finsupp.single (zq11 n) 1)) := by
      let Q (t : C(zq4 n, X)) :=
        zq9 n n t
          (zq5 (zq6 n) (n + 1)
            (Finsupp.single (zq11 n) 1))
      let : MulAction Int ((zq2 X).X n) :=
        ((zq2 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (zq2 X).X n) Int
        (fun t : C(zq4 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq2 X).X n) (Q t)))
        (zq12 X n (zq1 s.val (ULift.up 1))) = Q s.val
      rw [zq19, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((zq2 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact zq69 U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (zq2 X).X i) (hc : c ∈ zq7 U i) :
    (zq44 X k).hom i j c ∈ zq7 U j := by
  let S : CategoryTheory.End (zq2 X) :=
    CategoryTheory.End.of (zq14 X)
  have hpow (r n : Nat) (c : (zq2 X).X n)
      (hc : c ∈ zq7 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ zq7 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zq75 U n _ ih
  have hT (a b : Nat) (c : (zq2 X).X a)
      (hc : c ∈ zq7 U a) :
      (zq32 X).hom a b c ∈ zq7 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : zq7 U a ≤ (zq7 U (a + 1)).comap
          ((zq32 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zq32 X).hom a (a + 1)
          (zq1 s.val (ULift.up 1)) ∈ zq7 U (a + 1)
        have hgen : (zq32 X).hom a (a + 1)
            (zq1 s.val (ULift.up 1)) =
          zq9 a (a + 1) s.val
            (zq15 (zq6 a) (a + 1)
              (Finsupp.single (zq11 a) 1)) := by
          let Q (t : C(zq4 a, X)) :=
            zq9 a (a + 1) t
              (zq15 (zq6 a) (a + 1)
                (Finsupp.single (zq11 a) 1))
          let : MulAction Int ((zq2 X).X (a + 1)) :=
            ((zq2 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [zq32, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (zq2 X).X (a + 1)) Int
            (fun t : C(zq4 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (zq2 X).X (a + 1)) (Q t)))
            (zq12 X a (zq1 s.val (ULift.up 1))) = Q s.val
          rw [zq19, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((zq2 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact zq69 U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(zq32 X).zero a b hab]
      exact (zq7 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (zq32 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem zq54 (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (zq2 X).X n) :
    ∃ k : Nat, (zq47 X k).f n c ∈ zq7 U n := by
  let S : CategoryTheory.End (zq2 X) :=
    CategoryTheory.End.of (zq14 X)
  have hS (m : Nat) (s : C(zq4 m, X)) :
      (zq14 X).f m (zq1 s (ULift.up 1)) =
        zq9 m m s
          (zq5 (zq6 m) (m + 1)
            (Finsupp.single (zq11 m) 1)) := by
    let Q (t : C(zq4 m, X)) :=
      zq9 m m t
        (zq5 (zq6 m) (m + 1)
          (Finsupp.single (zq11 m) 1))
    let : MulAction Int ((zq2 X).X m) :=
      ((zq2 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq2 X).X m) Int
      (fun t : C(zq4 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq2 X).X m) (Q t)))
      (zq12 X m (zq1 s (ULift.up 1))) = Q s
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zq2 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(zq4 d, X))
      (b : zq13 (zq4 d) (m + 1)) :
      (zq14 X).f m (zq9 d m s b) =
        zq9 d m s
          (zq5 (zq6 d) (m + 1) b) := by
    have he : ((zq14 X).f m).hom.comp
          (zq9 d m s) =
        (zq9 d m s).comp
          (zq5 (zq6 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (zq14 X).f m
          (zq9 d m s (Finsupp.single w 1)) =
        zq9 d m s
          (zq5 (zq6 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → zq4 m) :
          zq8 w (zq6 m k v) =
            zq6 d k (zq8 w ∘ v) :=
        zq45 w v
      have hvertex : zq8 w ∘ zq11 m = w := by
        funext i
        exact zq41 w i
      rw [zq23, one_smul, hS,
        zq49,
        zq50 (zq6 m)
          (zq6 d) (zq8 w) hb,
        zq25, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(zq4 d, X))
      (b : zq13 (zq4 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (zq9 d m s b) =
        zq9 d m s
          ((zq5 (zq6 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (zq14 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (zq9 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (zq2 X).X m)
      (hb : b ∈ zq7 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ zq7 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zq75 U m _ ih
  have hgen (s : C(zq4 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (zq1 s (ULift.up 1)) ∈ zq7 U n := by
    cases n with
    | zero =>
        have hx : s (zq11 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : zq42 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (zq11 0 0)] using hi
        refine ⟨0, ?_⟩
        change zq1 s (ULift.up 1) ∈ zq7 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (zq4 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (zq5 (zq6 (m + 1))
          (m + 2) ^ r) (Finsupp.single (zq11 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (zq11 (m + 1) i)
              (zq11 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (zq11 (m + 1) i).property
            (zq11 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → zq4 (m + 1)) (hw : w ∈ b.support) :
            zq42 U (s.comp (zq8 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (zq11 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (zq8 w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (zq11 (m + 1) 0)
          rw [zq41] at hd
          exact hd.trans_lt hr
        have hbase : zq9 (m + 1) (m + 1) s
            (Finsupp.single (zq11 (m + 1)) 1) =
              zq1 s (ULift.up 1) := by
          rw [zq23, one_smul,
            zq36, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change zq9 (m + 1) (m + 1) s b ∈ zq7 U (m + 1)
        rw [← Finsupp.sum_single b]
        change zq9 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ zq7 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [zq23]
        apply (zq7 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (zq12 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ zq7 U n
  rw [zq56 n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := zq12 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (zq1 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (zq7 U n).toAddSubgroup.zsmul_mem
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

private theorem integralHomologyπ_eq_zero_iff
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

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (zq2 X).X n)
    (hc : (zq2 X).d n (n - 1) c = 0)
    (hsmall : c ∈ zq7 U n)
    (b : (zq2 X).X (n + 1))
    (hb : (zq2 X).d (n + 1) n b = c) :
    ∃ b' : (zq2 X).X (n + 1),
      b' ∈ zq7 U (n + 1) ∧
      (zq2 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := zq54 U hU hcover (n + 1) b
  let K := zq2 X
  let S := zq47 X k
  let H := zq44 X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (zq7 U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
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
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zq17 U) n) := by
  let K := zq2 X
  let L := zq31 U
  let f := zq17 U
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
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := zq54 U hU hcover n (K.iCycles n z)
    let S := zq47 X k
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
        (zq44 X k).homologyMap_eq n |>.symm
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
theorem zq55
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (zq17 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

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

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (zq2 A).X n)
    (hc : c ∈ zq7 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (zq10 A).f n c ∈ zq7 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : zq7 V n ≤
      (zq7 U n).comap ((zq10 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (zq51 s.val v)
    change (zq10 A).f n (zq1 s.val (ULift.up 1)) =
      zq1 (v.comp s.val) (ULift.up 1) at he
    change (zq10 A).f n (zq1 s.val (ULift.up 1))
      ∈ zq7 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def zq27 (U : I → Set X) (A : Set X) :
    zq31 (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      zq31 U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (zq7 V n) := (zq7 V n).module
    letI : Module Int (zq7 U n) := (zq7 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zq7 U n)
      (((zq10 A).f n).hom.domRestrict (zq7 V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((zq10 A).comm i j)

theorem zq34 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zq27 U A ) ( zq17 U)) =
      (CategoryStruct.comp (zq17 (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        zq10 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (zq27 U A) := by
  let : Mono (zq10 A) := zq74 A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((zq10 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev zq73 (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zq27 U A)

abbrev zq64 (U : I → Set X) (A : Set X) :
    zq31 U ⟶ zq73 U A :=
  cokernel.π (zq27 U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def zq35 (U : I → Set X) (A : Set X) :
    zq73 U A ⟶ zq37 A :=
  cokernel.map (zq27 U A) (zq10 A)
    (zq17 (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (zq17 U) (zq34 U A)

theorem zq46 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zq64 U A ) ( zq35 U A)) =
      (CategoryStruct.comp (zq17 U ) ( zq26 A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (zq35 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (zq27 U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ zq78 A :=
    { τ₁ := zq17 V
      τ₂ := zq17 U
      τ₃ := zq35 U A
      comm₁₂ := zq34 U A
      comm₂₃ := (zq46 U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (zq55 V hV hcoverV)
    (zq55 U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zq35 U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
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

private theorem integralCokernelMap_isIso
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
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (zq65 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := zq17 UA
  let jB := zq17 UB
  let j := zq17 U
  let : IsIso jA := zq48 UA true hUA
  let : IsIso jB := zq48 UB false hUB
  let f := zq10 AB
  let g := zq27 U A
  let q := (CategoryStruct.comp (inv jB ) ( zq27 U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := zq20.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( zq10 A)) :=
    zq34 U A
  have hq : (CategoryStruct.comp (q ) ( j)) = zq10 B := by
    dsimp only [q]
    rw [Category.assoc, zq34 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( zq10 B)) = (CategoryStruct.comp (t ) ( zq10 A)) := by
    change (CategoryStruct.comp (zq20.map _ ) ( zq20.map _)) =
      (CategoryStruct.comp (zq20.map _ ) ( zq20.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := integralSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (zq2 B).X m) :
      j.f m (q.f m b) = (zq10 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (zq31 UA).X m) :
      j.f m (g.f m a') = (zq10 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (zq31 U).X m) :
      ∃ (b : (zq2 B).X m) (c : (zq31 UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((zq10 A).f m).hom ⊔
        LinearMap.range ((zq10 B).f m).hom := by
      rw [← integralSmallChains_two_eq_sup A B m]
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
  have hinter (m : Nat) (b : (zq2 B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (integralSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := integralCokernelMap_isIso f g p q w hspan hinter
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
  let c := zq35 U A
  have hr : (CategoryStruct.comp (zq26 AB ) ( r)) = (CategoryStruct.comp (q ) ( zq64 U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = zq65
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (zq26 AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      zq46, ← Category.assoc, hq]
    exact (zq67
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology
end 

end FzIntegralExcision

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
section
namespace IntegralComparison
abbrev U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
abbrev R := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev coeff : U.obj R ≅ AddCommGrpCat.of ℤ := (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso

def freeIso : sigmaConst.{0}.obj (U.obj R) ≅ sigmaConst.obj R ⋙ U := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso U (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (CategoryStruct.comp (Sigma.ι _ i) (CategoryStruct.comp (Sigma.map' f (fun _ => 𝟙 _))
    (sigmaComparison U (fun _ : J => R)))) = CategoryStruct.comp (Sigma.ι _ i)
    (CategoryStruct.comp (sigmaComparison U (fun _ : I => R)) (U.map (Sigma.map' f (fun _ => 𝟙 _))))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← U.map_comp, Sigma.ι_comp_map', Category.id_comp]

end IntegralComparison
end 

end CoeffBridge

noncomputable section RelBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
section
namespace IntegralComparison
abbrev J := U.mapHomologicalComplex (ComplexShape.down ℕ)
abbrev absZ := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)

def zq76 : absZ ≅ zq20 ⋙ J := by
  let w := (SimplicialObject.whiskering (Type 0) AddCommGrpCat).mapIso freeIso
  let u := Functor.isoWhiskerLeft TopCat.toSSet (Functor.isoWhiskerRight w (alternatingFaceMapComplex _))
  let v := TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)
  let b := Functor.isoWhiskerLeft v (eqToIso (map_alternatingFaceMapComplex U)).symm
  exact (singularChainComplexFunctor AddCommGrpCat).mapIso coeff.symm ≪≫ u ≪≫ b

abbrev sub {X : Type} [TopologicalSpace X] (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def zq79 {X : Type} [TopologicalSpace X] (A : Set X) :
    cokernel (absZ.map (sub A)) ≅ J.obj (zq37 A) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  exact cokernel.mapIso _ (J.map (zq10 A)) (zq76.app (TopCat.of A))
    (zq76.app (TopCat.of X)) (zq76.hom.naturality (sub A)) ≪≫ (PreservesCokernel.iso J _).symm

lemma pairIso_π {X : Type} [TopologicalSpace X] (A : Set X) :
    CategoryStruct.comp (cokernel.π (absZ.map (sub A))) (zq79 A).hom =
    CategoryStruct.comp (zq76.app (TopCat.of X)).hom (J.map (zq26 A)) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  let i := absZ.map (sub A)
  let j := J.map (zq10 A)
  let a := (zq76.app (TopCat.of A)).hom
  let b := (zq76.app (TopCat.of X)).hom
  have comm : CategoryStruct.comp i b = CategoryStruct.comp a j := zq76.hom.naturality (sub A)
  change CategoryStruct.comp (cokernel.π i) (CategoryStruct.comp (cokernel.map i j a b comm)
    (PreservesCokernel.iso J (zq10 A)).inv) = _
  have eq : CategoryStruct.comp (cokernel.π i) (cokernel.map i j a b comm) =
    CategoryStruct.comp b (cokernel.π j) := cokernel.π_desc _ _ _
  rw [←Category.assoc,eq,Category.assoc,PreservesCokernel.iso_inv]
  exact congrArg (CategoryStruct.comp b) (π_comp_cokernelComparison (zq10 A) J)

lemma pair_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : TopCat.of X ⟶ TopCat.of Y)
    (g : cokernel (absZ.map (sub A)) ⟶ cokernel (absZ.map (sub B)))
    (v : zq37 A ⟶ zq37 B)
    (hg : CategoryStruct.comp (cokernel.π _) g = CategoryStruct.comp (absZ.map f) (cokernel.π _))
    (hv : CategoryStruct.comp (zq26 A) v =
      CategoryStruct.comp (zq20.map f) (zq26 B)) :
    CategoryStruct.comp g (zq79 B).hom = CategoryStruct.comp (zq79 A).hom (J.map v) := by
  have hn : CategoryStruct.comp (absZ.map f) (zq76.app _).hom =
    CategoryStruct.comp (zq76.app _).hom (J.map (zq20.map f)) :=
    zq76.hom.naturality f
  apply (cancel_epi (cokernel.π (absZ.map (sub A)))).mp
  rw [←Category.assoc,hg,Category.assoc,pairIso_π,←Category.assoc,hn,Category.assoc,←J.map_comp,←hv,J.map_comp]
  rw [←Category.assoc (cokernel.π _),pairIso_π,Category.assoc]

end IntegralComparison
end 

end RelBridge

noncomputable section AbExcision

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
open IntegralComparison
section
namespace IntegralComparison

theorem cover_excision {X : Type} [TopologicalSpace X] (A B : Set X) (n : Nat)
    (hA : IsOpen A) (hB : IsOpen B) (cover : A ∪ B = Set.univ)
    (g : cokernel (absZ.map (sub ((Subtype.val : B → X) ⁻¹' A))) ⟶ cokernel (absZ.map (sub A)))
    (hg : CategoryStruct.comp (cokernel.π _) g =
      CategoryStruct.comp (absZ.map (sub B)) (cokernel.π _)) : IsIso (homologyMap g n) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let v := zq65 (sub B).hom (A := AB) (B := A) (fun _ h => h)
  have hv : CategoryStruct.comp (zq26 AB) v =
    CategoryStruct.comp (zq20.map (sub B)) (zq26 A) :=
    zq67 _ _
  have h := pair_natural (A := AB) (B := A) (sub B) g v hg hv
  letI : QuasiIsoAt v n := (quasiIsoAt_iff_isIso_homologyMap v n).mpr
    (integral_open_cover_excision A B hA hB cover n)
  letI : QuasiIsoAt (J.map v) n := quasiIsoAt_map_of_preservesHomology v U n
  apply (quasiIsoAt_iff_isIso_homologyMap g n).mp
  apply (quasiIsoAt_iff_comp_right g (zq79 A).hom n).mp
  rw [h]
  infer_instance

end IntegralComparison
end

end AbExcision

noncomputable section PushMiddle

open CategoryTheory Limits HomologicalComplex ComposableArrows Abelian HomologySequence

section
namespace IntegralComparison

/-- Apply the four lemma in adjacent degrees. At degree zero the projection
onto relative homology is an epimorphism because chains have no negative degree. -/
lemma middle_isIso_homology
    {S T : ShortComplex (ChainComplex AddCommGrpCat ℕ)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : ∀ n, IsIso (homologyMap φ.τ₁ n))
    (h₃ : ∀ n, IsIso (homologyMap φ.τ₃ n)) (n : ℕ) :
    IsIso (homologyMap φ.τ₂ n) := by
  have monoAt (k : ℕ) : Mono (homologyMap φ.τ₂ k) := by
    letI := h₃ (k + 1)
    letI := h₁ k
    letI := h₃ k
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT (k+1) k rfl))
      (composableArrows₅_exact hS (k+1) k rfl).δ₀.δ₀
      (composableArrows₅_exact hT (k+1) k rfl).δ₀.δ₀
    · exact IsIso.epi_of_iso (homologyMap φ.τ₃ (k+1))
    · exact IsIso.mono_of_iso (homologyMap φ.τ₁ k)
    · exact IsIso.mono_of_iso (homologyMap φ.τ₃ k)
  have epiAt (k : ℕ) : Epi (homologyMap φ.τ₂ k) := by
    cases k with
    | zero =>
      letI := h₁ 0
      letI := h₃ 0
      haveI := hS.epi_g
      apply epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ 0)
        (composableArrows₂_exact hT 0)
      · apply epi_homologyMap_of_epi_of_not_rel S.g 0
        intro j hj
        change j + 1 = 0 at hj
        omega
      · exact IsIso.epi_of_iso (homologyMap φ.τ₁ 0)
      · exact IsIso.epi_of_iso (homologyMap φ.τ₃ 0)
    | succ k =>
      letI := h₁ (k+1)
      letI := h₃ (k+1)
      letI := h₁ k
      apply epi_of_epi_of_epi_of_mono
        ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT (k+1) k rfl))
        (composableArrows₅_exact hS (k+1) k rfl).δlast.δlast
        (composableArrows₅_exact hT (k+1) k rfl).δlast.δlast
      · exact IsIso.epi_of_iso (homologyMap φ.τ₁ (k+1))
      · exact IsIso.epi_of_iso (homologyMap φ.τ₃ (k+1))
      · exact IsIso.mono_of_iso (homologyMap φ.τ₁ k)
  letI := monoAt n
  letI := epiAt n
  exact isIso_of_mono_of_epi _

end IntegralComparison
end

end PushMiddle

open CategoryTheory Limits AlgebraicTopology HomologicalComplex IntegralComparison

/-
The pushout square and its cokernel comparison are adapted from @senamakel,
open-math-agents PR 5321. Relative excision supplies the isomorphism on the
quotient complexes after passing to homology. The two exact sequences then
identify the map on the middle terms as an isomorphism in each degree.
-/
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro X _ A B hA hB hcover
  dsimp only
  intro n
  let C := (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj
    (AddCommGrpCat.of ℤ)
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let iAB := C.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of AB ⟶ TopCat.of B)
  let iAA := C.map (TopCat.ofHom ⟨fun x : AB => (⟨x.val, x.property⟩ : A),
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      TopCat.of AB ⟶ TopCat.of A)
  let iA := C.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of A ⟶ TopCat.of X)
  let iB := C.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of B ⟶ TopCat.of X)
  let P := pushout iAB iAA
  have sq : CategoryStruct.comp iAB iB = CategoryStruct.comp iAA iA := by
    dsimp only [iAB, iB, iAA, iA]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  let q := pushout.desc iB iA sq
  let r := pushout.inr iAB iAA
  have hiAB : Mono iAB := by
    let k : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of AB ⟶ TopCat.of B) :=
      (TopCat.mono_iff_injective _).mpr Subtype.val_injective
    dsimp only [iAB]
    infer_instance
  letI : Mono iAB := hiAB
  have hr : Mono r := by infer_instance
  have hiA : Mono iA := by
    let k : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of A ⟶ TopCat.of X) :=
      (TopCat.mono_iff_injective _).mpr Subtype.val_injective
    dsimp only [iA]
    infer_instance
  letI : Mono iA := hiA
  have w : CategoryStruct.comp iAB iB = CategoryStruct.comp iAA iA :=
    sq
  have w' : CategoryStruct.comp r q = iA := pushout.inr_desc _ _ _
  let u := cokernel.map iAB r iAA (pushout.inl iAB iAA) pushout.condition
  have hu : IsIso u := CategoryTheory.Limits.isIso_cokernel_map_of_isPushout
    (CategoryTheory.IsPushout.of_isColimit (pushoutIsPushout iAB iAA))
  have hdesc : CategoryStruct.comp (pushout.inl iAB iAA) q = iB := by
    dsimp only [q]
    exact pushout.inl_desc iB iA (sq)
  let v := cokernel.map iAB iA iAA iB w
  have hv : v = CategoryStruct.comp u (cokernel.map r iA (𝟙 _) q w') := by
    apply (cancel_epi (cokernel.π iAB)).mp
    simp [u, v] <;> rw [← Category.assoc, hdesc]
  letI : IsIso u := hu
  let t := cokernel.map r iA (𝟙 _) q w'
  have ht (k : ℕ) : IsIso (homologyMap t k) := by
    have hvk : IsIso (homologyMap v k) :=
      cover_excision A B k hA hB hcover v (cokernel.π_desc _ _ _)
    rw [hv, homologyMap_comp] at hvk
    exact IsIso.of_isIso_comp_left (homologyMap u k) (homologyMap t k)
  let S := ShortComplex.cokernelSequence r
  let T := ShortComplex.cokernelSequence iA
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact r, mono_f := hr }
  have hT : T.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact iA, mono_f := hiA }
  let φ : S ⟶ T := ShortComplex.homMk (𝟙 _) q t
    (by change CategoryStruct.comp (𝟙 _) iA = CategoryStruct.comp r q; simpa using w'.symm)
    (by change CategoryStruct.comp q (cokernel.π iA) = CategoryStruct.comp (cokernel.π r) t
        exact (cokernel.π_desc _ _ _).symm)
  apply middle_isIso_homology φ hS hT _ ht n
  intro k
  change IsIso (homologyMap (𝟙 _) k)
  rw [homologyMap_id]
  infer_instance
