import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-! Integral singular excision, adapted from the PoincareLib contributors,
frenzymath/Poincare-Conjecture at 432c38f2aa5a30efb13871292d17b4a3309a496a, Apache-2.0.
Original code by the LehengChen/PoincareConjecture contributors at 60de1a94ca7038d04ed123b490a3229f8aa5fa75. Copyright (c) 2026 The PoincareLib contributors.
The module-valued construction follows the port by Marcus Buffett in open-math-agents PR 5271.
The new natural comparison transports relative chains and homology through the forgetful functor. -/

/-
Poincare Conjecture

This distribution contains adapted portions of external Lean developments.
The following notices apply to those portions, not to the entire project.
See PoincareConjecture/MODIFICATIONS.md and the per-file source notices for
the scope of adaptations, authorship, comparison revisions, and changes.

DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

DeGiorgi (including material incorporated through DifferentialGeometry)
Copyright 2026 Scott Armstrong and Julia Kempe

TauCeti (individual file notices determine which notice applies)
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.

ClassificationOfSurfaces
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.

Mathlib adaptations
Copyright (c) 2025 Yizheng Zhu. All rights reserved.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.

These sources are distributed under Apache-2.0. Verbatim source licenses and
the DifferentialGeometry NOTICE are retained in
archive/PoincareConjecture/provenance/2026-09-29/licenses/.

-/



noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev zq98 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev zq88 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    zq98

abbrev zq101 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  zq88.obj (TopCat.of X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zq85 (A : Set X) : zq101 A ⟶ zq101 X :=
  zq88.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem zq61 (A : Set X) : Mono (zq85 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (zq88.map i)
  infer_instance

abbrev zq86 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zq85 A)

abbrev zq69 (A : Set X) :
    zq101 X ⟶ zq86 A :=
  cokernel.π (zq85 A)

def zq95 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : zq86 A ⟶ zq86 B :=
  cokernel.map (zq85 A) (zq85 B)
    (zq88.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (zq88.map (TopCat.ofHom f)) (by
      simp only [zq85, ← Functor.map_comp]
      rfl)

theorem zq45 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (zq69 A ) ( zq95 f hf)) =
      (CategoryStruct.comp (zq88.map (TopCat.ofHom f) ) ( zq69 B)) :=
  cokernel.π_desc _ _ _

abbrev zq92 (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (zq85 A)

theorem zq34 (A : Set X) :
    (zq92 A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (zq85 A)
  mono_f := zq61 A

end Poincare.Topology

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev zq100 (n : Nat) := stdSimplex Real (Fin (n + 1))

def zq96 (n : Nat) (i : Fin (n + 2)) :
    C(zq100 n, zq100 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def zq75 {n : Nat} (s : C(zq100 n, X)) :
    zq98.{u} ⟶ (zq101 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def zq81 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (zq101 X).X n ≃ₗ[Int]
      (C(zq100 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan zq98 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem zq19 {n : Nat}
    (s : C(zq100 n, X)) (a : ULift.{u} Int) :
    zq81 X n (zq75 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan zq98 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan zq98 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (zq75 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (zq75 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem zq21 {n : Nat}
    (s : C(zq100 (n + 1), X)) :
    (CategoryStruct.comp (zq75 s ) ( (zq101 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        zq75 (s.comp (zq96 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex zq98).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (zq96 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := zq98) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (zq96 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem zq51 {n : Nat}
    (s : C(zq100 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (zq75 s ) (
      (zq88.map (TopCat.ofHom f)).f n)) =
        zq75 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zq98).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem zq57 (A : Set X) (n : Nat)
    (c : (zq101 X).X n) :
    c ∈ LinearMap.range ((zq85 A).f n).hom ↔
      ∀ s ∈ (zq81 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(zq100 n, A) → C(zq100 n, X) := fun s => v.comp s
  let i := (zq85 A).f n
  let EA := zq81 A n
  let EX := zq81 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(zq100 n, X) => k z) h
  have hgen (s : C(zq100 n, A)) :
      (CategoryStruct.comp (zq75 s ) ( i)) = zq75 (f s) :=
    zq51 s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = zq75 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (zq19 s a).symm
    have hg : i (zq75 s a) = zq75 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, zq19, Finsupp.mapDomain_single]
  have happ (a : (zq101 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(zq100 n, X)) :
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

theorem zq14 (n : Nat)
    (c : (zq101 X).X n) :
    c = ∑ s ∈ (zq81 X n c).support,
      zq75 s (zq81 X n c s) := by
  apply (zq81 X n).injective
  simp only [map_sum]
  calc
    zq81 X n c =
        ∑ s ∈ (zq81 X n c).support,
          Finsupp.single s (zq81 X n c s) :=
      (Finsupp.sum_single (zq81 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (zq19 s _).symm

end Poincare.Topology

end FzIntegralChainCoordinates

noncomputable section FzIntegralHomologyZero

/-!
# The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

end Poincare.Topology

end FzIntegralHomologyZero

noncomputable section FzIntegralZeroSphere

/-!
# The integral reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

end Poincare.Topology

end FzIntegralZeroSphere

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def zq93 (U : I → Set X) {n : Nat}
    (s : C(zq100 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def zq94 (U : I → Set X) (n : Nat) :
    Submodule Int ((zq101 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(zq100 n, X) //
    zq93 U s} => zq75 s.val (ULift.up 1)))

def zq76 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : zq94 U i) :
      (zq101 X).d i j c.val ∈ zq94 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : zq94 U (j + 1) ≤
          (zq94 U j).comap ((zq101 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zq101 X).d (j + 1) j
          (zq75 s.val (ULift.up 1)) ∈ zq94 U j
        let ev : (zq98.{u} ⟶ (zq101 X).X j) →+
            (zq101 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (zq21 s.val)
        rw [map_sum] at he
        change (zq101 X).d (j + 1) j
          (zq75 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (zq94 U j).toAddSubgroup.zsmul_mem
        change zq75 (s.val.comp (zq96 j k))
          (ULift.up 1) ∈ zq94 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (zq96 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨zq96 j k z, rfl⟩
      exact hle c.property
    · rw [(zq101 X).shape i j hij]
      exact (zq94 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (zq94 U n) := (zq94 U n).module
    ModuleCat.of Int (zq94 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (zq94 U i) := (zq94 U i).module
    letI : Module Int (zq94 U j) := (zq94 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zq94 U j)
      (((zq101 X).d i j).hom.domRestrict (zq94 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zq101 X).d i j c.val = 0
    rw [(zq101 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zq101 X).d j k ((zq101 X).d i j c.val) = 0
    exact congrArg (fun f : (zq101 X).X i ⟶ (zq101 X).X k =>
      f c.val) ((zq101 X).d_comp_d i j k)

def zq62 (U : I → Set X) :
    zq76 U ⟶ zq101 X where
  f n := by
    letI : Module Int (zq94 U n) := (zq94 U n).module
    exact ModuleCat.ofHom (zq94 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem zq27 (U : I → Set X) :
    Mono (zq62 U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem zq54 (f : C(X, Y)) (n : Nat)
    (c : (zq101 X).X n) :
    zq81 Y n ((zq88.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (zq81 X n c) := by
  let EX := zq81 X n
  let EY := zq81 Y n
  let q := (zq88.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = zq75 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (zq19 s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (zq75 s a) = zq75 (f.comp s) a :=
      congrArg (fun k => k a) (zq51 s f)
    rw [hq, zq19, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem zq17 (U : I → Set X) {n : Nat}
    (s : C(zq100 n, X)) (hs : zq93 U s)
    (a : ULift.{u} Int) : zq75 s a ∈ zq94 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (zq94 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem zq40 (U : I → Set X) (n : Nat)
    (c : (zq101 X).X n)
    (hc : ∀ s ∈ (zq81 X n c).support, zq93 U s) :
    c ∈ zq94 U n := by
  rw [zq14 n c]
  apply Submodule.sum_mem
  intro s hs
  exact zq17 U s (hc s hs) _

theorem zq18 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : zq94 U n = ⊤ := by
  apply top_unique
  intro c _
  apply zq40 U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem zq4 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (zq62 U) := by
  have hdeg (n : Nat) : IsIso ((zq62 U).f n) := by
    let : Mono ((zq62 U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((zq62 U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [zq18 U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem zq11 (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((zq85 A).f n).hom ≤ zq94 U n := by
  rintro _ ⟨c, rfl⟩
  apply zq40
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := zq54 v n c
  change zq81 X n ((zq85 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem zq7 (A : Set X) {n : Nat}
    (s : C(zq100 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    zq75 s a ∈ LinearMap.range ((zq85 A).f n).hom := by
  classical
  apply (zq57 A n _).mpr
  rw [zq19]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem zq10 (A B : Set X) (n : Nat)
    (c : (zq101 B).X n) :
    (zq85 B).f n c ∈ LinearMap.range ((zq85 A).f n).hom ↔
      c ∈ LinearMap.range
        ((zq85 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(zq100 n, B) → C(zq100 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(zq100 n, X) => q z) h
  rw [zq57, zq57]
  have hcoord := zq54 v n c
  change zq81 X n ((zq85 B).f n c) =
    Finsupp.mapDomain g (zq81 B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (zq81 B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (zq81 B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem zq41 (A B : Set X) (n : Nat) :
    zq94 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((zq85 A).f n).hom ⊔
        LinearMap.range ((zq85 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (zq7 B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (zq7 A s.val hb _)
  · apply sup_le
    · exact zq11 _ A true (fun _ h => h) n
    · exact zq11 _ B false (fun _ h => h) n

end Poincare.Topology

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev zq89 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def zq82 (V : Type u) (k : Nat) :
    zq89 V (k + 1) →ₗ[Int] zq89 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def zq97 {V : Type u} (k : Nat) (b : V) :
    zq89 V k →ₗ[Int] zq89 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def zq99 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    zq89 V k →ₗ[Int] zq89 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem zq42 {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    zq82 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [zq82, Finsupp.lmapDomain_apply]

theorem zq66 {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    zq97 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [zq97, Finsupp.lmapDomain_apply]

theorem zq70 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    zq99 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [zq99, Finsupp.lmapDomain_apply]

theorem zq25 {V : Type u} (b : V)
    (c : zq89 V 0) :
    zq82 V 0 (zq97 0 b c) = c := by
  have h : (zq82 V 0).comp (zq97 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change zq82 V 0 (zq97 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [zq66, zq42, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem zq24 {V : Type u} (k : Nat) (b : V)
    (c : zq89 V (k + 1)) :
    zq82 V (k + 1) (zq97 (k + 1) b c) =
      c - zq97 k b (zq82 V k c) := by
  have h : (zq82 V (k + 1)).comp (zq97 (k + 1) b) =
      LinearMap.id - (zq97 k b).comp (zq82 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq82 V (k + 1)
        (zq97 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - zq97 k b
        (zq82 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [zq66, zq42,
      zq42, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, zq66,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem zq28 {V : Type u} (k : Nat)
    (c : zq89 V (k + 2)) :
    zq82 V k (zq82 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (zq82 V 0).comp (zq82 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zq82 V 0
          (zq82 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zq97 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zq66, Fin.cons_self_tail]
        rw [hv, zq24, map_sub,
          zq25, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq82 V (k + 1)).comp
          (zq82 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change zq82 V (k + 1)
          (zq82 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            zq97 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [zq66, Fin.cons_self_tail]
        rw [hv, zq24, map_sub,
          zq24, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem zq60 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : zq89 V (k + 1)) :
    zq99 k f (zq82 V k c) =
      zq82 W k (zq99 (k + 1) f c) := by
  have h : (zq99 k f).comp (zq82 V k) =
      (zq82 W k).comp (zq99 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq99 k f (zq82 V k (Finsupp.single v a)) =
      zq82 W k (zq99 (k + 1) f (Finsupp.single v a))
    rw [zq42, map_sum, zq70,
      zq42]
    simp only [map_smul, zq70, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem zq83 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : zq89 V k) :
    zq99 (k + 1) f (zq97 k b c) =
      zq97 k (f b) (zq99 k f c) := by
  have h : (zq99 (k + 1) f).comp (zq97 k b) =
      (zq97 k (f b)).comp (zq99 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change zq99 (k + 1) f (zq97 k b (Finsupp.single v a)) =
      zq97 k (f b) (zq99 k f (Finsupp.single v a))
    rw [zq66, zq70,
      zq70, zq66]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


open scoped BigOperators

universe u v

namespace Poincare.Topology

def zq67 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zq89 V k →ₗ[Int] zq89 V k :=
  Nat.rec (motive := fun k => zq89 V k →ₗ[Int] zq89 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zq97 k (b k v)
          (S (zq82 V k (Finsupp.single v 1)))))) k

def zq91 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    zq89 V k →ₗ[Int] zq89 V (k + 1) :=
  Nat.rec (motive := fun k =>
      zq89 V k →ₗ[Int] zq89 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (zq97 (k + 1) (b k v)
          (Finsupp.single v 1 -
            zq67 b (k + 1) (Finsupp.single v 1) -
            T (zq82 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem zq37 :
    zq67 b 0 = LinearMap.id := rfl

theorem zq9 (k : Nat)
    (v : Fin (k + 1) → V) :
    zq67 b (k + 1) (Finsupp.single v 1) =
      zq97 k (b k v)
        (zq67 b k
          (zq82 V k (Finsupp.single v 1))) := by
  simp [zq67, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq72 : zq91 b 0 = 0 := rfl

theorem zq31 (k : Nat)
    (v : Fin (k + 1) → V) :
    zq91 b (k + 1) (Finsupp.single v 1) =
      zq97 (k + 1) (b k v)
        (Finsupp.single v 1 -
          zq67 b (k + 1) (Finsupp.single v 1) -
          zq91 b k
            (zq82 V k (Finsupp.single v 1))) := by
  simp [zq91, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq39
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zq67 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zq67 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [zq9, zq37]
  change zq97 0 (b 0 v)
    (zq82 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [zq42, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, zq66, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem zq79
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    zq91 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change zq91 b 1 (Finsupp.single v 1) = 0
  rw [zq31, zq39 b hb,
    zq72]
  simp

theorem zq16 (k : Nat)
    (c : zq89 V (k + 1)) :
    zq82 V k (zq67 b (k + 1) c) =
      zq67 b k (zq82 V k c) := by
  induction k with
  | zero =>
      have h : (zq82 V 0).comp (zq67 b 1) =
          (zq67 b 0).comp (zq82 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq82 V 0
          (zq67 b 1 (Finsupp.single v 1)) =
            zq67 b 0
              (zq82 V 0 (Finsupp.single v 1))
        rw [zq9, zq25]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq82 V (k + 1)).comp
          (zq67 b (k + 2)) =
          (zq67 b (k + 1)).comp
            (zq82 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq82 V (k + 1)
          (zq67 b (k + 2) (Finsupp.single v 1)) =
            zq67 b (k + 1)
              (zq82 V (k + 1) (Finsupp.single v 1))
        rw [zq9, zq24,
          ih, zq28, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem zq50 (k : Nat)
    (c : zq89 V (k + 1)) :
    zq82 V (k + 1) (zq91 b (k + 1) c) +
      zq91 b k (zq82 V k c) =
        c - zq67 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (zq82 V 1).comp (zq91 b 1) +
          (zq91 b 0).comp (zq82 V 0) =
          LinearMap.id - zq67 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq82 V 1
            (zq91 b 1 (Finsupp.single v 1)) +
          zq91 b 0 (zq82 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - zq67 b 1 (Finsupp.single v 1)
        rw [zq31, zq72]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : zq82 V 0
            (Finsupp.single v 1 - zq67 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, zq16, zq37]
          exact sub_self _
        rw [zq24, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (zq82 V (k + 2)).comp
          (zq91 b (k + 2)) +
          (zq91 b (k + 1)).comp (zq82 V (k + 1)) =
          LinearMap.id - zq67 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq82 V (k + 2)
            (zq91 b (k + 2) (Finsupp.single v 1)) +
          zq91 b (k + 1)
            (zq82 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - zq67 b (k + 2) (Finsupp.single v 1)
        have ht := ih (zq82 V (k + 1) (Finsupp.single v 1))
        rw [zq28, map_zero, add_zero] at ht
        have hz : zq82 V (k + 1)
            (Finsupp.single v 1 - zq67 b (k + 2) (Finsupp.single v 1) -
              zq91 b (k + 1)
                (zq82 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, zq16, ht, sub_self]
        rw [zq31, zq24,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem zq44 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zq89 V k) :
    zq99 k f (zq67 b k c) =
      zq67 bW k (zq99 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (zq99 (k + 1) f).comp (zq67 b (k + 1)) =
          (zq67 bW (k + 1)).comp (zq99 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq99 (k + 1) f
            (zq67 b (k + 1) (Finsupp.single v 1)) =
          zq67 bW (k + 1)
            (zq99 (k + 1) f (Finsupp.single v 1))
        rw [zq9, zq83, ih,
          zq60, zq70,
          zq9, hb]
      exact LinearMap.congr_fun h c

theorem zq78 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : zq89 V k) :
    zq99 (k + 1) f (zq91 b k c) =
      zq91 bW k (zq99 k f c) := by
  induction k with
  | zero => simp only [zq72, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (zq99 (k + 2) f).comp (zq91 b (k + 1)) =
          (zq91 bW (k + 1)).comp (zq99 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change zq99 (k + 2) f
            (zq91 b (k + 1) (Finsupp.single v 1)) =
          zq91 bW (k + 1)
            (zq99 (k + 1) f (Finsupp.single v 1))
        rw [zq31, zq83,
          (zq99 (k + 1) f).map_sub,
          (zq99 (k + 1) f).map_sub,
          zq70, zq44 b bW f hb,
          ih, zq60, zq70,
          zq31, hb]
      exact LinearMap.congr_fun h c

theorem zq20 (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : zq89 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (zq67 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (zq82 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [zq42] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • zq97 k (b k v)
        (zq67 b k
          (zq82 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (zq67 b k
          (zq82 V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


open scoped BigOperators

namespace Poincare.Topology

def zq84 (n : Nat) : Fin (n + 1) → zq100 n :=
  fun i => stdSimplex.vertex (S := Real) i

def zq73 (d n : Nat)
    (v : Fin (n + 1) → zq100 d) : zq100 d := by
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

def zq90 {d n : Nat}
    (v : Fin (n + 1) → zq100 d) :
    C(zq100 n, zq100 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem zq53 (d n : Nat)
    (v : Fin (n + 1) → zq100 d) :
    (zq73 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem zq49 (d : Nat) (v : Fin 1 → zq100 d) :
    zq73 d 0 v = v 0 := by
  apply Subtype.ext
  simp [zq53]

theorem zq59 {d n : Nat}
    (v : Fin (n + 1) → zq100 d) (x : zq100 n) :
    (zq90 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem zq55 {d n : Nat}
    (v : Fin (n + 1) → zq100 d) (i : Fin (n + 1)) :
    zq90 v (zq84 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [zq90, zq84, stdSimplex.vertex,
    Pi.single_apply]

theorem zq46 (n : Nat) :
    zq90 (zq84 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [zq90, zq84, stdSimplex.vertex,
    Pi.single_apply]

theorem zq68 {d n k : Nat}
    (v : Fin (n + 1) → zq100 d)
    (w : Fin (k + 1) → zq100 n) :
    (zq90 v).comp (zq90 w) =
      zq90 (fun i => zq90 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zq59]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zq30 {d n k : Nat}
    (v : Fin (n + 1) → zq100 d)
    (w : Fin (k + 1) → zq100 n) :
    zq90 v (zq73 n k w) =
      zq73 d k (fun i => zq90 v (w i)) := by
  apply Subtype.ext
  simp only [zq59, zq53]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zq64 {d n : Nat}
    (v : Fin (n + 2) → zq100 d) (i : Fin (n + 2)) :
    (zq90 v).comp (zq96 n i) =
      zq90 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zq59]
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

theorem zq22 {d n : Nat}
    (v : Fin (n + 1) → zq100 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : zq100 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (zq73 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (zq73 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [zq53]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (zq73 d n v).val (v j).val ≤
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
      Metric.closedBall (zq73 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (zq73 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem zq52 {d n : Nat}
    (v : Fin (n + 1) → zq100 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : zq100 n) : dist (zq90 v x)
      (zq90 v y) ≤ D := by
  have _ := hD
  have hmem (z : zq100 n) :
      (zq90 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [zq59]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem zq36 {d n : Nat}
    (v : Fin (n + 1) → zq100 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zq100 d)
    (hw : w ∈ (zq67 (zq73 d)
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
      rw [zq9] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → zq100 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => zq100 d)
            (zq73 d (n + 1) v) t)
        (zq67 (zq73 d) (n + 1)
          (zq82 (zq100 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [zq42, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (zq100 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → zq100 d)
          (hu : Set.range u ⊆ A) : zq73 d m u ∈ A := by
        change (zq73 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [zq53, Finset.smul_sum]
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
        zq20 (zq73 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (zq73 d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        zq22 v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem zq6 {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → zq100 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → zq100 d)
    (hw : w ∈ (((zq67 (zq73 d)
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
      let c := ((zq67 (zq73 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • zq97 n
        (zq73 d n u)
        (zq67 (zq73 d) n
          (zq82 (zq100 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (zq67 (zq73 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [zq9]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := zq36 u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def zq80 (d n : Nat) (s : C(zq100 d, X)) :
    zq89 (zq100 d) (n + 1) →ₗ[Int]
      (zq101 X).X n :=
  letI : MulAction Int ((zq101 X).X n) :=
    ((zq101 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (zq101 X).X n) Int
    (fun v : Fin (n + 1) → zq100 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (zq101 X).X n)
        (zq75 (s.comp (zq90 v)) (ULift.up 1)))

theorem zq35 (d n : Nat)
    (s : C(zq100 d, X))
    (v : Fin (n + 1) → zq100 d) (a : Int) :
    zq80 d n s (Finsupp.single v a) =
      a • zq75 (s.comp (zq90 v)) (ULift.up 1) := by
  simp only [zq80, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((zq101 X).X n).isModule a _

theorem zq23 (d n : Nat)
    (s : C(zq100 d, X))
    (c : zq89 (zq100 d) (n + 2)) :
    (zq101 X).d (n + 1) n (zq80 d (n + 1) s c) =
      zq80 d n s
        (zq82 (zq100 d) (n + 1) c) := by
  have h : ((zq101 X).d (n + 1) n).hom.comp
        (zq80 d (n + 1) s) =
      (zq80 d n s).comp
        (zq82 (zq100 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (zq101 X).d (n + 1) n
        (zq80 d (n + 1) s (Finsupp.single v 1)) =
      zq80 d n s
        (zq82 (zq100 d) (n + 1) (Finsupp.single v 1))
    rw [zq35, one_smul,
      zq42, map_sum]
    simp only [map_zsmul, zq35, one_smul]
    let ev : (zq98.{u} ⟶ (zq101 X).X n) →+
        (zq101 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (zq21 (s.comp (zq90 v)))
    rw [map_sum] at hg
    change (zq101 X).d (n + 1) n
      (zq75 (s.comp (zq90 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (zq101 X).X n => ((-1 : Int) ^ i.val) • x)
    change zq75
        (s.comp ((zq90 v).comp (zq96 n i)))
          (ULift.up 1) =
      zq75 (s.comp (zq90 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [zq64]
  exact LinearMap.congr_fun h c

theorem zq32 {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → zq100 e) (s : C(zq100 e, X))
    (c : zq89 (zq100 d) (n + 1)) :
    zq80 d n (s.comp (zq90 v)) c =
      zq80 e n s
        (zq99 (n + 1) (zq90 v) c) := by
  have h : zq80 d n (s.comp (zq90 v)) =
      (zq80 e n s).comp
        (zq99 (n + 1) (zq90 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change zq80 d n (s.comp (zq90 v))
        (Finsupp.single w a) =
      zq80 e n s
        (zq99 (n + 1) (zq90 v) (Finsupp.single w a))
    rw [zq70, zq35,
      zq35]
    apply congrArg (fun x : (zq101 X).X n => a • x)
    change zq75
        (s.comp ((zq90 v).comp (zq90 w)))
          (ULift.up 1) =
      zq75
        (s.comp (zq90 ((zq90 v) ∘ w))) (ULift.up 1)
    rw [zq68]
    rfl
  exact LinearMap.congr_fun h c

theorem zq47 (U : I → Set X) (d n : Nat)
    (s : C(zq100 d, X)) (hs : zq93 U s)
    (c : zq89 (zq100 d) (n + 1)) :
    zq80 d n s c ∈ zq94 U n := by
  classical
  have hgen (v : Fin (n + 1) → zq100 d) (a : Int) :
      zq80 d n s (Finsupp.single v a) ∈
        zq94 U n := by
    rw [zq35]
    apply (zq94 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (zq90 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨zq90 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change zq80 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ zq94 U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def zq43 (X : Type u) [TopologicalSpace X] :
    zq101 X ⟶ zq101 X := by
  classical
  let R (n : Nat) (s : C(zq100 n, X)) :=
    zq80 n n s
      (zq67 (zq73 n) (n + 1)
        (Finsupp.single (zq84 n) 1))
  let F (n : Nat) : (zq101 X).X n ⟶ (zq101 X).X n :=
    letI : MulAction Int ((zq101 X).X n) :=
      ((zq101 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zq101 X).X n) Int
        (fun s : C(zq100 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq101 X).X n) (R n s))).comp
        (zq81 X n).toLinearMap)
  have hF (n : Nat) (s : C(zq100 n, X)) (a : ULift.{u} Int) :
      F n (zq75 s a) = a.down • R n s := by
    let : MulAction Int ((zq101 X).X n) :=
      ((zq101 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq101 X).X n) Int
      (fun t : C(zq100 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq101 X).X n) (R n t)))
      (zq81 X n (zq75 s a)) = _
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zq101 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(zq100 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zq96 n i)) =
        zq80 (n + 1) n s
          (zq67 (zq73 (n + 1)) (n + 1)
            (Finsupp.single (zq84 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zq84 (n + 1) ∘ i.succAbove
    have hw : zq90 w = zq96 n i := by
      simpa only [w, zq46, ContinuousMap.id_comp] using
        (zq64 (zq84 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zq100 n) :
        zq90 w (zq73 n k v) =
          zq73 (n + 1) k (zq90 w ∘ v) :=
      zq30 w v
    have hvertex : zq90 w ∘ zq84 n = w := by
      funext j
      exact zq55 w j
    dsimp only [R]
    rw [← hw, zq32,
      zq44 (zq73 n)
        (zq73 (n + 1)) (zq90 w) hb,
      zq70, hvertex]
  have hunit (n : Nat) (s : C(zq100 (n + 1), X)) :
      (zq101 X).d (n + 1) n
          (F (n + 1) (zq75 s (ULift.up 1))) =
        F n ((zq101 X).d (n + 1) n
          (zq75 s (ULift.up 1))) := by
    let ev : (zq98.{u} ⟶ (zq101 X).X n) →+
        (zq101 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (zq21 s)
    rw [map_sum] at hd
    change (zq101 X).d (n + 1) n
      (zq75 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [zq23, zq16,
      zq42, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (zq75 (s.comp (zq96 n i)))) =
        R n (s.comp (zq96 n i)) := by
      change F n (zq75 (s.comp (zq96 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (zq101 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (zq75 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (zq101 X).d (j + 1) j))))) =
    (CategoryStruct.comp (zq75 s ) ( ((CategoryStruct.comp ((zq101 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (zq101 X).d (j + 1) j (F (j + 1) (zq75 s a)) =
    F j ((zq101 X).d (j + 1) j (zq75 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (zq101 X).X j => a.down • c) (hunit j s)

def zq77 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (zq101 X)) (zq43 X) := by
  classical
  let R (n : Nat) (s : C(zq100 n, X)) :=
    zq80 n (n + 1) s
      (zq91 (zq73 n) (n + 1)
        (Finsupp.single (zq84 n) 1))
  let T (n : Nat) : (zq101 X).X n ⟶ (zq101 X).X (n + 1) :=
    letI : MulAction Int ((zq101 X).X (n + 1)) :=
      ((zq101 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zq101 X).X (n + 1)) Int
        (fun s : C(zq100 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq101 X).X (n + 1)) (R n s))).comp
        (zq81 X n).toLinearMap)
  let P (i j : Nat) : (zq101 X).X i ⟶ (zq101 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (zq101 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(zq100 n, X)) (a : ULift.{u} Int) :
      T n (zq75 s a) = a.down • R n s := by
    let : MulAction Int ((zq101 X).X (n + 1)) :=
      ((zq101 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq101 X).X (n + 1)) Int
      (fun t : C(zq100 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq101 X).X (n + 1)) (R n t)))
      (zq81 X n (zq75 s a)) = _
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zq101 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(zq100 n, X)) :
      (zq43 X).f n (zq75 s (ULift.up 1)) =
        zq80 n n s
          (zq67 (zq73 n) (n + 1)
            (Finsupp.single (zq84 n) 1)) := by
    let Q (t : C(zq100 n, X)) :=
      zq80 n n t
        (zq67 (zq73 n) (n + 1)
          (Finsupp.single (zq84 n) 1))
    let : MulAction Int ((zq101 X).X n) :=
      ((zq101 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq101 X).X n) Int
      (fun t : C(zq100 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq101 X).X n) (Q t)))
      (zq81 X n (zq75 s (ULift.up 1))) = Q s
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zq101 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(zq100 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (zq96 n i)) =
        zq80 (n + 1) (n + 1) s
          (zq91 (zq73 (n + 1)) (n + 1)
            (Finsupp.single (zq84 (n + 1) ∘ i.succAbove) 1)) := by
    let w := zq84 (n + 1) ∘ i.succAbove
    have hw : zq90 w = zq96 n i := by
      simpa only [w, zq46, ContinuousMap.id_comp] using
        (zq64 (zq84 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → zq100 n) :
        zq90 w (zq73 n k v) =
          zq73 (n + 1) k (zq90 w ∘ v) :=
      zq30 w v
    have hvertex : zq90 w ∘ zq84 n = w := by
      funext j
      exact zq55 w j
    dsimp only [R]
    rw [← hw, zq32,
      zq78 (zq73 n)
        (zq73 (n + 1)) (zq90 w) hb,
      zq70, hvertex]
  have hunit (n : Nat) (s : C(zq100 n, X)) :
      zq75 s (ULift.up 1) =
        (dNext n P + prevD n P + (zq43 X).f n)
          (zq75 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (zq75 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [zq79 _ (zq49 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zq75 s (ULift.up 1) =
          0 + (zq101 X).d 1 0 (T 0 (zq75 s (ULift.up 1))) +
            (zq43 X).f 0 (zq75 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [zq39 _ (zq49 0)]
        simp only [LinearMap.id_apply, zq35,
          one_smul, zq46, ContinuousMap.comp_id]
    | succ n =>
        let ev : (zq98.{u} ⟶ (zq101 X).X n) →+
            (zq101 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (zq21 s)
        rw [map_sum] at hd
        change (zq101 X).d (n + 1) n
          (zq75 s (ULift.up 1)) = _ at hd
        have htd : T n ((zq101 X).d (n + 1) n
            (zq75 s (ULift.up 1))) =
          zq80 (n + 1) (n + 1) s
            (zq91 (zq73 (n + 1)) (n + 1)
              (zq82 (zq100 (n + 1)) (n + 1)
                (Finsupp.single (zq84 (n + 1)) 1))) := by
          rw [hd, map_sum, zq42, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (zq75 (s.comp (zq96 n i)))) =
              R n (s.comp (zq96 n i)) := by
            change T n
              (zq75 (s.comp (zq96 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (zq101 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (zq80 (n + 1) (n + 1) s)
          (zq50 (zq73 (n + 1))
            (n + 1) (Finsupp.single (zq84 (n + 1)) 1))
        rw [map_add, map_sub, zq35, one_smul,
          zq46, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change zq75 s (ULift.up 1) =
          T n ((zq101 X).d (n + 1) n (zq75 s (ULift.up 1))) +
            (zq101 X).d (n + 2) (n + 1)
              (T (n + 1) (zq75 s (ULift.up 1))) +
            (zq43 X).f (n + 1)
              (zq75 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [zq23]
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
    change (CategoryStruct.comp (zq75 s ) ( 𝟙 ((zq101 X).X n))) =
      (CategoryStruct.comp (zq75 s ) (
        (dNext n P + prevD n P + (zq43 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change zq75 s a =
      (dNext n P + prevD n P + (zq43 X).f n)
        (zq75 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (zq101 X).X n => a.down • c) (hunit n s)

def zq65 (X : Type u) [TopologicalSpace X] (k : Nat) :
    zq101 X ⟶ zq101 X :=
  let S : CategoryTheory.End (zq101 X) :=
    CategoryTheory.End.of (zq43 X)
  CategoryTheory.End.asHom (S ^ k)

def zq29 (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (zq101 X)) (zq65 X k) := by
  classical
  let S : CategoryTheory.End (zq101 X) :=
    CategoryTheory.End.of (zq43 X)
  let T := zq77 X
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
  have hc (r i : Nat) : 𝟙 ((zq101 X).X i) =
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

theorem zq74 (U : I → Set X) (n : Nat)
    (c : (zq101 X).X n) (hc : c ∈ zq94 U n) :
    (zq43 X).f n c ∈ zq94 U n := by
  have hle : zq94 U n ≤
      (zq94 U n).comap ((zq43 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (zq43 X).f n
      (zq75 s.val (ULift.up 1)) ∈ zq94 U n
    have hS : (zq43 X).f n
        (zq75 s.val (ULift.up 1)) =
      zq80 n n s.val
        (zq67 (zq73 n) (n + 1)
          (Finsupp.single (zq84 n) 1)) := by
      let Q (t : C(zq100 n, X)) :=
        zq80 n n t
          (zq67 (zq73 n) (n + 1)
            (Finsupp.single (zq84 n) 1))
      let : MulAction Int ((zq101 X).X n) :=
        ((zq101 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (zq101 X).X n) Int
        (fun t : C(zq100 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zq101 X).X n) (Q t)))
        (zq81 X n (zq75 s.val (ULift.up 1))) = Q s.val
      rw [zq19, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((zq101 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact zq47 U n n s.val s.property _
  exact hle hc

theorem zq8 (U : I → Set X) (k i j : Nat)
    (c : (zq101 X).X i) (hc : c ∈ zq94 U i) :
    (zq29 X k).hom i j c ∈ zq94 U j := by
  let S : CategoryTheory.End (zq101 X) :=
    CategoryTheory.End.of (zq43 X)
  have hpow (r n : Nat) (c : (zq101 X).X n)
      (hc : c ∈ zq94 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ zq94 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zq74 U n _ ih
  have hT (a b : Nat) (c : (zq101 X).X a)
      (hc : c ∈ zq94 U a) :
      (zq77 X).hom a b c ∈ zq94 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : zq94 U a ≤ (zq94 U (a + 1)).comap
          ((zq77 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zq77 X).hom a (a + 1)
          (zq75 s.val (ULift.up 1)) ∈ zq94 U (a + 1)
        have hgen : (zq77 X).hom a (a + 1)
            (zq75 s.val (ULift.up 1)) =
          zq80 a (a + 1) s.val
            (zq91 (zq73 a) (a + 1)
              (Finsupp.single (zq84 a) 1)) := by
          let Q (t : C(zq100 a, X)) :=
            zq80 a (a + 1) t
              (zq91 (zq73 a) (a + 1)
                (Finsupp.single (zq84 a) 1))
          let : MulAction Int ((zq101 X).X (a + 1)) :=
            ((zq101 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [zq77, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (zq101 X).X (a + 1)) Int
            (fun t : C(zq100 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (zq101 X).X (a + 1)) (Q t)))
            (zq81 X a (zq75 s.val (ULift.up 1))) = Q s.val
          rw [zq19, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((zq101 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact zq47 U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(zq77 X).zero a b hab]
      exact (zq94 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (zq77 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem zq13 (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (zq101 X).X n) :
    ∃ k : Nat, (zq65 X k).f n c ∈ zq94 U n := by
  let S : CategoryTheory.End (zq101 X) :=
    CategoryTheory.End.of (zq43 X)
  have hS (m : Nat) (s : C(zq100 m, X)) :
      (zq43 X).f m (zq75 s (ULift.up 1)) =
        zq80 m m s
          (zq67 (zq73 m) (m + 1)
            (Finsupp.single (zq84 m) 1)) := by
    let Q (t : C(zq100 m, X)) :=
      zq80 m m t
        (zq67 (zq73 m) (m + 1)
          (Finsupp.single (zq84 m) 1))
    let : MulAction Int ((zq101 X).X m) :=
      ((zq101 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zq101 X).X m) Int
      (fun t : C(zq100 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zq101 X).X m) (Q t)))
      (zq81 X m (zq75 s (ULift.up 1))) = Q s
    rw [zq19, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zq101 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(zq100 d, X))
      (b : zq89 (zq100 d) (m + 1)) :
      (zq43 X).f m (zq80 d m s b) =
        zq80 d m s
          (zq67 (zq73 d) (m + 1) b) := by
    have he : ((zq43 X).f m).hom.comp
          (zq80 d m s) =
        (zq80 d m s).comp
          (zq67 (zq73 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (zq43 X).f m
          (zq80 d m s (Finsupp.single w 1)) =
        zq80 d m s
          (zq67 (zq73 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → zq100 m) :
          zq90 w (zq73 m k v) =
            zq73 d k (zq90 w ∘ v) :=
        zq30 w v
      have hvertex : zq90 w ∘ zq84 m = w := by
        funext i
        exact zq55 w i
      rw [zq35, one_smul, hS,
        zq32,
        zq44 (zq73 m)
          (zq73 d) (zq90 w) hb,
        zq70, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(zq100 d, X))
      (b : zq89 (zq100 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (zq80 d m s b) =
        zq80 d m s
          ((zq67 (zq73 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (zq43 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (zq80 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (zq101 X).X m)
      (hb : b ∈ zq94 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ zq94 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact zq74 U m _ ih
  have hgen (s : C(zq100 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (zq75 s (ULift.up 1)) ∈ zq94 U n := by
    cases n with
    | zero =>
        have hx : s (zq84 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : zq93 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (zq84 0 0)] using hi
        refine ⟨0, ?_⟩
        change zq75 s (ULift.up 1) ∈ zq94 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (zq100 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (zq67 (zq73 (m + 1))
          (m + 2) ^ r) (Finsupp.single (zq84 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (zq84 (m + 1) i)
              (zq84 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (zq84 (m + 1) i).property
            (zq84 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → zq100 (m + 1)) (hw : w ∈ b.support) :
            zq93 U (s.comp (zq90 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              zq6 r (zq84 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (zq90 w z) (w 0) < δ
          have hd := zq52 w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (zq84 (m + 1) 0)
          rw [zq55] at hd
          exact hd.trans_lt hr
        have hbase : zq80 (m + 1) (m + 1) s
            (Finsupp.single (zq84 (m + 1)) 1) =
              zq75 s (ULift.up 1) := by
          rw [zq35, one_smul,
            zq46, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change zq80 (m + 1) (m + 1) s b ∈ zq94 U (m + 1)
        rw [← Finsupp.sum_single b]
        change zq80 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ zq94 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [zq35]
        apply (zq94 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (zq81 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ zq94 U n
  rw [zq14 n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := zq81 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (zq75 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (zq94 U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem zq48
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

private theorem zq87
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (zq101 X).X n)
    (hc : (zq101 X).d n (n - 1) c = 0)
    (hsmall : c ∈ zq94 U n)
    (b : (zq101 X).X (n + 1))
    (hb : (zq101 X).d (n + 1) n b = c) :
    ∃ b' : (zq101 X).X (n + 1),
      b' ∈ zq94 U (n + 1) ∧
      (zq101 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := zq13 U hU hcover (n + 1) b
  let K := zq101 X
  let S := zq65 X k
  let H := zq29 X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (zq94 U (n + 1)).add_mem hk
      (zq8 U k n (n + 1) c hsmall), ?_⟩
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
theorem zq3
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zq62 U) n) := by
  let K := zq101 X
  let L := zq76 U
  let f := zq62 U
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
    obtain ⟨b, hb⟩ := (zq48 K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := zq87 U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (zq48 L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := zq13 U hU hcover n (K.iCycles n z)
    let S := zq65 X k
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
        (zq29 X k).homologyMap_eq n |>.symm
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
theorem zq15
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (zq62 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact zq3 U hU hcover n

end Poincare.Topology

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem zq56 (U : I → Set X) (A : Set X)
    (n : Nat) (c : (zq101 A).X n)
    (hc : c ∈ zq94 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (zq85 A).f n c ∈ zq94 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : zq94 V n ≤
      (zq94 U n).comap ((zq85 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (zq51 s.val v)
    change (zq85 A).f n (zq75 s.val (ULift.up 1)) =
      zq75 (v.comp s.val) (ULift.up 1) at he
    change (zq85 A).f n (zq75 s.val (ULift.up 1))
      ∈ zq94 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def zq58 (U : I → Set X) (A : Set X) :
    zq76 (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      zq76 U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (zq94 V n) := (zq94 V n).module
    letI : Module Int (zq94 U n) := (zq94 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (zq94 U n)
      (((zq85 A).f n).hom.domRestrict (zq94 V n))
      (fun c => zq56 U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((zq85 A).comm i j)

theorem zq12 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zq58 U A ) ( zq62 U)) =
      (CategoryStruct.comp (zq62 (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        zq85 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem zq26 (U : I → Set X) (A : Set X) :
    Mono (zq58 U A) := by
  let : Mono (zq85 A) := zq61 A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((zq85 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev zq63 (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zq58 U A)

abbrev zq38 (U : I → Set X) (A : Set X) :
    zq76 U ⟶ zq63 U A :=
  cokernel.π (zq58 U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def zq33 (U : I → Set X) (A : Set X) :
    zq63 U A ⟶ zq86 A :=
  cokernel.map (zq58 U A) (zq85 A)
    (zq62 (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (zq62 U) (zq12 U A)

theorem zq2 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zq38 U A ) ( zq33 U A)) =
      (CategoryStruct.comp (zq62 U ) ( zq69 A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem zq5
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (zq33 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (zq58 U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := zq26 U A }
  let φ : S ⟶ zq92 A :=
    { τ₁ := zq62 V
      τ₂ := zq62 U
      τ₃ := zq33 U A
      comm₁₂ := zq12 U A
      comm₂₃ := (zq2 U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (zq34 A)
    (zq15 V hV hcoverV)
    (zq15 U hU hcover)

theorem zq1
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zq33 U A) n) := by
  let := zq5 U hU hcover A
  infer_instance

end Poincare.Topology

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem zq71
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
      (zq95 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := zq62 UA
  let jB := zq62 UB
  let j := zq62 U
  let : IsIso jA := zq4 UA true hUA
  let : IsIso jB := zq4 UB false hUB
  let f := zq85 AB
  let g := zq58 U A
  let q := (CategoryStruct.comp (inv jB ) ( zq58 U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := zq88.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( zq85 A)) :=
    zq12 U A
  have hq : (CategoryStruct.comp (q ) ( j)) = zq85 B := by
    dsimp only [q]
    rw [Category.assoc, zq12 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( zq85 B)) = (CategoryStruct.comp (t ) ( zq85 A)) := by
    change (CategoryStruct.comp (zq88.map _ ) ( zq88.map _)) =
      (CategoryStruct.comp (zq88.map _ ) ( zq88.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := zq27 U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (zq101 B).X m) :
      j.f m (q.f m b) = (zq85 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (zq76 UA).X m) :
      j.f m (g.f m a') = (zq85 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (zq76 U).X m) :
      ∃ (b : (zq101 B).X m) (c : (zq76 UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((zq85 A).f m).hom ⊔
        LinearMap.range ((zq85 B).f m).hom := by
      rw [← zq41 A B m]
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
  have hinter (m : Nat) (b : (zq101 B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (zq10 A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := zq71 f g p q w hspan hinter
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
  let c := zq33 U A
  have hr : (CategoryStruct.comp (zq69 AB ) ( r)) = (CategoryStruct.comp (q ) ( zq38 U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = zq95
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (zq69 AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      zq2, ← Category.assoc, hq]
    exact (zq45
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    zq1 U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology

end FzIntegralExcision

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
namespace IntegralComparison
abbrev U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
abbrev R := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev zq106 : U.obj R ≅ AddCommGrpCat.of ℤ := (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso

def zq105 : sigmaConst.{0}.obj (U.obj R) ≅ sigmaConst.obj R ⋙ U := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso U (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (CategoryStruct.comp (Sigma.ι _ i) (CategoryStruct.comp (Sigma.map' f (fun _ => 𝟙 _))
    (sigmaComparison U (fun _ : J => R)))) = CategoryStruct.comp (Sigma.ι _ i)
    (CategoryStruct.comp (sigmaComparison U (fun _ : I => R)) (U.map (Sigma.map' f (fun _ => 𝟙 _))))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← U.map_comp, Sigma.ι_comp_map', Category.id_comp]

abbrev C := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
abbrev D := (singularChainComplexFunctor (ModuleCat ℤ)).obj R
abbrev F := U.mapHomologicalComplex (ComplexShape.down ℕ)

def zq103 : C ≅ D ⋙ F := by
  let e := (SimplicialObject.whiskering _ _).mapIso zq105
  let a := Functor.isoWhiskerLeft TopCat.toSSet
    (Functor.isoWhiskerRight e (alternatingFaceMapComplex AddCommGrpCat))
  let q := Functor.isoWhiskerLeft
    (TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R))
    (eqToIso (map_alternatingFaceMapComplex U)).symm
  exact (singularChainComplexFunctor AddCommGrpCat).mapIso zq106.symm ≪≫ a ≪≫ q

def zq104 : F.mapArrow ⋙ (coker _) ≅ (coker _) ⋙ F := by
  refine NatIso.ofComponents (fun i => (PreservesCokernel.iso F i.hom).symm) ?_
  intro i j s
  exact cokernel_map_comp_cokernelComparison i.hom F j.hom s.left s.right s.w.symm

def zq102 : C.mapArrow ⋙ (coker _) ≅ (D.mapArrow ⋙ (coker _)) ⋙ F :=
  Functor.isoWhiskerRight ((Functor.mapArrowFunctor _ _).mapIso zq103) (coker _) ≪≫
    Functor.isoWhiskerLeft D.mapArrow zq104

theorem relative_transfer {a b : Arrow TopCat.{0}} (f : a ⟶ b) (n : ℕ)
    (h : IsIso (HomologicalComplex.homologyMap ((D.mapArrow ⋙ (coker _)).map f) n)) :
    IsIso (HomologicalComplex.homologyMap ((C.mapArrow ⋙ (coker _)).map f) n) := by
  let e := Functor.isoWhiskerRight zq102 (HomologicalComplex.homologyFunctor _ _ n)
  apply (NatIso.isIso_map_iff e f).mpr
  let : QuasiIsoAt ((D.mapArrow ⋙ (coker _)).map f) n :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mpr h
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    (HomologicalComplex.quasiIsoAt_map_of_preservesHomology ((D.mapArrow ⋙ (coker _)).map f) U n)

end IntegralComparison
end CoeffBridge

open CategoryTheory Limits Poincare.Topology
open scoped ContinuousMap

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro X space A B n hA hB cover
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let i : TopCat.of AB ⟶ TopCat.of B := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : TopCat.of A ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let f : TopCat.of AB ⟶ TopCat.of A := TopCat.ofHom ⟨fun x => ⟨x.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let g : TopCat.of B ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let s : Arrow.mk i ⟶ Arrow.mk j := Arrow.homMk' f g (by rfl)
  exact IntegralComparison.relative_transfer s n (integral_open_cover_excision A B hA hB cover n)
