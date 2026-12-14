import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Open-cover excision in relative integral singular homology.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and proves a natural comparison for relative chains and the induced maps on homology.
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

abbrev q27 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev q19 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    q27

abbrev q1 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  q19.obj (TopCat.of X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def q9 (A : Set X) : q1 A ⟶ q1 X :=
  q19.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem q74 (A : Set X) : Mono (q9 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (q19.map i)
  infer_instance

abbrev q36 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (q9 A)

abbrev q25 (A : Set X) :
    q1 X ⟶ q36 A :=
  cokernel.π (q9 A)

def q65 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : q36 A ⟶ q36 B :=
  cokernel.map (q9 A) (q9 B)
    (q19.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (q19.map (TopCat.ofHom f)) (by
      simp only [q9, ← Functor.map_comp]
      rfl)

theorem q68 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (q25 A ) ( q65 f hf)) =
      (CategoryStruct.comp (q19.map (TopCat.ofHom f) ) ( q25 B)) :=
  cokernel.π_desc _ _ _

abbrev q92 (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (q9 A)

theorem q90 (A : Set X) :
    (q92 A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (q9 A)
  mono_f := q74 A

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

abbrev q3 (n : Nat) := stdSimplex Real (Fin (n + 1))

def q21 (n : Nat) (i : Fin (n + 2)) :
    C(q3 n, q3 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def q0 {n : Nat} (s : C(q3 n, X)) :
    q27.{u} ⟶ (q1 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def q11 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (q1 X).X n ≃ₗ[Int]
      (C(q3 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan q27 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem q18 {n : Nat}
    (s : C(q3 n, X)) (a : ULift.{u} Int) :
    q11 X n (q0 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan q27 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan q27 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (q0 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (q0 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem q37 {n : Nat}
    (s : C(q3 (n + 1), X)) :
    (CategoryStruct.comp (q0 s ) ( (q1 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        q0 (s.comp (q21 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex q27).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (q21 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := q27) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (q21 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem q50 {n : Nat}
    (s : C(q3 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (q0 s ) (
      (q19.map (TopCat.ofHom f)).f n)) =
        q0 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) q27).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem q56 (A : Set X) (n : Nat)
    (c : (q1 X).X n) :
    c ∈ LinearMap.range ((q9 A).f n).hom ↔
      ∀ s ∈ (q11 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(q3 n, A) → C(q3 n, X) := fun s => v.comp s
  let i := (q9 A).f n
  let EA := q11 A n
  let EX := q11 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(q3 n, X) => k z) h
  have hgen (s : C(q3 n, A)) :
      (CategoryStruct.comp (q0 s ) ( i)) = q0 (f s) :=
    q50 s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = q0 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (q18 s a).symm
    have hg : i (q0 s a) = q0 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, q18, Finsupp.mapDomain_single]
  have happ (a : (q1 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(q3 n, X)) :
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

theorem q54 (n : Nat)
    (c : (q1 X).X n) :
    c = ∑ s ∈ (q11 X n c).support,
      q0 s (q11 X n c s) := by
  apply (q11 X n).injective
  simp only [map_sum]
  calc
    q11 X n c =
        ∑ s ∈ (q11 X n c).support,
          Finsupp.single s (q11 X n c s) :=
      (Finsupp.sum_single (q11 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (q18 s _).symm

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

def q41 (U : I → Set X) {n : Nat}
    (s : C(q3 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def q6 (U : I → Set X) (n : Nat) :
    Submodule Int ((q1 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(q3 n, X) //
    q41 U s} => q0 s.val (ULift.up 1)))

def q30 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : q6 U i) :
      (q1 X).d i j c.val ∈ q6 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : q6 U (j + 1) ≤
          (q6 U j).comap ((q1 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (q1 X).d (j + 1) j
          (q0 s.val (ULift.up 1)) ∈ q6 U j
        let ev : (q27.{u} ⟶ (q1 X).X j) →+
            (q1 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (q37 s.val)
        rw [map_sum] at he
        change (q1 X).d (j + 1) j
          (q0 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (q6 U j).toAddSubgroup.zsmul_mem
        change q0 (s.val.comp (q21 j k))
          (ULift.up 1) ∈ q6 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (q21 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨q21 j k z, rfl⟩
      exact hle c.property
    · rw [(q1 X).shape i j hij]
      exact (q6 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (q6 U n) := (q6 U n).module
    ModuleCat.of Int (q6 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (q6 U i) := (q6 U i).module
    letI : Module Int (q6 U j) := (q6 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (q6 U j)
      (((q1 X).d i j).hom.domRestrict (q6 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (q1 X).d i j c.val = 0
    rw [(q1 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (q1 X).d j k ((q1 X).d i j c.val) = 0
    exact congrArg (fun f : (q1 X).X i ⟶ (q1 X).X k =>
      f c.val) ((q1 X).d_comp_d i j k)

def q16 (U : I → Set X) :
    q30 U ⟶ q1 X where
  f n := by
    letI : Module Int (q6 U n) := (q6 U n).module
    exact ModuleCat.ofHom (q6 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem q88 (U : I → Set X) :
    Mono (q16 U) := by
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

theorem q72 (f : C(X, Y)) (n : Nat)
    (c : (q1 X).X n) :
    q11 Y n ((q19.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (q11 X n c) := by
  let EX := q11 X n
  let EY := q11 Y n
  let q := (q19.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = q0 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (q18 s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (q0 s a) = q0 (f.comp s) a :=
      congrArg (fun k => k a) (q50 s f)
    rw [hq, q18, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem q82 (U : I → Set X) {n : Nat}
    (s : C(q3 n, X)) (hs : q41 U s)
    (a : ULift.{u} Int) : q0 s a ∈ q6 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (q6 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem q67 (U : I → Set X) (n : Nat)
    (c : (q1 X).X n)
    (hc : ∀ s ∈ (q11 X n c).support, q41 U s) :
    c ∈ q6 U n := by
  rw [q54 n c]
  apply Submodule.sum_mem
  intro s hs
  exact q82 U s (hc s hs) _

theorem q83 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : q6 U n = ⊤ := by
  apply top_unique
  intro c _
  apply q67 U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem q47 (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (q16 U) := by
  have hdeg (n : Nat) : IsIso ((q16 U).f n) := by
    let : Mono ((q16 U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((q16 U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [q83 U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem q53 (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((q9 A).f n).hom ≤ q6 U n := by
  rintro _ ⟨c, rfl⟩
  apply q67
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := q72 v n c
  change q11 X n ((q9 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem q51 (A : Set X) {n : Nat}
    (s : C(q3 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    q0 s a ∈ LinearMap.range ((q9 A).f n).hom := by
  classical
  apply (q56 A n _).mpr
  rw [q18]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem q79 (A B : Set X) (n : Nat)
    (c : (q1 B).X n) :
    (q9 B).f n c ∈ LinearMap.range ((q9 A).f n).hom ↔
      c ∈ LinearMap.range
        ((q9 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(q3 n, B) → C(q3 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(q3 n, X) => q z) h
  rw [q56, q56]
  have hcoord := q72 v n c
  change q11 X n ((q9 B).f n c) =
    Finsupp.mapDomain g (q11 B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (q11 B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (q11 B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem q91 (A B : Set X) (n : Nat) :
    q6 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((q9 A).f n).hom ⊔
        LinearMap.range ((q9 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (q51 B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (q51 A s.val hb _)
  · apply sup_le
    · exact q53 _ A true (fun _ h => h) n
    · exact q53 _ B false (fun _ h => h) n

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

abbrev q12 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def q2 (V : Type u) (k : Nat) :
    q12 V (k + 1) →ₗ[Int] q12 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def q17 {V : Type u} (k : Nat) (b : V) :
    q12 V k →ₗ[Int] q12 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def q15 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    q12 V k →ₗ[Int] q12 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem q20 {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    q2 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [q2, Finsupp.lmapDomain_apply]

theorem q29 {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    q17 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [q17, Finsupp.lmapDomain_apply]

theorem q24 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    q15 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [q15, Finsupp.lmapDomain_apply]

theorem q59 {V : Type u} (b : V)
    (c : q12 V 0) :
    q2 V 0 (q17 0 b c) = c := by
  have h : (q2 V 0).comp (q17 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change q2 V 0 (q17 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [q29, q20, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem q28 {V : Type u} (k : Nat) (b : V)
    (c : q12 V (k + 1)) :
    q2 V (k + 1) (q17 (k + 1) b c) =
      c - q17 k b (q2 V k c) := by
  have h : (q2 V (k + 1)).comp (q17 (k + 1) b) =
      LinearMap.id - (q17 k b).comp (q2 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change q2 V (k + 1)
        (q17 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - q17 k b
        (q2 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [q29, q20,
      q20, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, q29,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem q61 {V : Type u} (k : Nat)
    (c : q12 V (k + 2)) :
    q2 V k (q2 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (q2 V 0).comp (q2 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change q2 V 0
          (q2 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            q17 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [q29, Fin.cons_self_tail]
        rw [hv, q28, map_sub,
          q59, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (q2 V (k + 1)).comp
          (q2 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change q2 V (k + 1)
          (q2 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            q17 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [q29, Fin.cons_self_tail]
        rw [hv, q28, map_sub,
          q28, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem q76 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : q12 V (k + 1)) :
    q15 k f (q2 V k c) =
      q2 W k (q15 (k + 1) f c) := by
  have h : (q15 k f).comp (q2 V k) =
      (q2 W k).comp (q15 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change q15 k f (q2 V k (Finsupp.single v a)) =
      q2 W k (q15 (k + 1) f (Finsupp.single v a))
    rw [q20, map_sum, q24,
      q20]
    simp only [map_smul, q24, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem q85 {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : q12 V k) :
    q15 (k + 1) f (q17 k b c) =
      q17 k (f b) (q15 k f c) := by
  have h : (q15 (k + 1) f).comp (q17 k b) =
      (q17 k (f b)).comp (q15 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change q15 (k + 1) f (q17 k b (Finsupp.single v a)) =
      q17 k (f b) (q15 k f (Finsupp.single v a))
    rw [q29, q24,
      q24, q29]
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

def q4 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    q12 V k →ₗ[Int] q12 V k :=
  Nat.rec (motive := fun k => q12 V k →ₗ[Int] q12 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (q17 k (b k v)
          (S (q2 V k (Finsupp.single v 1)))))) k

def q14 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    q12 V k →ₗ[Int] q12 V (k + 1) :=
  Nat.rec (motive := fun k =>
      q12 V k →ₗ[Int] q12 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (q17 (k + 1) (b k v)
          (Finsupp.single v 1 -
            q4 b (k + 1) (Finsupp.single v 1) -
            T (q2 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem q64 :
    q4 b 0 = LinearMap.id := rfl

theorem q23 (k : Nat)
    (v : Fin (k + 1) → V) :
    q4 b (k + 1) (Finsupp.single v 1) =
      q17 k (b k v)
        (q4 b k
          (q2 V k (Finsupp.single v 1))) := by
  simp [q4, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem q60 : q14 b 0 = 0 := rfl

theorem q32 (k : Nat)
    (v : Fin (k + 1) → V) :
    q14 b (k + 1) (Finsupp.single v 1) =
      q17 (k + 1) (b k v)
        (Finsupp.single v 1 -
          q4 b (k + 1) (Finsupp.single v 1) -
          q14 b k
            (q2 V k (Finsupp.single v 1))) := by
  simp [q14, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem q69
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    q4 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change q4 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [q23, q64]
  change q17 0 (b 0 v)
    (q2 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [q20, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, q29, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    q14 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change q14 b 1 (Finsupp.single v 1) = 0
  rw [q32, q69 b hb,
    q60]
  simp

theorem q39 (k : Nat)
    (c : q12 V (k + 1)) :
    q2 V k (q4 b (k + 1) c) =
      q4 b k (q2 V k c) := by
  induction k with
  | zero =>
      have h : (q2 V 0).comp (q4 b 1) =
          (q4 b 0).comp (q2 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change q2 V 0
          (q4 b 1 (Finsupp.single v 1)) =
            q4 b 0
              (q2 V 0 (Finsupp.single v 1))
        rw [q23, q59]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (q2 V (k + 1)).comp
          (q4 b (k + 2)) =
          (q4 b (k + 1)).comp
            (q2 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change q2 V (k + 1)
          (q4 b (k + 2) (Finsupp.single v 1)) =
            q4 b (k + 1)
              (q2 V (k + 1) (Finsupp.single v 1))
        rw [q23, q28,
          ih, q61, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem q94 (k : Nat)
    (c : q12 V (k + 1)) :
    q2 V (k + 1) (q14 b (k + 1) c) +
      q14 b k (q2 V k c) =
        c - q4 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (q2 V 1).comp (q14 b 1) +
          (q14 b 0).comp (q2 V 0) =
          LinearMap.id - q4 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change q2 V 1
            (q14 b 1 (Finsupp.single v 1)) +
          q14 b 0 (q2 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - q4 b 1 (Finsupp.single v 1)
        rw [q32, q60]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : q2 V 0
            (Finsupp.single v 1 - q4 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, q39, q64]
          exact sub_self _
        rw [q28, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (q2 V (k + 2)).comp
          (q14 b (k + 2)) +
          (q14 b (k + 1)).comp (q2 V (k + 1)) =
          LinearMap.id - q4 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change q2 V (k + 2)
            (q14 b (k + 2) (Finsupp.single v 1)) +
          q14 b (k + 1)
            (q2 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - q4 b (k + 2) (Finsupp.single v 1)
        have ht := ih (q2 V (k + 1) (Finsupp.single v 1))
        rw [q61, map_zero, add_zero] at ht
        have hz : q2 V (k + 1)
            (Finsupp.single v 1 - q4 b (k + 2) (Finsupp.single v 1) -
              q14 b (k + 1)
                (q2 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, q39, ht, sub_self]
        rw [q32, q28,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem q49 {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : q12 V k) :
    q15 k f (q4 b k c) =
      q4 bW k (q15 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (q15 (k + 1) f).comp (q4 b (k + 1)) =
          (q4 bW (k + 1)).comp (q15 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change q15 (k + 1) f
            (q4 b (k + 1) (Finsupp.single v 1)) =
          q4 bW (k + 1)
            (q15 (k + 1) f (Finsupp.single v 1))
        rw [q23, q85, ih,
          q76, q24,
          q23, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : q12 V k) :
    q15 (k + 1) f (q14 b k c) =
      q14 bW k (q15 k f c) := by
  induction k with
  | zero => simp only [q60, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (q15 (k + 2) f).comp (q14 b (k + 1)) =
          (q14 bW (k + 1)).comp (q15 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change q15 (k + 2) f
            (q14 b (k + 1) (Finsupp.single v 1)) =
          q14 bW (k + 1)
            (q15 (k + 1) f (Finsupp.single v 1))
        rw [q32, q85,
          (q15 (k + 1) f).map_sub,
          (q15 (k + 1) f).map_sub,
          q24, q49 b bW f hb,
          ih, q76, q24,
          q32, hb]
      exact LinearMap.congr_fun h c

theorem q84 (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : q12 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (q4 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (q2 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [q20] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • q17 k (b k v)
        (q4 b k
          (q2 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (q4 b k
          (q2 V k (Finsupp.single v 1)))).support at hwcone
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

def q10 (n : Nat) : Fin (n + 1) → q3 n :=
  fun i => stdSimplex.vertex (S := Real) i

def q5 (d n : Nat)
    (v : Fin (n + 1) → q3 d) : q3 d := by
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

def q7 {d n : Nat}
    (v : Fin (n + 1) → q3 d) :
    C(q3 n, q3 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem q38 (d n : Nat)
    (v : Fin (n + 1) → q3 d) :
    (q5 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem q70 (d : Nat) (v : Fin 1 → q3 d) :
    q5 d 0 v = v 0 := by
  apply Subtype.ext
  simp [q38]

theorem q42 {d n : Nat}
    (v : Fin (n + 1) → q3 d) (x : q3 n) :
    (q7 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem q40 {d n : Nat}
    (v : Fin (n + 1) → q3 d) (i : Fin (n + 1)) :
    q7 v (q10 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [q7, q10, stdSimplex.vertex,
    Pi.single_apply]

theorem q35 (n : Nat) :
    q7 (q10 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [q7, q10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → q3 d)
    (w : Fin (k + 1) → q3 n) :
    (q7 v).comp (q7 w) =
      q7 (fun i => q7 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, q42]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem q44 {d n k : Nat}
    (v : Fin (n + 1) → q3 d)
    (w : Fin (k + 1) → q3 n) :
    q7 v (q5 n k w) =
      q5 d k (fun i => q7 v (w i)) := by
  apply Subtype.ext
  simp only [q42, q38]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem q57 {d n : Nat}
    (v : Fin (n + 2) → q3 d) (i : Fin (n + 2)) :
    (q7 v).comp (q21 n i) =
      q7 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, q42]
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

theorem q86 {d n : Nat}
    (v : Fin (n + 1) → q3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : q3 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (q5 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (q5 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [q38]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (q5 d n v).val (v j).val ≤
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
      Metric.closedBall (q5 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (q5 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem q93 {d n : Nat}
    (v : Fin (n + 1) → q3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : q3 n) : dist (q7 v x)
      (q7 v y) ≤ D := by
  have _ := hD
  have hmem (z : q3 n) :
      (q7 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [q42]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem q89 {d n : Nat}
    (v : Fin (n + 1) → q3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → q3 d)
    (hw : w ∈ (q4 (q5 d)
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
      rw [q23] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → q3 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => q3 d)
            (q5 d (n + 1) v) t)
        (q4 (q5 d) (n + 1)
          (q2 (q3 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [q20, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (q3 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → q3 d)
          (hu : Set.range u ⊆ A) : q5 d m u ∈ A := by
        change (q5 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [q38, Finset.smul_sum]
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
        q84 (q5 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (q5 d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        q86 v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem q77 {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → q3 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → q3 d)
    (hw : w ∈ (((q4 (q5 d)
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
      let c := ((q4 (q5 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • q17 n
        (q5 d n u)
        (q4 (q5 d) n
          (q2 (q3 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (q4 (q5 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [q23]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := q89 u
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

def q8 (d n : Nat) (s : C(q3 d, X)) :
    q12 (q3 d) (n + 1) →ₗ[Int]
      (q1 X).X n :=
  letI : MulAction Int ((q1 X).X n) :=
    ((q1 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (q1 X).X n) Int
    (fun v : Fin (n + 1) → q3 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (q1 X).X n)
        (q0 (s.comp (q7 v)) (ULift.up 1)))

theorem q22 (d n : Nat)
    (s : C(q3 d, X))
    (v : Fin (n + 1) → q3 d) (a : Int) :
    q8 d n s (Finsupp.single v a) =
      a • q0 (s.comp (q7 v)) (ULift.up 1) := by
  simp only [q8, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((q1 X).X n).isModule a _

theorem q58 (d n : Nat)
    (s : C(q3 d, X))
    (c : q12 (q3 d) (n + 2)) :
    (q1 X).d (n + 1) n (q8 d (n + 1) s c) =
      q8 d n s
        (q2 (q3 d) (n + 1) c) := by
  have h : ((q1 X).d (n + 1) n).hom.comp
        (q8 d (n + 1) s) =
      (q8 d n s).comp
        (q2 (q3 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (q1 X).d (n + 1) n
        (q8 d (n + 1) s (Finsupp.single v 1)) =
      q8 d n s
        (q2 (q3 d) (n + 1) (Finsupp.single v 1))
    rw [q22, one_smul,
      q20, map_sum]
    simp only [map_zsmul, q22, one_smul]
    let ev : (q27.{u} ⟶ (q1 X).X n) →+
        (q1 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (q37 (s.comp (q7 v)))
    rw [map_sum] at hg
    change (q1 X).d (n + 1) n
      (q0 (s.comp (q7 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (q1 X).X n => ((-1 : Int) ^ i.val) • x)
    change q0
        (s.comp ((q7 v).comp (q21 n i)))
          (ULift.up 1) =
      q0 (s.comp (q7 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [q57]
  exact LinearMap.congr_fun h c

theorem q48 {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → q3 e) (s : C(q3 e, X))
    (c : q12 (q3 d) (n + 1)) :
    q8 d n (s.comp (q7 v)) c =
      q8 e n s
        (q15 (n + 1) (q7 v) c) := by
  have h : q8 d n (s.comp (q7 v)) =
      (q8 e n s).comp
        (q15 (n + 1) (q7 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change q8 d n (s.comp (q7 v))
        (Finsupp.single w a) =
      q8 e n s
        (q15 (n + 1) (q7 v) (Finsupp.single w a))
    rw [q24, q22,
      q22]
    apply congrArg (fun x : (q1 X).X n => a • x)
    change q0
        (s.comp ((q7 v).comp (q7 w)))
          (ULift.up 1) =
      q0
        (s.comp (q7 ((q7 v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem q66 (U : I → Set X) (d n : Nat)
    (s : C(q3 d, X)) (hs : q41 U s)
    (c : q12 (q3 d) (n + 1)) :
    q8 d n s c ∈ q6 U n := by
  classical
  have hgen (v : Fin (n + 1) → q3 d) (a : Int) :
      q8 d n s (Finsupp.single v a) ∈
        q6 U n := by
    rw [q22]
    apply (q6 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (q7 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨q7 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change q8 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ q6 U n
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

def q13 (X : Type u) [TopologicalSpace X] :
    q1 X ⟶ q1 X := by
  classical
  let R (n : Nat) (s : C(q3 n, X)) :=
    q8 n n s
      (q4 (q5 n) (n + 1)
        (Finsupp.single (q10 n) 1))
  let F (n : Nat) : (q1 X).X n ⟶ (q1 X).X n :=
    letI : MulAction Int ((q1 X).X n) :=
      ((q1 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (q1 X).X n) Int
        (fun s : C(q3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (q1 X).X n) (R n s))).comp
        (q11 X n).toLinearMap)
  have hF (n : Nat) (s : C(q3 n, X)) (a : ULift.{u} Int) :
      F n (q0 s a) = a.down • R n s := by
    let : MulAction Int ((q1 X).X n) :=
      ((q1 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (q1 X).X n) Int
      (fun t : C(q3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (q1 X).X n) (R n t)))
      (q11 X n (q0 s a)) = _
    rw [q18, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((q1 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(q3 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (q21 n i)) =
        q8 (n + 1) n s
          (q4 (q5 (n + 1)) (n + 1)
            (Finsupp.single (q10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := q10 (n + 1) ∘ i.succAbove
    have hw : q7 w = q21 n i := by
      simpa only [w, q35, ContinuousMap.id_comp] using
        (q57 (q10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → q3 n) :
        q7 w (q5 n k v) =
          q5 (n + 1) k (q7 w ∘ v) :=
      q44 w v
    have hvertex : q7 w ∘ q10 n = w := by
      funext j
      exact q40 w j
    dsimp only [R]
    rw [← hw, q48,
      q49 (q5 n)
        (q5 (n + 1)) (q7 w) hb,
      q24, hvertex]
  have hunit (n : Nat) (s : C(q3 (n + 1), X)) :
      (q1 X).d (n + 1) n
          (F (n + 1) (q0 s (ULift.up 1))) =
        F n ((q1 X).d (n + 1) n
          (q0 s (ULift.up 1))) := by
    let ev : (q27.{u} ⟶ (q1 X).X n) →+
        (q1 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (q37 s)
    rw [map_sum] at hd
    change (q1 X).d (n + 1) n
      (q0 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [q58, q39,
      q20, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (q0 (s.comp (q21 n i)))) =
        R n (s.comp (q21 n i)) := by
      change F n (q0 (s.comp (q21 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (q1 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (q0 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (q1 X).d (j + 1) j))))) =
    (CategoryStruct.comp (q0 s ) ( ((CategoryStruct.comp ((q1 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (q1 X).d (j + 1) j (F (j + 1) (q0 s a)) =
    F j ((q1 X).d (j + 1) j (q0 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (q1 X).X j => a.down • c) (hunit j s)

def q31 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (q1 X)) (q13 X) := by
  classical
  let R (n : Nat) (s : C(q3 n, X)) :=
    q8 n (n + 1) s
      (q14 (q5 n) (n + 1)
        (Finsupp.single (q10 n) 1))
  let T (n : Nat) : (q1 X).X n ⟶ (q1 X).X (n + 1) :=
    letI : MulAction Int ((q1 X).X (n + 1)) :=
      ((q1 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (q1 X).X (n + 1)) Int
        (fun s : C(q3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (q1 X).X (n + 1)) (R n s))).comp
        (q11 X n).toLinearMap)
  let P (i j : Nat) : (q1 X).X i ⟶ (q1 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (q1 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(q3 n, X)) (a : ULift.{u} Int) :
      T n (q0 s a) = a.down • R n s := by
    let : MulAction Int ((q1 X).X (n + 1)) :=
      ((q1 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (q1 X).X (n + 1)) Int
      (fun t : C(q3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (q1 X).X (n + 1)) (R n t)))
      (q11 X n (q0 s a)) = _
    rw [q18, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((q1 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(q3 n, X)) :
      (q13 X).f n (q0 s (ULift.up 1)) =
        q8 n n s
          (q4 (q5 n) (n + 1)
            (Finsupp.single (q10 n) 1)) := by
    let Q (t : C(q3 n, X)) :=
      q8 n n t
        (q4 (q5 n) (n + 1)
          (Finsupp.single (q10 n) 1))
    let : MulAction Int ((q1 X).X n) :=
      ((q1 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (q1 X).X n) Int
      (fun t : C(q3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (q1 X).X n) (Q t)))
      (q11 X n (q0 s (ULift.up 1))) = Q s
    rw [q18, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((q1 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(q3 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (q21 n i)) =
        q8 (n + 1) (n + 1) s
          (q14 (q5 (n + 1)) (n + 1)
            (Finsupp.single (q10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := q10 (n + 1) ∘ i.succAbove
    have hw : q7 w = q21 n i := by
      simpa only [w, q35, ContinuousMap.id_comp] using
        (q57 (q10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → q3 n) :
        q7 w (q5 n k v) =
          q5 (n + 1) k (q7 w ∘ v) :=
      q44 w v
    have hvertex : q7 w ∘ q10 n = w := by
      funext j
      exact q40 w j
    dsimp only [R]
    rw [← hw, q48,
      integralOrderedPrism_map (q5 n)
        (q5 (n + 1)) (q7 w) hb,
      q24, hvertex]
  have hunit (n : Nat) (s : C(q3 n, X)) :
      q0 s (ULift.up 1) =
        (dNext n P + prevD n P + (q13 X).f n)
          (q0 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (q0 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (q70 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change q0 s (ULift.up 1) =
          0 + (q1 X).d 1 0 (T 0 (q0 s (ULift.up 1))) +
            (q13 X).f 0 (q0 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [q69 _ (q70 0)]
        simp only [LinearMap.id_apply, q22,
          one_smul, q35, ContinuousMap.comp_id]
    | succ n =>
        let ev : (q27.{u} ⟶ (q1 X).X n) →+
            (q1 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (q37 s)
        rw [map_sum] at hd
        change (q1 X).d (n + 1) n
          (q0 s (ULift.up 1)) = _ at hd
        have htd : T n ((q1 X).d (n + 1) n
            (q0 s (ULift.up 1))) =
          q8 (n + 1) (n + 1) s
            (q14 (q5 (n + 1)) (n + 1)
              (q2 (q3 (n + 1)) (n + 1)
                (Finsupp.single (q10 (n + 1)) 1))) := by
          rw [hd, map_sum, q20, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (q0 (s.comp (q21 n i)))) =
              R n (s.comp (q21 n i)) := by
            change T n
              (q0 (s.comp (q21 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (q1 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (q8 (n + 1) (n + 1) s)
          (q94 (q5 (n + 1))
            (n + 1) (Finsupp.single (q10 (n + 1)) 1))
        rw [map_add, map_sub, q22, one_smul,
          q35, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change q0 s (ULift.up 1) =
          T n ((q1 X).d (n + 1) n (q0 s (ULift.up 1))) +
            (q1 X).d (n + 2) (n + 1)
              (T (n + 1) (q0 s (ULift.up 1))) +
            (q13 X).f (n + 1)
              (q0 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [q58]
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
    change (CategoryStruct.comp (q0 s ) ( 𝟙 ((q1 X).X n))) =
      (CategoryStruct.comp (q0 s ) (
        (dNext n P + prevD n P + (q13 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change q0 s a =
      (dNext n P + prevD n P + (q13 X).f n)
        (q0 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (q1 X).X n => a.down • c) (hunit n s)

def q43 (X : Type u) [TopologicalSpace X] (k : Nat) :
    q1 X ⟶ q1 X :=
  let S : CategoryTheory.End (q1 X) :=
    CategoryTheory.End.of (q13 X)
  CategoryTheory.End.asHom (S ^ k)

def q45 (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (q1 X)) (q43 X k) := by
  classical
  let S : CategoryTheory.End (q1 X) :=
    CategoryTheory.End.of (q13 X)
  let T := q31 X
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
  have hc (r i : Nat) : 𝟙 ((q1 X).X i) =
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

theorem q80 (U : I → Set X) (n : Nat)
    (c : (q1 X).X n) (hc : c ∈ q6 U n) :
    (q13 X).f n c ∈ q6 U n := by
  have hle : q6 U n ≤
      (q6 U n).comap ((q13 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (q13 X).f n
      (q0 s.val (ULift.up 1)) ∈ q6 U n
    have hS : (q13 X).f n
        (q0 s.val (ULift.up 1)) =
      q8 n n s.val
        (q4 (q5 n) (n + 1)
          (Finsupp.single (q10 n) 1)) := by
      let Q (t : C(q3 n, X)) :=
        q8 n n t
          (q4 (q5 n) (n + 1)
            (Finsupp.single (q10 n) 1))
      let : MulAction Int ((q1 X).X n) :=
        ((q1 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (q1 X).X n) Int
        (fun t : C(q3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (q1 X).X n) (Q t)))
        (q11 X n (q0 s.val (ULift.up 1))) = Q s.val
      rw [q18, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((q1 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact q66 U n n s.val s.property _
  exact hle hc

theorem q78 (U : I → Set X) (k i j : Nat)
    (c : (q1 X).X i) (hc : c ∈ q6 U i) :
    (q45 X k).hom i j c ∈ q6 U j := by
  let S : CategoryTheory.End (q1 X) :=
    CategoryTheory.End.of (q13 X)
  have hpow (r n : Nat) (c : (q1 X).X n)
      (hc : c ∈ q6 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ q6 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact q80 U n _ ih
  have hT (a b : Nat) (c : (q1 X).X a)
      (hc : c ∈ q6 U a) :
      (q31 X).hom a b c ∈ q6 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : q6 U a ≤ (q6 U (a + 1)).comap
          ((q31 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (q31 X).hom a (a + 1)
          (q0 s.val (ULift.up 1)) ∈ q6 U (a + 1)
        have hgen : (q31 X).hom a (a + 1)
            (q0 s.val (ULift.up 1)) =
          q8 a (a + 1) s.val
            (q14 (q5 a) (a + 1)
              (Finsupp.single (q10 a) 1)) := by
          let Q (t : C(q3 a, X)) :=
            q8 a (a + 1) t
              (q14 (q5 a) (a + 1)
                (Finsupp.single (q10 a) 1))
          let : MulAction Int ((q1 X).X (a + 1)) :=
            ((q1 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [q31, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (q1 X).X (a + 1)) Int
            (fun t : C(q3 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (q1 X).X (a + 1)) (Q t)))
            (q11 X a (q0 s.val (ULift.up 1))) = Q s.val
          rw [q18, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((q1 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact q66 U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(q31 X).zero a b hab]
      exact (q6 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (q31 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem q52 (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (q1 X).X n) :
    ∃ k : Nat, (q43 X k).f n c ∈ q6 U n := by
  let S : CategoryTheory.End (q1 X) :=
    CategoryTheory.End.of (q13 X)
  have hS (m : Nat) (s : C(q3 m, X)) :
      (q13 X).f m (q0 s (ULift.up 1)) =
        q8 m m s
          (q4 (q5 m) (m + 1)
            (Finsupp.single (q10 m) 1)) := by
    let Q (t : C(q3 m, X)) :=
      q8 m m t
        (q4 (q5 m) (m + 1)
          (Finsupp.single (q10 m) 1))
    let : MulAction Int ((q1 X).X m) :=
      ((q1 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (q1 X).X m) Int
      (fun t : C(q3 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (q1 X).X m) (Q t)))
      (q11 X m (q0 s (ULift.up 1))) = Q s
    rw [q18, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((q1 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(q3 d, X))
      (b : q12 (q3 d) (m + 1)) :
      (q13 X).f m (q8 d m s b) =
        q8 d m s
          (q4 (q5 d) (m + 1) b) := by
    have he : ((q13 X).f m).hom.comp
          (q8 d m s) =
        (q8 d m s).comp
          (q4 (q5 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (q13 X).f m
          (q8 d m s (Finsupp.single w 1)) =
        q8 d m s
          (q4 (q5 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → q3 m) :
          q7 w (q5 m k v) =
            q5 d k (q7 w ∘ v) :=
        q44 w v
      have hvertex : q7 w ∘ q10 m = w := by
        funext i
        exact q40 w i
      rw [q22, one_smul, hS,
        q48,
        q49 (q5 m)
          (q5 d) (q7 w) hb,
        q24, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(q3 d, X))
      (b : q12 (q3 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (q8 d m s b) =
        q8 d m s
          ((q4 (q5 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (q13 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (q8 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (q1 X).X m)
      (hb : b ∈ q6 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ q6 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact q80 U m _ ih
  have hgen (s : C(q3 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (q0 s (ULift.up 1)) ∈ q6 U n := by
    cases n with
    | zero =>
        have hx : s (q10 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : q41 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (q10 0 0)] using hi
        refine ⟨0, ?_⟩
        change q0 s (ULift.up 1) ∈ q6 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (q3 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (q4 (q5 (m + 1))
          (m + 2) ^ r) (Finsupp.single (q10 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (q10 (m + 1) i)
              (q10 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (q10 (m + 1) i).property
            (q10 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → q3 (m + 1)) (hw : w ∈ b.support) :
            q41 U (s.comp (q7 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              q77 r (q10 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (q7 w z) (w 0) < δ
          have hd := q93 w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (q10 (m + 1) 0)
          rw [q40] at hd
          exact hd.trans_lt hr
        have hbase : q8 (m + 1) (m + 1) s
            (Finsupp.single (q10 (m + 1)) 1) =
              q0 s (ULift.up 1) := by
          rw [q22, one_smul,
            q35, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change q8 (m + 1) (m + 1) s b ∈ q6 U (m + 1)
        rw [← Finsupp.sum_single b]
        change q8 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ q6 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [q22]
        apply (q6 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (q11 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ q6 U n
  rw [q54 n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := q11 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (q0 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (q6 U n).toAddSubgroup.zsmul_mem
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
    (c : (q1 X).X n)
    (hc : (q1 X).d n (n - 1) c = 0)
    (hsmall : c ∈ q6 U n)
    (b : (q1 X).X (n + 1))
    (hb : (q1 X).d (n + 1) n b = c) :
    ∃ b' : (q1 X).X (n + 1),
      b' ∈ q6 U (n + 1) ∧
      (q1 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := q52 U hU hcover (n + 1) b
  let K := q1 X
  let S := q43 X k
  let H := q45 X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (q6 U (n + 1)).add_mem hk
      (q78 U k n (n + 1) c hsmall), ?_⟩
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
theorem q71
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (q16 U) n) := by
  let K := q1 X
  let L := q30 U
  let f := q16 U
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
    obtain ⟨k, hk⟩ := q52 U hU hcover n (K.iCycles n z)
    let S := q43 X k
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
        (q45 X k).homologyMap_eq n |>.symm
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
theorem q55
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (q16 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact q71 U hU hcover n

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

private theorem q96 (U : I → Set X) (A : Set X)
    (n : Nat) (c : (q1 A).X n)
    (hc : c ∈ q6 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (q9 A).f n c ∈ q6 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : q6 V n ≤
      (q6 U n).comap ((q9 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (q50 s.val v)
    change (q9 A).f n (q0 s.val (ULift.up 1)) =
      q0 (v.comp s.val) (ULift.up 1) at he
    change (q9 A).f n (q0 s.val (ULift.up 1))
      ∈ q6 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def q26 (U : I → Set X) (A : Set X) :
    q30 (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      q30 U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (q6 V n) := (q6 V n).module
    letI : Module Int (q6 U n) := (q6 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (q6 U n)
      (((q9 A).f n).hom.domRestrict (q6 V n))
      (fun c => q96 U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((q9 A).comm i j)

theorem q33 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (q26 U A ) ( q16 U)) =
      (CategoryStruct.comp (q16 (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        q9 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem q87 (U : I → Set X) (A : Set X) :
    Mono (q26 U A) := by
  let : Mono (q9 A) := q74 A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((q9 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev q75 (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (q26 U A)

abbrev q63 (U : I → Set X) (A : Set X) :
    q30 U ⟶ q75 U A :=
  cokernel.π (q26 U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def q34 (U : I → Set X) (A : Set X) :
    q75 U A ⟶ q36 A :=
  cokernel.map (q26 U A) (q9 A)
    (q16 (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (q16 U) (q33 U A)

theorem q46 (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (q63 U A ) ( q34 U A)) =
      (CategoryStruct.comp (q16 U ) ( q25 A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem q73
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (q34 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (q26 U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := q87 U A }
  let φ : S ⟶ q92 A :=
    { τ₁ := q16 V
      τ₂ := q16 U
      τ₃ := q34 U A
      comm₁₂ := q33 U A
      comm₂₃ := (q46 U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (q90 A)
    (q55 V hV hcoverV)
    (q55 U hU hcover)

theorem q62
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (q34 U A) n) := by
  let := q73 U hU hcover A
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
theorem q95
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (q65 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := q16 UA
  let jB := q16 UB
  let j := q16 U
  let : IsIso jA := q47 UA true hUA
  let : IsIso jB := q47 UB false hUB
  let f := q9 AB
  let g := q26 U A
  let q := (CategoryStruct.comp (inv jB ) ( q26 U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := q19.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( q9 A)) :=
    q33 U A
  have hq : (CategoryStruct.comp (q ) ( j)) = q9 B := by
    dsimp only [q]
    rw [Category.assoc, q33 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( q9 B)) = (CategoryStruct.comp (t ) ( q9 A)) := by
    change (CategoryStruct.comp (q19.map _ ) ( q19.map _)) =
      (CategoryStruct.comp (q19.map _ ) ( q19.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := q88 U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (q1 B).X m) :
      j.f m (q.f m b) = (q9 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (q30 UA).X m) :
      j.f m (g.f m a') = (q9 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (q30 U).X m) :
      ∃ (b : (q1 B).X m) (c : (q30 UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((q9 A).f m).hom ⊔
        LinearMap.range ((q9 B).f m).hom := by
      rw [← q91 A B m]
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
  have hinter (m : Nat) (b : (q1 B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (q79 A B m b).mp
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
  let c := q34 U A
  have hr : (CategoryStruct.comp (q25 AB ) ( r)) = (CategoryStruct.comp (q ) ( q63 U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = q65
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (q25 AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      q46, ← Category.assoc, hq]
    exact (q68
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    q62 U hU hcoverU A n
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

def q81 : absZ ≅ q19 ⋙ J := by
  let w := (SimplicialObject.whiskering (Type 0) AddCommGrpCat).mapIso freeIso
  let u := Functor.isoWhiskerLeft TopCat.toSSet (Functor.isoWhiskerRight w (alternatingFaceMapComplex _))
  let v := TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)
  let b := Functor.isoWhiskerLeft v (eqToIso (map_alternatingFaceMapComplex U)).symm
  exact (singularChainComplexFunctor AddCommGrpCat).mapIso coeff.symm ≪≫ u ≪≫ b

abbrev sub {X : Type} [TopologicalSpace X] (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def pairIso {X : Type} [TopologicalSpace X] (A : Set X) :
    cokernel (absZ.map (sub A)) ≅ J.obj (q36 A) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  exact cokernel.mapIso _ (J.map (q9 A)) (q81.app (TopCat.of A))
    (q81.app (TopCat.of X)) (q81.hom.naturality (sub A)) ≪≫ (PreservesCokernel.iso J _).symm

lemma pairIso_π {X : Type} [TopologicalSpace X] (A : Set X) :
    CategoryStruct.comp (cokernel.π (absZ.map (sub A))) (pairIso A).hom =
    CategoryStruct.comp (q81.app (TopCat.of X)).hom (J.map (q25 A)) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  let i := absZ.map (sub A)
  let j := J.map (q9 A)
  let a := (q81.app (TopCat.of A)).hom
  let b := (q81.app (TopCat.of X)).hom
  have comm : CategoryStruct.comp i b = CategoryStruct.comp a j := q81.hom.naturality (sub A)
  change CategoryStruct.comp (cokernel.π i) (CategoryStruct.comp (cokernel.map i j a b comm)
    (PreservesCokernel.iso J (q9 A)).inv) = _
  have eq : CategoryStruct.comp (cokernel.π i) (cokernel.map i j a b comm) =
    CategoryStruct.comp b (cokernel.π j) := cokernel.π_desc _ _ _
  rw [←Category.assoc,eq,Category.assoc,PreservesCokernel.iso_inv]
  exact congrArg (CategoryStruct.comp b) (π_comp_cokernelComparison (q9 A) J)

lemma pair_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : TopCat.of X ⟶ TopCat.of Y)
    (g : cokernel (absZ.map (sub A)) ⟶ cokernel (absZ.map (sub B)))
    (v : q36 A ⟶ q36 B)
    (hg : CategoryStruct.comp (cokernel.π _) g = CategoryStruct.comp (absZ.map f) (cokernel.π _))
    (hv : CategoryStruct.comp (q25 A) v =
      CategoryStruct.comp (q19.map f) (q25 B)) :
    CategoryStruct.comp g (pairIso B).hom = CategoryStruct.comp (pairIso A).hom (J.map v) := by
  have hn : CategoryStruct.comp (absZ.map f) (q81.app _).hom =
    CategoryStruct.comp (q81.app _).hom (J.map (q19.map f)) :=
    q81.hom.naturality f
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
  let v := q65 (sub B).hom (A := AB) (B := A) (fun _ h => h)
  have hv : CategoryStruct.comp (q25 AB) v =
    CategoryStruct.comp (q19.map (sub B)) (q25 A) :=
    q68 _ _
  have h := pair_natural (A := AB) (B := A) (sub B) g v hg hv
  letI : QuasiIsoAt v n := (quasiIsoAt_iff_isIso_homologyMap v n).mpr
    (q95 A B hA hB cover n)
  letI : QuasiIsoAt (J.map v) n := quasiIsoAt_map_of_preservesHomology v U n
  apply (quasiIsoAt_iff_isIso_homologyMap g n).mp
  apply (quasiIsoAt_iff_comp_right g (pairIso A).hom n).mp
  rw [h]
  infer_instance

end IntegralComparison
end

end AbExcision

open CategoryTheory Limits IntegralComparison

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro X _ A B n hA hB hcover
  apply cover_excision A B n hA hB hcover
  exact cokernel.π_desc _ _ _

