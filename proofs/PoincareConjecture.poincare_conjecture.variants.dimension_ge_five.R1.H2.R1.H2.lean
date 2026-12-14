import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H2_R1
import Mathlib

/-!
Mayer-Vietoris exactness for two open subsets of an arbitrary space.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and transports the signed difference and sum to the specified inclusion maps of abelian-group homology.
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

abbrev X30 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev X12 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    X30

abbrev X0 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  X12.obj (TopCat.of X)

abbrev X24 (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (X0 X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def X5 (A : Set X) : X0 A ⟶ X0 X :=
  X12.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (X5 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (X12.map i)
  infer_instance

abbrev X29 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (X5 A)

abbrev X19 (A : Set X) :
    X0 X ⟶ X29 A :=
  cokernel.π (X5 A)

def X41 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : X29 A ⟶ X29 B :=
  cokernel.map (X5 A) (X5 B)
    (X12.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (X12.map (TopCat.ofHom f)) (by
      simp only [X5, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (X19 A ) ( X41 f hf)) =
      (CategoryStruct.comp (X12.map (TopCat.ofHom f) ) ( X19 B)) :=
  cokernel.π_desc _ _ _

def X20 (e : X ≃ₜ Y) (n : Nat) :
    X24 X n ≅ X24 Y n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
    (X12.mapIso (TopCat.isoOfHomeo e))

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

abbrev X3 (n : Nat) := stdSimplex Real (Fin (n + 1))

def X22 (n : Nat) (i : Fin (n + 2)) :
    C(X3 n, X3 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def X1 {n : Nat} (s : C(X3 n, X)) :
    X30.{u} ⟶ (X0 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def X11 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (X0 X).X n ≃ₗ[Int]
      (C(X3 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan X30 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(X3 n, X)) (a : ULift.{u} Int) :
    X11 X n (X1 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan X30 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan X30 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (X1 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (X1 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(X3 (n + 1), X)) :
    (CategoryStruct.comp (X1 s ) ( (X0 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        X1 (s.comp (X22 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex X30).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (X22 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := X30) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (X22 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(X3 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (X1 s ) (
      (X12.map (TopCat.ofHom f)).f n)) =
        X1 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) X30).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (X0 X).X n) :
    c ∈ LinearMap.range ((X5 A).f n).hom ↔
      ∀ s ∈ (X11 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(X3 n, A) → C(X3 n, X) := fun s => v.comp s
  let i := (X5 A).f n
  let EA := X11 A n
  let EX := X11 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(X3 n, X) => k z) h
  have hgen (s : C(X3 n, A)) :
      (CategoryStruct.comp (X1 s ) ( i)) = X1 (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = X1 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (X1 s a) = X1 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (X0 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(X3 n, X)) :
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

theorem integral_chain_finite_representation (n : Nat)
    (c : (X0 X).X n) :
    c = ∑ s ∈ (X11 X n c).support,
      X1 s (X11 X n c s) := by
  apply (X11 X n).injective
  simp only [map_sum]
  calc
    X11 X n c =
        ∑ s ∈ (X11 X n c).support,
          Finsupp.single s (X11 X n c s) :=
      (Finsupp.sum_single (X11 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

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

def X39 (U : I → Set X) {n : Nat}
    (s : C(X3 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def X7 (U : I → Set X) (n : Nat) :
    Submodule Int ((X0 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(X3 n, X) //
    X39 U s} => X1 s.val (ULift.up 1)))

def X36 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : X7 U i) :
      (X0 X).d i j c.val ∈ X7 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : X7 U (j + 1) ≤
          (X7 U j).comap ((X0 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (X0 X).d (j + 1) j
          (X1 s.val (ULift.up 1)) ∈ X7 U j
        let ev : (X30.{u} ⟶ (X0 X).X j) →+
            (X0 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (X0 X).d (j + 1) j
          (X1 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (X7 U j).toAddSubgroup.zsmul_mem
        change X1 (s.val.comp (X22 j k))
          (ULift.up 1) ∈ X7 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (X22 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨X22 j k z, rfl⟩
      exact hle c.property
    · rw [(X0 X).shape i j hij]
      exact (X7 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (X7 U n) := (X7 U n).module
    ModuleCat.of Int (X7 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (X7 U i) := (X7 U i).module
    letI : Module Int (X7 U j) := (X7 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (X7 U j)
      (((X0 X).d i j).hom.domRestrict (X7 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (X0 X).d i j c.val = 0
    rw [(X0 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (X0 X).d j k ((X0 X).d i j c.val) = 0
    exact congrArg (fun f : (X0 X).X i ⟶ (X0 X).X k =>
      f c.val) ((X0 X).d_comp_d i j k)

def X21 (U : I → Set X) :
    X36 U ⟶ X0 X where
  f n := by
    letI : Module Int (X7 U n) := (X7 U n).module
    exact ModuleCat.ofHom (X7 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (X21 U) := by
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

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (X0 X).X n) :
    X11 Y n ((X12.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (X11 X n c) := by
  let EX := X11 X n
  let EY := X11 Y n
  let q := (X12.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = X1 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (X1 s a) = X1 (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(X3 n, X)) (hs : X39 U s)
    (a : ULift.{u} Int) : X1 s a ∈ X7 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (X7 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (X0 X).X n)
    (hc : ∀ s ∈ (X11 X n c).support, X39 U s) :
    c ∈ X7 U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((X5 A).f n).hom ≤ X7 U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change X11 X n ((X5 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(X3 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    X1 s a ∈ LinearMap.range ((X5 A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_inf (A B : Set X) (n : Nat) :
    LinearMap.range ((X5 A).f n).hom ⊓
        LinearMap.range ((X5 B).f n).hom =
      LinearMap.range ((X5 (A ∩ B)).f n).hom := by
  ext c
  simp only [Submodule.mem_inf, integral_subspace_range_iff]
  constructor
  · rintro ⟨hA, hB⟩ s hs x hx
    exact ⟨hA s hs hx, hB s hs hx⟩
  · intro h
    exact ⟨fun s hs x hx => (h s hs hx).1, fun s hs x hx => (h s hs hx).2⟩

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (X0 B).X n) :
    (X5 B).f n c ∈ LinearMap.range ((X5 A).f n).hom ↔
      c ∈ LinearMap.range
        ((X5 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(X3 n, B) → C(X3 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(X3 n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change X11 X n ((X5 B).f n c) =
    Finsupp.mapDomain g (X11 B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (X11 B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (X11 B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    X7 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((X5 A).f n).hom ⊔
        LinearMap.range ((X5 B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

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

abbrev X13 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def X2 (V : Type u) (k : Nat) :
    X13 V (k + 1) →ₗ[Int] X13 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def X18 {V : Type u} (k : Nat) (b : V) :
    X13 V k →ₗ[Int] X13 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def X17 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    X13 V k →ₗ[Int] X13 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    X2 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [X2, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    X18 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [X18, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    X17 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [X17, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : X13 V 0) :
    X2 V 0 (X18 0 b c) = c := by
  have h : (X2 V 0).comp (X18 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change X2 V 0 (X18 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : X13 V (k + 1)) :
    X2 V (k + 1) (X18 (k + 1) b c) =
      c - X18 k b (X2 V k c) := by
  have h : (X2 V (k + 1)).comp (X18 (k + 1) b) =
      LinearMap.id - (X18 k b).comp (X2 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change X2 V (k + 1)
        (X18 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - X18 k b
        (X2 V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [integralOrderedCone_single, integralOrderedBoundary_single,
      integralOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, integralOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : X13 V (k + 2)) :
    X2 V k (X2 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (X2 V 0).comp (X2 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change X2 V 0
          (X2 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            X18 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (X2 V (k + 1)).comp
          (X2 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change X2 V (k + 1)
          (X2 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            X18 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : X13 V (k + 1)) :
    X17 k f (X2 V k c) =
      X2 W k (X17 (k + 1) f c) := by
  have h : (X17 k f).comp (X2 V k) =
      (X2 W k).comp (X17 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change X17 k f (X2 V k (Finsupp.single v a)) =
      X2 W k (X17 (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : X13 V k) :
    X17 (k + 1) f (X18 k b c) =
      X18 k (f b) (X17 k f c) := by
  have h : (X17 (k + 1) f).comp (X18 k b) =
      (X18 k (f b)).comp (X17 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change X17 (k + 1) f (X18 k b (Finsupp.single v a)) =
      X18 k (f b) (X17 k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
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

def X4 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    X13 V k →ₗ[Int] X13 V k :=
  Nat.rec (motive := fun k => X13 V k →ₗ[Int] X13 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (X18 k (b k v)
          (S (X2 V k (Finsupp.single v 1)))))) k

def X16 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    X13 V k →ₗ[Int] X13 V (k + 1) :=
  Nat.rec (motive := fun k =>
      X13 V k →ₗ[Int] X13 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (X18 (k + 1) (b k v)
          (Finsupp.single v 1 -
            X4 b (k + 1) (Finsupp.single v 1) -
            T (X2 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    X4 b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    X4 b (k + 1) (Finsupp.single v 1) =
      X18 k (b k v)
        (X4 b k
          (X2 V k (Finsupp.single v 1))) := by
  simp [X4, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : X16 b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    X16 b (k + 1) (Finsupp.single v 1) =
      X18 (k + 1) (b k v)
        (Finsupp.single v 1 -
          X4 b (k + 1) (Finsupp.single v 1) -
          X16 b k
            (X2 V k (Finsupp.single v 1))) := by
  simp [X16, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    X4 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change X4 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change X18 0 (b 0 v)
    (X2 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    X16 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change X16 b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : X13 V (k + 1)) :
    X2 V k (X4 b (k + 1) c) =
      X4 b k (X2 V k c) := by
  induction k with
  | zero =>
      have h : (X2 V 0).comp (X4 b 1) =
          (X4 b 0).comp (X2 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V 0
          (X4 b 1 (Finsupp.single v 1)) =
            X4 b 0
              (X2 V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (X2 V (k + 1)).comp
          (X4 b (k + 2)) =
          (X4 b (k + 1)).comp
            (X2 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V (k + 1)
          (X4 b (k + 2) (Finsupp.single v 1)) =
            X4 b (k + 1)
              (X2 V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : X13 V (k + 1)) :
    X2 V (k + 1) (X16 b (k + 1) c) +
      X16 b k (X2 V k c) =
        c - X4 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (X2 V 1).comp (X16 b 1) +
          (X16 b 0).comp (X2 V 0) =
          LinearMap.id - X4 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V 1
            (X16 b 1 (Finsupp.single v 1)) +
          X16 b 0 (X2 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - X4 b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : X2 V 0
            (Finsupp.single v 1 - X4 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (X2 V (k + 2)).comp
          (X16 b (k + 2)) +
          (X16 b (k + 1)).comp (X2 V (k + 1)) =
          LinearMap.id - X4 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V (k + 2)
            (X16 b (k + 2) (Finsupp.single v 1)) +
          X16 b (k + 1)
            (X2 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - X4 b (k + 2) (Finsupp.single v 1)
        have ht := ih (X2 V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : X2 V (k + 1)
            (Finsupp.single v 1 - X4 b (k + 2) (Finsupp.single v 1) -
              X16 b (k + 1)
                (X2 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : X13 V k) :
    X17 k f (X4 b k c) =
      X4 bW k (X17 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (X17 (k + 1) f).comp (X4 b (k + 1)) =
          (X4 bW (k + 1)).comp (X17 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X17 (k + 1) f
            (X4 b (k + 1) (Finsupp.single v 1)) =
          X4 bW (k + 1)
            (X17 (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : X13 V k) :
    X17 (k + 1) f (X16 b k c) =
      X16 bW k (X17 k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (X17 (k + 2) f).comp (X16 b (k + 1)) =
          (X16 bW (k + 1)).comp (X17 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X17 (k + 2) f
            (X16 b (k + 1) (Finsupp.single v 1)) =
          X16 bW (k + 1)
            (X17 (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (X17 (k + 1) f).map_sub,
          (X17 (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : X13 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (X4 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (X2 V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [integralOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • X18 k (b k v)
        (X4 b k
          (X2 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (X4 b k
          (X2 V k (Finsupp.single v 1)))).support at hwcone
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

def X10 (n : Nat) : Fin (n + 1) → X3 n :=
  fun i => stdSimplex.vertex (S := Real) i

def X6 (d n : Nat)
    (v : Fin (n + 1) → X3 d) : X3 d := by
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

def X8 {d n : Nat}
    (v : Fin (n + 1) → X3 d) :
    C(X3 n, X3 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → X3 d) :
    (X6 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → X3 d) :
    X6 d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → X3 d) (x : X3 n) :
    (X8 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → X3 d) (i : Fin (n + 1)) :
    X8 v (X10 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [X8, X10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    X8 (X10 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [X8, X10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → X3 d)
    (w : Fin (k + 1) → X3 n) :
    (X8 v).comp (X8 w) =
      X8 (fun i => X8 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → X3 d)
    (w : Fin (k + 1) → X3 n) :
    X8 v (X6 n k w) =
      X6 d k (fun i => X8 v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → X3 d) (i : Fin (n + 2)) :
    (X8 v).comp (X22 n i) =
      X8 (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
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
    (v : Fin (n + 1) → X3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : X3 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (X6 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (X6 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (X6 d n v).val (v j).val ≤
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
      Metric.closedBall (X6 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (X6 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → X3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : X3 n) : dist (X8 v x)
      (X8 v y) ≤ D := by
  have _ := hD
  have hmem (z : X3 n) :
      (X8 v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [integralSimplexAffine_apply]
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
    (v : Fin (n + 1) → X3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → X3 d)
    (hw : w ∈ (X4 (X6 d)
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
      rw [integralOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → X3 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => X3 d)
            (X6 d (n + 1) v) t)
        (X4 (X6 d) (n + 1)
          (X2 (X3 d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [integralOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (X3 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → X3 d)
          (hu : Set.range u ⊆ A) : X6 d m u ∈ A := by
        change (X6 d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [integralSimplexBarycenter_val, Finset.smul_sum]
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
        integralOrderedSubdivision_support (X6 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (X6 d (n + 1) v) (t j) ≤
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
    (r : Nat) (v : Fin (n + 1) → X3 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → X3 d)
    (hw : w ∈ (((X4 (X6 d)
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
      let c := ((X4 (X6 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • X18 n
        (X6 d n u)
        (X4 (X6 d) n
          (X2 (X3 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (X4 (X6 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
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

def X9 (d n : Nat) (s : C(X3 d, X)) :
    X13 (X3 d) (n + 1) →ₗ[Int]
      (X0 X).X n :=
  letI : MulAction Int ((X0 X).X n) :=
    ((X0 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (X0 X).X n) Int
    (fun v : Fin (n + 1) → X3 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (X0 X).X n)
        (X1 (s.comp (X8 v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(X3 d, X))
    (v : Fin (n + 1) → X3 d) (a : Int) :
    X9 d n s (Finsupp.single v a) =
      a • X1 (s.comp (X8 v)) (ULift.up 1) := by
  simp only [X9, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((X0 X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(X3 d, X))
    (c : X13 (X3 d) (n + 2)) :
    (X0 X).d (n + 1) n (X9 d (n + 1) s c) =
      X9 d n s
        (X2 (X3 d) (n + 1) c) := by
  have h : ((X0 X).d (n + 1) n).hom.comp
        (X9 d (n + 1) s) =
      (X9 d n s).comp
        (X2 (X3 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (X0 X).d (n + 1) n
        (X9 d (n + 1) s (Finsupp.single v 1)) =
      X9 d n s
        (X2 (X3 d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (X30.{u} ⟶ (X0 X).X n) →+
        (X0 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (X8 v)))
    rw [map_sum] at hg
    change (X0 X).d (n + 1) n
      (X1 (s.comp (X8 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (X0 X).X n => ((-1 : Int) ^ i.val) • x)
    change X1
        (s.comp ((X8 v).comp (X22 n i)))
          (ULift.up 1) =
      X1 (s.comp (X8 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → X3 e) (s : C(X3 e, X))
    (c : X13 (X3 d) (n + 1)) :
    X9 d n (s.comp (X8 v)) c =
      X9 e n s
        (X17 (n + 1) (X8 v) c) := by
  have h : X9 d n (s.comp (X8 v)) =
      (X9 e n s).comp
        (X17 (n + 1) (X8 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change X9 d n (s.comp (X8 v))
        (Finsupp.single w a) =
      X9 e n s
        (X17 (n + 1) (X8 v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (X0 X).X n => a • x)
    change X1
        (s.comp ((X8 v).comp (X8 w)))
          (ULift.up 1) =
      X1
        (s.comp (X8 ((X8 v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(X3 d, X)) (hs : X39 U s)
    (c : X13 (X3 d) (n + 1)) :
    X9 d n s c ∈ X7 U n := by
  classical
  have hgen (v : Fin (n + 1) → X3 d) (a : Int) :
      X9 d n s (Finsupp.single v a) ∈
        X7 U n := by
    rw [integralTupleRealization_single]
    apply (X7 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (X8 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨X8 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change X9 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ X7 U n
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

def X14 (X : Type u) [TopologicalSpace X] :
    X0 X ⟶ X0 X := by
  classical
  let R (n : Nat) (s : C(X3 n, X)) :=
    X9 n n s
      (X4 (X6 n) (n + 1)
        (Finsupp.single (X10 n) 1))
  let F (n : Nat) : (X0 X).X n ⟶ (X0 X).X n :=
    letI : MulAction Int ((X0 X).X n) :=
      ((X0 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (X0 X).X n) Int
        (fun s : C(X3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X0 X).X n) (R n s))).comp
        (X11 X n).toLinearMap)
  have hF (n : Nat) (s : C(X3 n, X)) (a : ULift.{u} Int) :
      F n (X1 s a) = a.down • R n s := by
    let : MulAction Int ((X0 X).X n) :=
      ((X0 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X n) Int
      (fun t : C(X3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X n) (R n t)))
      (X11 X n (X1 s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((X0 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(X3 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (X22 n i)) =
        X9 (n + 1) n s
          (X4 (X6 (n + 1)) (n + 1)
            (Finsupp.single (X10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := X10 (n + 1) ∘ i.succAbove
    have hw : X8 w = X22 n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (X10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → X3 n) :
        X8 w (X6 n k v) =
          X6 (n + 1) k (X8 w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : X8 w ∘ X10 n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (X6 n)
        (X6 (n + 1)) (X8 w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(X3 (n + 1), X)) :
      (X0 X).d (n + 1) n
          (F (n + 1) (X1 s (ULift.up 1))) =
        F n ((X0 X).d (n + 1) n
          (X1 s (ULift.up 1))) := by
    let ev : (X30.{u} ⟶ (X0 X).X n) →+
        (X0 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (X0 X).d (n + 1) n
      (X1 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (X1 (s.comp (X22 n i)))) =
        R n (s.comp (X22 n i)) := by
      change F n (X1 (s.comp (X22 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (X0 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (X1 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (X0 X).d (j + 1) j))))) =
    (CategoryStruct.comp (X1 s ) ( ((CategoryStruct.comp ((X0 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (X0 X).d (j + 1) j (F (j + 1) (X1 s a)) =
    F j ((X0 X).d (j + 1) j (X1 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (X0 X).X j => a.down • c) (hunit j s)

def X32 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (X0 X)) (X14 X) := by
  classical
  let R (n : Nat) (s : C(X3 n, X)) :=
    X9 n (n + 1) s
      (X16 (X6 n) (n + 1)
        (Finsupp.single (X10 n) 1))
  let T (n : Nat) : (X0 X).X n ⟶ (X0 X).X (n + 1) :=
    letI : MulAction Int ((X0 X).X (n + 1)) :=
      ((X0 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (X0 X).X (n + 1)) Int
        (fun s : C(X3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X0 X).X (n + 1)) (R n s))).comp
        (X11 X n).toLinearMap)
  let P (i j : Nat) : (X0 X).X i ⟶ (X0 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (X0 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(X3 n, X)) (a : ULift.{u} Int) :
      T n (X1 s a) = a.down • R n s := by
    let : MulAction Int ((X0 X).X (n + 1)) :=
      ((X0 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X (n + 1)) Int
      (fun t : C(X3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X (n + 1)) (R n t)))
      (X11 X n (X1 s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((X0 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(X3 n, X)) :
      (X14 X).f n (X1 s (ULift.up 1)) =
        X9 n n s
          (X4 (X6 n) (n + 1)
            (Finsupp.single (X10 n) 1)) := by
    let Q (t : C(X3 n, X)) :=
      X9 n n t
        (X4 (X6 n) (n + 1)
          (Finsupp.single (X10 n) 1))
    let : MulAction Int ((X0 X).X n) :=
      ((X0 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X n) Int
      (fun t : C(X3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X n) (Q t)))
      (X11 X n (X1 s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((X0 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(X3 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (X22 n i)) =
        X9 (n + 1) (n + 1) s
          (X16 (X6 (n + 1)) (n + 1)
            (Finsupp.single (X10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := X10 (n + 1) ∘ i.succAbove
    have hw : X8 w = X22 n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (X10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → X3 n) :
        X8 w (X6 n k v) =
          X6 (n + 1) k (X8 w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : X8 w ∘ X10 n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (X6 n)
        (X6 (n + 1)) (X8 w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(X3 n, X)) :
      X1 s (ULift.up 1) =
        (dNext n P + prevD n P + (X14 X).f n)
          (X1 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (X1 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change X1 s (ULift.up 1) =
          0 + (X0 X).d 1 0 (T 0 (X1 s (ULift.up 1))) +
            (X14 X).f 0 (X1 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (X30.{u} ⟶ (X0 X).X n) →+
            (X0 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (X0 X).d (n + 1) n
          (X1 s (ULift.up 1)) = _ at hd
        have htd : T n ((X0 X).d (n + 1) n
            (X1 s (ULift.up 1))) =
          X9 (n + 1) (n + 1) s
            (X16 (X6 (n + 1)) (n + 1)
              (X2 (X3 (n + 1)) (n + 1)
                (Finsupp.single (X10 (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (X1 (s.comp (X22 n i)))) =
              R n (s.comp (X22 n i)) := by
            change T n
              (X1 (s.comp (X22 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (X0 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (X9 (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (X6 (n + 1))
            (n + 1) (Finsupp.single (X10 (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change X1 s (ULift.up 1) =
          T n ((X0 X).d (n + 1) n (X1 s (ULift.up 1))) +
            (X0 X).d (n + 2) (n + 1)
              (T (n + 1) (X1 s (ULift.up 1))) +
            (X14 X).f (n + 1)
              (X1 s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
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
    change (CategoryStruct.comp (X1 s ) ( 𝟙 ((X0 X).X n))) =
      (CategoryStruct.comp (X1 s ) (
        (dNext n P + prevD n P + (X14 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change X1 s a =
      (dNext n P + prevD n P + (X14 X).f n)
        (X1 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (X0 X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    X0 X ⟶ X0 X :=
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X14 X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (X0 X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X14 X)
  let T := X32 X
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
  have hc (r i : Nat) : 𝟙 ((X0 X).X i) =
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

theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (X0 X).X n) (hc : c ∈ X7 U n) :
    (X14 X).f n c ∈ X7 U n := by
  have hle : X7 U n ≤
      (X7 U n).comap ((X14 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (X14 X).f n
      (X1 s.val (ULift.up 1)) ∈ X7 U n
    have hS : (X14 X).f n
        (X1 s.val (ULift.up 1)) =
      X9 n n s.val
        (X4 (X6 n) (n + 1)
          (Finsupp.single (X10 n) 1)) := by
      let Q (t : C(X3 n, X)) :=
        X9 n n t
          (X4 (X6 n) (n + 1)
            (Finsupp.single (X10 n) 1))
      let : MulAction Int ((X0 X).X n) :=
        ((X0 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (X0 X).X n) Int
        (fun t : C(X3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X0 X).X n) (Q t)))
        (X11 X n (X1 s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((X0 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (X0 X).X i) (hc : c ∈ X7 U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ X7 U j := by
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X14 X)
  have hpow (r n : Nat) (c : (X0 X).X n)
      (hc : c ∈ X7 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ X7 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (X0 X).X a)
      (hc : c ∈ X7 U a) :
      (X32 X).hom a b c ∈ X7 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : X7 U a ≤ (X7 U (a + 1)).comap
          ((X32 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (X32 X).hom a (a + 1)
          (X1 s.val (ULift.up 1)) ∈ X7 U (a + 1)
        have hgen : (X32 X).hom a (a + 1)
            (X1 s.val (ULift.up 1)) =
          X9 a (a + 1) s.val
            (X16 (X6 a) (a + 1)
              (Finsupp.single (X10 a) 1)) := by
          let Q (t : C(X3 a, X)) :=
            X9 a (a + 1) t
              (X16 (X6 a) (a + 1)
                (Finsupp.single (X10 a) 1))
          let : MulAction Int ((X0 X).X (a + 1)) :=
            ((X0 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [X32, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (X0 X).X (a + 1)) Int
            (fun t : C(X3 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (X0 X).X (a + 1)) (Q t)))
            (X11 X a (X1 s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((X0 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(X32 X).zero a b hab]
      exact (X7 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (X32 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (X0 X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ X7 U n := by
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X14 X)
  have hS (m : Nat) (s : C(X3 m, X)) :
      (X14 X).f m (X1 s (ULift.up 1)) =
        X9 m m s
          (X4 (X6 m) (m + 1)
            (Finsupp.single (X10 m) 1)) := by
    let Q (t : C(X3 m, X)) :=
      X9 m m t
        (X4 (X6 m) (m + 1)
          (Finsupp.single (X10 m) 1))
    let : MulAction Int ((X0 X).X m) :=
      ((X0 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X m) Int
      (fun t : C(X3 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X m) (Q t)))
      (X11 X m (X1 s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((X0 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(X3 d, X))
      (b : X13 (X3 d) (m + 1)) :
      (X14 X).f m (X9 d m s b) =
        X9 d m s
          (X4 (X6 d) (m + 1) b) := by
    have he : ((X14 X).f m).hom.comp
          (X9 d m s) =
        (X9 d m s).comp
          (X4 (X6 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (X14 X).f m
          (X9 d m s (Finsupp.single w 1)) =
        X9 d m s
          (X4 (X6 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → X3 m) :
          X8 w (X6 m k v) =
            X6 d k (X8 w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : X8 w ∘ X10 m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (X6 m)
          (X6 d) (X8 w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(X3 d, X))
      (b : X13 (X3 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (X9 d m s b) =
        X9 d m s
          ((X4 (X6 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (X14 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (X9 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (X0 X).X m)
      (hb : b ∈ X7 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ X7 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(X3 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (X1 s (ULift.up 1)) ∈ X7 U n := by
    cases n with
    | zero =>
        have hx : s (X10 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : X39 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (X10 0 0)] using hi
        refine ⟨0, ?_⟩
        change X1 s (ULift.up 1) ∈ X7 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (X3 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (X4 (X6 (m + 1))
          (m + 2) ^ r) (Finsupp.single (X10 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (X10 (m + 1) i)
              (X10 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (X10 (m + 1) i).property
            (X10 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → X3 (m + 1)) (hw : w ∈ b.support) :
            X39 U (s.comp (X8 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (X10 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (X8 w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (X10 (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : X9 (m + 1) (m + 1) s
            (Finsupp.single (X10 (m + 1)) 1) =
              X1 s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change X9 (m + 1) (m + 1) s b ∈ X7 U (m + 1)
        rw [← Finsupp.sum_single b]
        change X9 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ X7 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (X7 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (X11 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ X7 U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := X11 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (X1 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (X7 U n).toAddSubgroup.zsmul_mem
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
    (c : (X0 X).X n)
    (hc : (X0 X).d n (n - 1) c = 0)
    (hsmall : c ∈ X7 U n)
    (b : (X0 X).X (n + 1))
    (hb : (X0 X).d (n + 1) n b = c) :
    ∃ b' : (X0 X).X (n + 1),
      b' ∈ X7 U (n + 1) ∧
      (X0 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := X0 X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (X7 U (n + 1)).add_mem hk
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
    IsIso (HomologicalComplex.homologyMap (X21 U) n) := by
  let K := X0 X
  let L := X36 U
  let f := X21 U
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
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := integralSubdivisionIterate X k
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
        (integralIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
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
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (X21 U) := by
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

variable {X : Type u} [TopologicalSpace X]

end Poincare.Topology
end 

end FzIntegralExcision

noncomputable section FzIntegralMayerVietoris

/-!
# Relative Mayer--Vietoris chain algebra

For two subsets `A,B` of a space, this file builds the actual intermediate
quotient

`C(B)/C(A ∩ B) -> C(X)/C(A) -> Q(A,B)`

and the signed map from the two relative complexes into `Q(A,B)`.  The
degreewise exactness is proved from the free singular-chain support
identities.  The subsequent comparison of `Q(A,B)` with the relative complex
of `A ∪ B` is an excision theorem and is deliberately kept separate.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralNestedInclusion {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨a.val, h a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def X15 {A B : Set X} (h : A ⊆ B) :
    X0 A ⟶ X0 B :=
  X12.map (integralNestedInclusion h)

@[simp]
theorem integralNestedChains_subspaceChains {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (X15 h ) ( X5 B)) = X5 A := by
  rw [X15, X5, ← X12.map_comp]
  rfl

abbrev integralNestedQuotient {A B : Set X} (h : A ⊆ B) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (X15 h)

def integralNestedToRelative {A B : Set X} (h : A ⊆ B) :
    integralNestedQuotient h ⟶ X29 A :=
  cokernel.desc (X15 h)
    ((CategoryStruct.comp (X5 B ) ( X19 A))) (by
      rw [← Category.assoc, integralNestedChains_subspaceChains,
        cokernel.condition])

@[simp]
theorem integralNestedToRelative_projection {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (cokernel.π (X15 h) ) ( integralNestedToRelative h)) =
      (CategoryStruct.comp (X5 B ) ( X19 A)) :=
  cokernel.π_desc _ _ _

def integralRelativeRestriction {A B : Set X} (h : A ⊆ B) :
    X29 A ⟶ X29 B :=
  X41 (ContinuousMap.id X) (show Set.MapsTo (ContinuousMap.id X) A B from
    fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)

@[simp]
theorem integralRelativeRestriction_projection {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (X19 A ) ( integralRelativeRestriction h)) =
      X19 B := by
  change (CategoryStruct.comp (X19 A ) (
    X41 (ContinuousMap.id X) _)) = X19 B
  have hm := integralRelativeMap_projection (ContinuousMap.id X)
    (A := A) (B := B)
    (show Set.MapsTo (ContinuousMap.id X) A B from
      fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
  rw [hm]
  change (CategoryStruct.comp (X12.map (𝟙 (TopCat.of X)) ) ( X19 B)) = _
  simp

def X37 (A B : Set X) :
    X29 ((Subtype.val : B → X) ⁻¹' A) ⟶
      X29 A :=
  X41 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
      (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)

@[simp]
theorem integralPairInclusion_projection (A B : Set X) :
    (CategoryStruct.comp (X19 ((Subtype.val : B → X) ⁻¹' A) ) (
        X37 A B)) =
      (CategoryStruct.comp (X5 B ) ( X19 A)) := by
  change (CategoryStruct.comp (X19 ((Subtype.val : B → X) ⁻¹' A) ) (
    X41 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) _)) = _
  have hm := integralRelativeMap_projection
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
    (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)
  rw [hm]
  rfl

abbrev integralSumQuotient (A B : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (X37 A B)

abbrev integralSumProjection (A B : Set X) :
    X29 A ⟶ integralSumQuotient A B :=
  cokernel.π (X37 A B)

def X33 (A B : Set X) :
    X0 X ⟶ integralSumQuotient A B :=
  (CategoryStruct.comp (X19 A ) ( integralSumProjection A B))

@[simp]
theorem integralSubspace_sumAmbientProjection_left (A B : Set X) :
    (CategoryStruct.comp (X5 A ) ( X33 A B)) = 0 := by
  simp [X33, ← Category.assoc]

@[simp]
theorem integralSubspace_sumAmbientProjection_right (A B : Set X) :
    (CategoryStruct.comp (X5 B ) ( X33 A B)) = 0 := by
  rw [X33, ← Category.assoc,
    ← integralPairInclusion_projection, Category.assoc,
    cokernel.condition, comp_zero]

theorem integralProjection_surjective {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) :
    Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem integralProjection_eq_zero_iff
    {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) (x : D.X n) :
    (cokernel.π f).f n x = 0 ↔ ∃ y, f.f n y = x := by
  have h := (ShortComplex.cokernelSequence_exact f).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨y, rfl⟩
    exact congrArg (fun q => q.f n y) (cokernel.condition f)

theorem integralPairInclusion_injective (A B : Set X) (n : Nat) :
    Function.Injective ((X37 A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨b, rfl⟩ := integralProjection_surjective
    (X5 ((Subtype.val : B → X) ⁻¹' A)) n x
  have hn := congrArg (fun f => f.f n b) (integralPairInclusion_projection A B)
  change (X37 A B).f n
      ((X19 ((Subtype.val : B → X) ⁻¹' A)).f n b) =
    (X19 A).f n ((X5 B).f n b) at hn
  rw [hn] at hx
  obtain ⟨a, ha⟩ := (integralProjection_eq_zero_iff
    (X5 A) n _).mp hx
  have hb : (X5 B).f n b ∈
      LinearMap.range ((X5 A).f n).hom := ⟨a, ha⟩
  have hb' : b ∈ LinearMap.range
      ((X5 ((Subtype.val : B → X) ⁻¹' A)).f n).hom :=
    (integralSubspaceChains_range_preimage A B n b).mp hb
  exact (integralProjection_eq_zero_iff
    (X5 ((Subtype.val : B → X) ⁻¹' A)) n _).mpr hb'

instance integralPairInclusion_mono (A B : Set X) :
    Mono (X37 A B) :=
  HomologicalComplex.mono_of_mono_f _ (fun n =>
    (ModuleCat.mono_iff_injective _).mpr (integralPairInclusion_injective A B n))

def integralSumRightProjection (A B : Set X) :
    X29 B ⟶ integralSumQuotient A B :=
  cokernel.desc (X5 B) (X33 A B)
    (integralSubspace_sumAmbientProjection_right A B)

@[simp]
theorem integralProjection_sumRightProjection (A B : Set X) :
    (CategoryStruct.comp (X19 B ) ( integralSumRightProjection A B)) =
      X33 A B :=
  cokernel.π_desc _ _ _

theorem integralBiprod_component_ext {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    {n : Nat} {x y : (C ⊞ D).X n}
    (h₁ : (biprod.fst : C ⊞ D ⟶ C).f n x =
      (biprod.fst : C ⊞ D ⟶ C).f n y)
    (h₂ : (biprod.snd : C ⊞ D ⟶ D).f n x =
      (biprod.snd : C ⊞ D ⟶ D).f n y) :
    x = y := by
  have ht (z : (C ⊞ D).X n) := congrArg (fun f => f z) (biprod_total_f C D n)
  exact (ht x).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : C ⟶ C ⊞ D).f n) h₁)
    (congrArg ((biprod.inr : D ⟶ C ⊞ D).f n) h₂)).trans (ht y))

def integralSumComparison (A B : Set X) :
    integralSumQuotient A B ⟶ X29 (A ∪ B) :=
  cokernel.desc (X37 A B)
    (integralRelativeRestriction (Set.subset_union_left : A ⊆ A ∪ B)) (by
      apply (cancel_epi
        (X19 ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, integralPairInclusion_projection, Category.assoc,
        integralRelativeRestriction_projection,
        ← integralNestedChains_subspaceChains
          (Set.subset_union_right : B ⊆ A ∪ B), Category.assoc,
        cokernel.condition]
      simp
    )

@[simp]
theorem integralSumProjection_comparison (A B : Set X) :
    (CategoryStruct.comp (integralSumProjection A B ) ( integralSumComparison A B)) =
      integralRelativeRestriction (Set.subset_union_left : A ⊆ A ∪ B) :=
  cokernel.π_desc _ _ _

end Poincare.Topology
end 

end FzIntegralMayerVietoris

noncomputable section FzIntegralOpenMayerVietoris

/-!
# Integral chains of an open cover

The signed intersection map and the sum map form a short exact sequence
with the actual small-chain complex. Openness is needed only when comparing
that complex with all singular chains.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralCoverMemberChains {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    X0 A ⟶ X36 U where
  f n := by
    letI : Module Int (X7 U n) := (X7 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (X7 U n)
      ((X5 A).f n).hom (fun c =>
        integralSubspaceChains_range_le_small U A i hi n ⟨c, rfl⟩))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f => f c) ((X5 A).comm i j)

@[simp]
theorem integralCoverMemberChains_inclusion {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    CategoryStruct.comp (integralCoverMemberChains U A i hi) (X21 U) =
      X5 A := by
  ext n c
  rfl

abbrev X25 (A B : Set X) : Bool → Set X :=
  fun b => if b then A else B

def X23 (A B : Set X) :
    X0 ↥(A ∩ B) ⟶ X0 A ⊞ X0 B :=
  biprod.lift
    (X15 (Set.inter_subset_left : A ∩ B ⊆ A))
    (-X15 (Set.inter_subset_right : A ∩ B ⊆ B))

def X35 (A B : Set X) :
    X0 A ⊞ X0 B ⟶
      X36 (X25 A B) :=
  biprod.desc
    (integralCoverMemberChains (X25 A B) A true (fun _ h => h))
    (integralCoverMemberChains (X25 A B) B false (fun _ h => h))

@[simp]
theorem integralOpenSum_inclusion (A B : Set X) :
    (CategoryStruct.comp (X35 A B ) ( X21 (X25 A B))) =
      biprod.desc (X5 A) (X5 B) := by
  apply biprod.hom_ext' <;> simp [X35] <;> exact integralCoverMemberChains_inclusion _ _ _ _

@[simp]
theorem integralOpenDifference_sum (A B : Set X) :
    (CategoryStruct.comp (X23 A B ) ( X35 A B)) = 0 := by
  let := integralSmallChainInclusion_mono (X25 A B)
  apply (cancel_mono (X21 (X25 A B))).mp
  rw [Category.assoc, integralOpenSum_inclusion, zero_comp]
  simp [X23, biprod.lift_desc, Preadditive.neg_comp]

def integralOpenChainSequence (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (X23 A B) (X35 A B)
    (integralOpenDifference_sum A B)

theorem integralNestedChains_injective {A B : Set X} (h : A ⊆ B) (n : Nat) :
    Function.Injective ((X15 h).f n) := by
  let := integralSubspaceChains_mono A
  intro a b hab
  apply (ModuleCat.mono_iff_injective ((X5 A).f n)).mp inferInstance
  have hcomp := congrArg (fun f => f.f n) (integralNestedChains_subspaceChains h)
  exact (congrArg (fun f => f a) hcomp).symm.trans
    ((congrArg ((X5 B).f n) hab).trans
      (congrArg (fun f => f b) hcomp))

theorem integralOpenDifference_injective (A B : Set X) (n : Nat) :
    Function.Injective ((X23 A B).f n) := by
  intro a b hab
  apply integralNestedChains_injective (Set.inter_subset_left : A ∩ B ⊆ A) n
  have h := congrArg ((biprod.fst : X0 A ⊞ X0 B ⟶ _).f n) hab
  have hf := congrArg (fun f => f.f n)
    (show (CategoryStruct.comp (X23 A B ) ( biprod.fst)) =
      X15 (Set.inter_subset_left : A ∩ B ⊆ A) by
      simp [X23])
  exact (congrArg (fun f => f a) hf).symm.trans
    (h.trans (congrArg (fun f => f b) hf))

theorem integralOpenSum_inclusion_apply (A B : Set X) (n : Nat)
    (y : (X0 A ⊞ X0 B).X n) :
    (X21 (X25 A B)).f n
      ((X35 A B).f n y) =
    (X5 A).f n
      ((biprod.fst : X0 A ⊞ X0 B ⟶ X0 A).f n y) +
    (X5 B).f n
      ((biprod.snd : X0 A ⊞ X0 B ⟶ X0 B).f n y) := by
  have h : (CategoryStruct.comp (X35 A B ) (
      X21 (X25 A B))) =
      (CategoryStruct.comp (biprod.fst ) ( X5 A)) + (CategoryStruct.comp (biprod.snd ) ( X5 B)) := by
    rw [integralOpenSum_inclusion]
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
  exact congrArg (fun f => f.f n y) h

theorem integralOpenChainSequence_shortExact (A B : Set X) :
    (integralOpenChainSequence A B).ShortExact := by
  let := integralSubspaceChains_mono A
  let := integralSubspaceChains_mono B
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let a := (biprod.fst : X0 A ⊞ X0 B ⟶ X0 A).f n y
    let b := (biprod.snd : X0 A ⊞ X0 B ⟶ X0 B).f n y
    have hz : (X5 A).f n a + (X5 B).f n b = 0 := by
      have h := integralOpenSum_inclusion_apply A B n y
      change (X35 A B).f n y = 0 at hy
      rw [hy, map_zero] at h
      exact h.symm
    have ha : (X5 A).f n a ∈
        LinearMap.range ((X5 A).f n).hom ⊓
          LinearMap.range ((X5 B).f n).hom := by
      refine ⟨⟨a, rfl⟩, ⟨-b, ?_⟩⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    rw [integralSubspaceChains_range_inf] at ha
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, ?_⟩
    apply integralBiprod_component_ext
    · have hf := congrArg (fun f => f.f n c)
        (show (CategoryStruct.comp (X23 A B ) ( biprod.fst)) =
          X15 (Set.inter_subset_left : A ∩ B ⊆ A) by
          simp [X23])
      change (biprod.fst : X0 A ⊞ X0 B ⟶ X0 A).f n
        ((X23 A B).f n c) = a
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((X5 A).f n)).mp inferInstance
      exact (congrArg (fun f => f.f n c)
        (integralNestedChains_subspaceChains (Set.inter_subset_left : A ∩ B ⊆ A))).trans hc
    · have hf := congrArg (fun f => f.f n c)
        (show (CategoryStruct.comp (X23 A B ) ( biprod.snd)) =
          -X15 (Set.inter_subset_right : A ∩ B ⊆ B) by
          simp [X23])
      change (biprod.snd : X0 A ⊞ X0 B ⟶ X0 B).f n
        ((X23 A B).f n c) = b
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((X5 B).f n)).mp inferInstance
      change (X5 B).f n
        (-((X15 (Set.inter_subset_right : A ∩ B ⊆ B)).f n c)) = _
      rw [map_neg]
      have hc' := congrArg (fun f => f.f n c)
        (integralNestedChains_subspaceChains (Set.inter_subset_right : A ∩ B ⊆ B))
      change (X5 B).f n
        ((X15 (Set.inter_subset_right : A ∩ B ⊆ B)).f n c) =
          (X5 (A ∩ B)).f n c at hc'
      rw [hc', hc]
      exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hz)
  · exact (ModuleCat.mono_iff_injective _).mpr (integralOpenDifference_injective A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let c : (X0 X).X n := z.val
    have hz : c ∈ X7 (X25 A B) n := z.property
    rw [integralSmallChains_two_eq_sup] at hz
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hz
    refine ⟨(biprod.inl : X0 A ⟶ X0 A ⊞ X0 B).f n a +
      (biprod.inr : X0 B ⟶ X0 A ⊞ X0 B).f n b, ?_⟩
    apply Subtype.ext
    change (X21 (X25 A B)).f n
      ((X35 A B).f n _) = z.val
    rw [map_add, map_add]
    have hA := congrArg (fun f => f.f n a)
      (show (CategoryStruct.comp (biprod.inl ) ( (CategoryStruct.comp (X35 A B ) (
        X21 (X25 A B))))) = X5 A by
        simp)
    have hB := congrArg (fun f => f.f n b)
      (show (CategoryStruct.comp (biprod.inr ) ( (CategoryStruct.comp (X35 A B ) (
        X21 (X25 A B))))) = X5 B by
        simp)
    exact (congrArg₂ (· + ·) hA hB).trans hab

theorem integralOpenComparison_quasiIso (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    QuasiIso (X21 (X25 A B)) := by
  apply integralSmallChainInclusion_quasiIso
  · intro b
    cases b <;> assumption
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ A ∪ B := hcover ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

def integralOpenHomologyIso (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    (X36 (X25 A B)).homology n ≅
      X24 X n := by
  let := integralOpenComparison_quasiIso A B hA hB hcover
  exact asIso (homologyMap (X21 (X25 A B)) n)


end Poincare.Topology
end 

end FzIntegralOpenMayerVietoris

noncomputable section FzIntegralOpenUnionMayerVietoris

/-! # Mayer--Vietoris for an arbitrary open union

The ordinary open-cover sequence is run on the union subtype.  Its signed
difference and sum are therefore literal nested inclusion maps, while the
small-chain comparison identifies the target with ordinary homology of the
union.
-/


section
open CategoryTheory Limits HomologicalComplex Set

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

abbrev X40 (U V : Set X) := U ∪ V

abbrev X27 (U V : Set X) : Set (X40 U V) :=
  (Subtype.val : X40 U V → X) ⁻¹' U

abbrev X26 (U V : Set X) : Set (X40 U V) :=
  (Subtype.val : X40 U V → X) ⁻¹' V

theorem integralOpenUnionLeft_open (U V : Set X) (hU : IsOpen U) :
    IsOpen (X27 U V) :=
  hU.preimage continuous_subtype_val

theorem integralOpenUnionRight_open (U V : Set X) (hV : IsOpen V) :
    IsOpen (X26 U V) :=
  hV.preimage continuous_subtype_val

omit [TopologicalSpace X] in
theorem integralOpenUnion_cover (U V : Set X) :
    X27 U V ∪ X26 U V = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rcases x.property with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

abbrev integralOpenUnionIntersection (U V : Set X) : Set (X40 U V) :=
  X27 U V ∩ X26 U V

def integralOpenUnionChainSequence (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  integralOpenChainSequence (X27 U V) (X26 U V)

theorem integralOpenUnionChainSequence_shortExact
    (U V : Set X) :
    (integralOpenUnionChainSequence U V).ShortExact :=
  integralOpenChainSequence_shortExact
    (X27 U V) (X26 U V)

def integralOpenUnionHomologyIso
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (X36 (X25
      (X27 U V) (X26 U V))).homology n ≅
      X24 (X40 U V) n :=
  integralOpenHomologyIso (X27 U V) (X26 U V)
    (integralOpenUnionLeft_open U V hU) (integralOpenUnionRight_open U V hV)
    (integralOpenUnion_cover U V) n

def integralOpenUnionLeftHomeomorph (U V : Set X) :
    X27 U V ≃ₜ U :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def integralOpenUnionRightHomeomorph (U V : Set X) :
    X26 U V ≃ₜ V :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def X31 (U V : Set X) :
    integralOpenUnionIntersection U V ≃ₜ ↥(U ∩ V) :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def X28 (U V : Set X) (n : Nat) :
    X24 ↥(U ∩ V) n ⟶ X24 U n ⊞ X24 V n :=
  biprod.lift
    (homologyMap (X15 (Set.inter_subset_left : U ∩ V ⊆ U)) n)
    (-homologyMap (X15 (Set.inter_subset_right : U ∩ V ⊆ V)) n)

def X38 (U V : Set X) (n : Nat) :
    X24 U n ⊞ X24 V n ⟶ X24 ↥(U ∪ V) n :=
  biprod.desc
    (homologyMap (X15 (Set.subset_union_left : U ⊆ U ∪ V)) n)
    (homologyMap (X15 (Set.subset_union_right : V ⊆ U ∪ V)) n)

def X34 (U V : Set X) (n : Nat) :
    (X0 (X27 U V) ⊞
      X0 (X26 U V)).homology n ≅
        X24 U n ⊞ X24 V n where
  hom := biprod.lift
    ((CategoryStruct.comp (homologyMap biprod.fst n ) (
      (X20 (integralOpenUnionLeftHomeomorph U V) n).hom)))
    ((CategoryStruct.comp (homologyMap biprod.snd n ) (
      (X20 (integralOpenUnionRightHomeomorph U V) n).hom)))
  inv := biprod.desc
    ((CategoryStruct.comp ((X20 (integralOpenUnionLeftHomeomorph U V) n).inv ) (
      homologyMap biprod.inl n)))
    ((CategoryStruct.comp ((X20 (integralOpenUnionRightHomeomorph U V) n).inv ) (
      homologyMap biprod.inr n)))
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total,
      homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, ← homologyMap_comp_assoc]

theorem integralOpenUnionHomologyLeft_intersection (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (X15
      (Set.inter_subset_left : integralOpenUnionIntersection U V ⊆
        X27 U V)) n ) (
      (X20 (integralOpenUnionLeftHomeomorph U V) n).hom)) =
    (CategoryStruct.comp ((X20 (X31 U V) n).hom ) (
      homologyMap (X15 (Set.inter_subset_left : U ∩ V ⊆ U)) n)) := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X12.map _ ) ( X12.map _)) =
    (CategoryStruct.comp (X12.map _ ) ( X12.map _))
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyRight_intersection (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (X15
      (Set.inter_subset_right : integralOpenUnionIntersection U V ⊆
        X26 U V)) n ) (
      (X20 (integralOpenUnionRightHomeomorph U V) n).hom)) =
    (CategoryStruct.comp ((X20 (X31 U V) n).hom ) (
      homologyMap (X15 (Set.inter_subset_right : U ∩ V ⊆ V)) n)) := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X12.map _ ) ( X12.map _)) =
    (CategoryStruct.comp (X12.map _ ) ( X12.map _))
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyLeft_union (U V : Set X) (n : Nat) :
    (CategoryStruct.comp ((X20 (integralOpenUnionLeftHomeomorph U V) n).hom ) (
      homologyMap (X15 (Set.subset_union_left : U ⊆ U ∪ V)) n)) =
    homologyMap (X5 (X27 U V)) n := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = homologyMap _ n
  rw [← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X12.map _ ) ( X12.map _)) =
    X12.map _
  rw [← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyRight_union (U V : Set X) (n : Nat) :
    (CategoryStruct.comp ((X20 (integralOpenUnionRightHomeomorph U V) n).hom ) (
      homologyMap (X15 (Set.subset_union_right : V ⊆ U ∪ V)) n)) =
    homologyMap (X5 (X26 U V)) n := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = homologyMap _ n
  rw [← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X12.map _ ) ( X12.map _)) =
    X12.map _
  rw [← Functor.map_comp]
  rfl


theorem integralOpenUnionHomologyDifference_transport (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (X23
      (X27 U V) (X26 U V)) n ) (
      (X34 U V n).hom)) =
    (CategoryStruct.comp ((X20 (X31 U V) n).hom ) (
      X28 U V n)) := by
  apply biprod.hom_ext
  · simpa [X34, X28,
      Category.assoc, ← homologyMap_comp_assoc, X23] using
      integralOpenUnionHomologyLeft_intersection U V n
  · simpa [X34, X28,
      Category.assoc, ← homologyMap_comp_assoc, X23,
      homologyMap_neg, Preadditive.neg_comp, Preadditive.comp_neg] using
      congrArg Neg.neg (integralOpenUnionHomologyRight_intersection U V n)


theorem integralOpenUnionHomologySum_transport
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (CategoryStruct.comp ((X34 U V n).hom ) (
      X38 U V n)) =
    (CategoryStruct.comp (homologyMap (X35
      (X27 U V) (X26 U V)) n ) (
      (integralOpenUnionHomologyIso U V hU hV n).hom)) := by
  change _ = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, integralOpenSum_inclusion]
  change (CategoryStruct.comp (biprod.lift _ _ ) ( biprod.desc _ _)) = _
  rw [biprod.lift_desc, Category.assoc, Category.assoc,
    integralOpenUnionHomologyLeft_union, integralOpenUnionHomologyRight_union,
    ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add]
  congr 1
  apply biprod.hom_ext' <;> simp [Preadditive.comp_add]

@[simp]
theorem integralOpenUnionHomologyDifference_sum
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (CategoryStruct.comp (X28 U V n ) (
      X38 U V n)) = 0 := by
  apply (cancel_epi
    (X20 (X31 U V) n).hom).mp
  rw [← Category.assoc, ← integralOpenUnionHomologyDifference_transport,
    Category.assoc, integralOpenUnionHomologySum_transport U V hU hV, ← Category.assoc,
    ← homologyMap_comp, integralOpenDifference_sum, homologyMap_zero, zero_comp, comp_zero]

def integralOpenUnionHomologyMayerVietoris
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    ShortComplex (ModuleCat.{u} Int) :=
  ShortComplex.mk (X28 U V n)
    (X38 U V n)
    (integralOpenUnionHomologyDifference_sum U V hU hV n)

theorem integralOpenUnionHomologyMayerVietoris_exact
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (integralOpenUnionHomologyMayerVietoris U V hU hV n).Exact := by
  let S := integralOpenUnionChainSequence U V
  let e : (ShortComplex.mk (homologyMap S.f n) (homologyMap S.g n)
      (by rw [← homologyMap_comp, S.zero, homologyMap_zero])) ≅
      integralOpenUnionHomologyMayerVietoris U V hU hV n :=
    ShortComplex.isoMk
      (X20 (X31 U V) n)
      (X34 U V n)
      (integralOpenUnionHomologyIso U V hU hV n)
      (integralOpenUnionHomologyDifference_transport U V n).symm
      (integralOpenUnionHomologySum_transport U V hU hV n)
  exact ShortComplex.exact_of_iso e
    ((integralOpenUnionChainSequence_shortExact U V).homology_exact₂ n)


end Poincare.Topology
end 

end FzIntegralOpenUnionMayerVietoris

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

def X43 : absZ ≅ X12 ⋙ J := by
  let w := (SimplicialObject.whiskering (Type 0) AddCommGrpCat).mapIso freeIso
  let u := Functor.isoWhiskerLeft TopCat.toSSet (Functor.isoWhiskerRight w (alternatingFaceMapComplex _))
  let v := TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)
  let b := Functor.isoWhiskerLeft v (eqToIso (map_alternatingFaceMapComplex U)).symm
  exact (singularChainComplexFunctor AddCommGrpCat).mapIso coeff.symm ≪≫ u ≪≫ b

end IntegralComparison
end 

end RelBridge

noncomputable section HomBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
section
namespace IntegralComparison

def X42 (X : Type) [TopologicalSpace X] (n : Nat) :
    (absZ.obj (TopCat.of X)).homology n ≅ U.obj (X24 X n) :=
  (homologyFunctor AddCommGrpCat _ n).mapIso (X43.app (TopCat.of X)) ≪≫
    ((X0 X).sc n).mapHomologyIso U

lemma forget_homology_natural {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : C ⟶ D) (n : Nat) :
    CategoryStruct.comp (homologyMap (J.map f) n) ((D.sc n).mapHomologyIso U).hom =
    CategoryStruct.comp ((C.sc n).mapHomologyIso U).hom (U.map (homologyMap f n)) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map f) U

end IntegralComparison
end 

end HomBridge

noncomputable section MVBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology Set
open IntegralComparison
section
namespace IntegralComparison

lemma abs_map_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) (n : Nat) :
    CategoryStruct.comp (homologyMap (absZ.map f) n) (X42 Y n).hom =
      CategoryStruct.comp (X42 X n).hom (U.map (homologyMap (X12.map f) n)) := by
  have h0 : CategoryStruct.comp (absZ.map f) (X43.app (TopCat.of Y)).hom =
    CategoryStruct.comp (X43.app (TopCat.of X)).hom (J.map (X12.map f)) :=
    X43.hom.naturality f
  have h := congrArg (fun g => homologyMap g n) h0
  rw [homologyMap_comp,homologyMap_comp] at h
  let a : (J.obj (X0 X)).homology n ⟶ U.obj (X24 X n) :=
    ((X0 X).sc n).mapHomologyIso U |>.hom
  let b : (J.obj (X0 Y)).homology n ⟶ U.obj (X24 Y n) :=
    ((X0 Y).sc n).mapHomologyIso U |>.hom
  have hn : CategoryStruct.comp (homologyMap (J.map (X12.map f)) n) b =
      CategoryStruct.comp a (U.map (homologyMap (X12.map f) n)) :=
    forget_homology_natural _ n
  change CategoryStruct.comp _ (CategoryStruct.comp (homologyMap (X43.app (TopCat.of Y)).hom n) b) =
    CategoryStruct.comp (CategoryStruct.comp (homologyMap (X43.app (TopCat.of X)).hom n) a) _
  rw [←Category.assoc,h,Category.assoc,hn,Category.assoc]

lemma open_union_common_class {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat)
    (a : X24 U n) (b : X24 V n)
    (eq : homologyMap (X15 (subset_union_left : U ⊆ U ∪ V)) n a =
      homologyMap (X15 (subset_union_right : V ⊆ U ∪ V)) n b) :
    ∃ w : X24 (U ∩ V : Set X) n, homologyMap (X15 (inter_subset_left : U ∩ V ⊆ U)) n w = a := by
  let A := X24 U n
  let B := X24 V n
  let P : ModuleCat ℤ := A ⊞ B
  let z : P := (biprod.inl : A ⟶ A ⊞ B) a - (biprod.inr : B ⟶ A ⊞ B) b
  have hz : X38 U V n z = 0 := by
    simp only [X38,z,map_sub,←ConcreteCategory.comp_apply,biprod.inl_desc,biprod.inr_desc,eq,sub_self]
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp (integralOpenUnionHomologyMayerVietoris_exact U V hU hV n) z hz
  change X28 U V n w = z at hw
  refine ⟨w,?_⟩
  have hf : CategoryStruct.comp (X28 U V n) (biprod.fst : A ⊞ B ⟶ A) =
      homologyMap (X15 (inter_subset_left : U ∩ V ⊆ U)) n := biprod.lift_fst _ _
  have hzero : (0 : B ⟶ A) b = 0 := rfl
  have hzfst : (biprod.fst : A ⊞ B ⟶ A) z = a := by
    simp only [z,map_sub,←ConcreteCategory.comp_apply,biprod.inl_fst,biprod.inr_fst,ModuleCat.id_apply,hzero,sub_zero]
  exact (ConcreteCategory.congr_hom hf w).symm.trans
    ((congrArg (fun x => (biprod.fst : A ⊞ B ⟶ A) x) hw).trans hzfst)

end IntegralComparison
end

end MVBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology Set IntegralComparison

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H2_R1.H2 := by
  intro n _ X _ U V hU hV
  dsimp only
  intro a b hab
  let incl {K L : Set X} (h : K ⊆ L) : TopCat.of K ⟶ TopCat.of L :=
    TopCat.ofHom ⟨Set.inclusion h,continuous_inclusion h⟩
  have nat {K L : Set X} (h : K ⊆ L) (v : (absZ.obj (TopCat.of K)).homology n) :
      (X42 (↥L) n).hom (homologyMap (absZ.map (incl h)) n v) =
      homologyMap (X15 h) n ((X42 (↥K) n).hom v) :=
    ConcreteCategory.congr_hom (abs_map_natural (incl h) n) v
  have e := congrArg (fun x => (X42 (↥(U ∪ V)) n).hom x) hab
  change (X42 (↥(U ∪ V)) n).hom (homologyMap (absZ.map (incl subset_union_left)) n a) =
    (X42 (↥(U ∪ V)) n).hom (homologyMap (absZ.map (incl subset_union_right)) n b) at e
  have t := (nat (subset_union_left : U ⊆ U ∪ V) a).symm.trans (e.trans (nat (subset_union_right : V ⊆ U ∪ V) b))
  obtain ⟨w,hw⟩ := open_union_common_class U V hU hV n _ _ t
  let E := X42 (↥(U ∩ V)) n
  refine ⟨E.inv w,(AddCommGrpCat.mono_iff_injective (X42 (↥U) n).hom).mp inferInstance ?_⟩
  change (X42 (↥U) n).hom (homologyMap (absZ.map (incl inter_subset_left)) n (E.inv w)) = _
  apply (nat (inter_subset_left : U ∩ V ⊆ U) (E.inv w)).trans
  have hinv : E.hom (E.inv w) = w := ConcreteCategory.congr_hom E.inv_hom_id w
  change homologyMap (X15 inter_subset_left) n (E.hom (E.inv w)) = _
  exact (congrArg (fun t => homologyMap (X15 (inter_subset_left : U ∩ V ⊆ U)) n t) hinv).trans hw

