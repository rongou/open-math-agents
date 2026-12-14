import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1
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


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev X13 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev X17 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    X13

abbrev X1 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  X17.obj (TopCat.of X)

abbrev X22 (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (X1 X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def X9 (A : Set X) : X1 A ⟶ X1 X :=
  X17.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (X9 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (X17.map i)
  infer_instance

abbrev X30 (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (X9 A)

abbrev integralRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (X30 A).homology n

abbrev X28 (A : Set X) :
    X1 X ⟶ X30 A :=
  cokernel.π (X9 A)

abbrev X26 (A : Set X) (n : Nat) :
    X22 X n ⟶ integralRelativeHomology A n :=
  HomologicalComplex.homologyMap (X28 A) n

def X31 (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : X30 A ⟶ X30 B :=
  cokernel.map (X9 A) (X9 B)
    (X17.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (X17.map (TopCat.ofHom f)) (by
      simp only [X9, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (X28 A ) ( X31 f hf)) =
      (CategoryStruct.comp (X17.map (TopCat.ofHom f) ) ( X28 B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (X9 A)

theorem integralPairSequence_shortExact (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (X9 A)
  mono_f := integralSubspaceChains_mono A

theorem integral_contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (X22 X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (X22 (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n X13 (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor X13 n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (X17.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (X17.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (X17.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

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

abbrev X3 (n : Nat) := stdSimplex Real (Fin (n + 1))

def X21 (n : Nat) (i : Fin (n + 2)) :
    C(X3 n, X3 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def X0 {n : Nat} (s : C(X3 n, X)) :
    X13.{u} ⟶ (X1 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def X11 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (X1 X).X n ≃ₗ[Int]
      (C(X3 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan X13 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(X3 n, X)) (a : ULift.{u} Int) :
    X11 X n (X0 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan X13 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan X13 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (X0 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (X0 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(X3 (n + 1), X)) :
    (CategoryStruct.comp (X0 s ) ( (X1 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        X0 (s.comp (X21 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex X13).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (X21 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := X13) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (X21 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(X3 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (X0 s ) (
      (X17.map (TopCat.ofHom f)).f n)) =
        X0 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) X13).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (X1 X).X n) :
    c ∈ LinearMap.range ((X9 A).f n).hom ↔
      ∀ s ∈ (X11 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(X3 n, A) → C(X3 n, X) := fun s => v.comp s
  let i := (X9 A).f n
  let EA := X11 A n
  let EX := X11 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(X3 n, X) => k z) h
  have hgen (s : C(X3 n, A)) :
      (CategoryStruct.comp (X0 s ) ( i)) = X0 (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = X0 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (X0 s a) = X0 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (X1 A).X n) :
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
    (c : (X1 X).X n) :
    c = ∑ s ∈ (X11 X n c).support,
      X0 s (X11 X n c s) := by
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

def X19 (X : Type u) [TopologicalSpace X] :
    X22 X 0 ⟶ X13 :=
  (TopCat.of X).singularHomology₀ε X13

def X32 (x : X) : X13 ⟶ X22 X 0 :=
  (CategoryStruct.comp ((X1 X).liftCycles
    (X0 (ContinuousMap.const (X3 0) x))
    0 (by simp) (by simp) ) ( (X1 X).homologyπ 0))

theorem integralPointClass_augmentation (x : X) :
    (CategoryStruct.comp (X32 x ) ( X19 X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    X13 _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : X22 X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (X32 x ) ( f)) = (CategoryStruct.comp (X32 x ) ( g))) : f = g := by
  let K := X1 X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (X3 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (X0 s ) ( e.inv)) =
      K.liftCycles (X0 s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (X0 s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (X0 s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (X0 s), hl,
    ← Category.assoc (X0 s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (X32 x ) ( HomologicalComplex.homologyMap
        (X17.map (TopCat.ofHom f)) 0)) = X32 (f x) := by
  let F := X17.map (TopCat.ofHom f)
  let sx := X0 (ContinuousMap.const (X3 0) x)
  let sy := X0 (ContinuousMap.const (X3 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact integralSingularGenerator_map (ContinuousMap.const (X3 0) x) f
  have hl : (X1 Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (X1 Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((X1 Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((X1 X).liftCycles sx 0 (by simp) (by simp) ) (
      (X1 X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((X1 Y).liftCycles sy 0 (by simp) (by simp) ) (
      (X1 Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem integralHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (X17.map (TopCat.ofHom f)) 0 ) (
      X19 Y)) = X19 X := by
  apply integralHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, integralPointClass_map,
    integralPointClass_augmentation, integralPointClass_augmentation]

theorem integralHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (X19 X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε X13)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def integralHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (X17.map (TopCat.ofHom f)) 0) ≅
      kernel (X19 X) := by
  let := integralHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (X19 Y)).symm ≪≫
    kernelIsoOfEq (integralHomologyZeroAugmentation_natural f)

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

private def X33 :
    ModuleCat.of Int (Bool → ULift.{u} Int) ⟶ X13 :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} Int) →ₗ[Int] ULift.{u} Int) +
      LinearMap.proj true)

private def integralPairSumKernelIso : kernel X33.{u} ≅ X13 := by
  let e : LinearMap.ker X33.{u}.hom ≃ₗ[Int] ULift.{u} Int :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer X33 ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel `Z`. -/
def integralTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (X19 X) ≅ X13 := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} Int := fun _ => X13
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) ≅
      ModuleCat.of Int (Bool → ULift.{u} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso X13
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( X33)))) = Limits.Sigma.desc (fun _ => 𝟙 X13) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{u} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (X19 X ) ( (Iso.refl X13).hom)) =
      (CategoryStruct.comp (E.hom ) ( X33)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change X19 X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( X33))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id X13).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ integralPairSumKernelIso

private def integralZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

private def integralRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

private def integralZeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans integralRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit integral base of sphere homology. -/
def integralZeroSphereAugmentationKernelIso :
    kernel (X19
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ X13 := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool integralZeroSphereEquivBool.symm
  exact integralTwoComponentsAugmentationKernelIso S
    ((integralZerothHomotopyEquivOfTotallyDisconnected S).trans integralZeroSphereEquivBool)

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

def X29 (U : I → Set X) {n : Nat}
    (s : C(X3 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def X6 (U : I → Set X) (n : Nat) :
    Submodule Int ((X1 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(X3 n, X) //
    X29 U s} => X0 s.val (ULift.up 1)))

def X24 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : X6 U i) :
      (X1 X).d i j c.val ∈ X6 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : X6 U (j + 1) ≤
          (X6 U j).comap ((X1 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (X1 X).d (j + 1) j
          (X0 s.val (ULift.up 1)) ∈ X6 U j
        let ev : (X13.{u} ⟶ (X1 X).X j) →+
            (X1 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (X1 X).d (j + 1) j
          (X0 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (X6 U j).toAddSubgroup.zsmul_mem
        change X0 (s.val.comp (X21 j k))
          (ULift.up 1) ∈ X6 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (X21 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨X21 j k z, rfl⟩
      exact hle c.property
    · rw [(X1 X).shape i j hij]
      exact (X6 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (X6 U n) := (X6 U n).module
    ModuleCat.of Int (X6 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (X6 U i) := (X6 U i).module
    letI : Module Int (X6 U j) := (X6 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (X6 U j)
      (((X1 X).d i j).hom.domRestrict (X6 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (X1 X).d i j c.val = 0
    rw [(X1 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (X1 X).d j k ((X1 X).d i j c.val) = 0
    exact congrArg (fun f : (X1 X).X i ⟶ (X1 X).X k =>
      f c.val) ((X1 X).d_comp_d i j k)

def X18 (U : I → Set X) :
    X24 U ⟶ X1 X where
  f n := by
    letI : Module Int (X6 U n) := (X6 U n).module
    exact ModuleCat.ofHom (X6 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (X18 U) := by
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

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (X1 X).X n) :
    X11 Y n ((X17.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (X11 X n c) := by
  let EX := X11 X n
  let EY := X11 Y n
  let q := (X17.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = X0 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (X0 s a) = X0 (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(X3 n, X)) (hs : X29 U s)
    (a : ULift.{u} Int) : X0 s a ∈ X6 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (X6 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (X1 X).X n)
    (hc : ∀ s ∈ (X11 X n c).support, X29 U s) :
    c ∈ X6 U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : X6 U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem integralSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (X18 U) := by
  have hdeg (n : Nat) : IsIso ((X18 U).f n) := by
    let : Mono ((X18 U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((X18 U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((X9 A).f n).hom ≤ X6 U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change X11 X n ((X9 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(X3 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    X0 s a ∈ LinearMap.range ((X9 A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (X1 B).X n) :
    (X9 B).f n c ∈ LinearMap.range ((X9 A).f n).hom ↔
      c ∈ LinearMap.range
        ((X9 ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(X3 n, B) → C(X3 n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(X3 n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change X11 X n ((X9 B).f n c) =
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
    X6 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((X9 A).f n).hom ⊔
        LinearMap.range ((X9 B).f n).hom := by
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

abbrev X12 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def X2 (V : Type u) (k : Nat) :
    X12 V (k + 1) →ₗ[Int] X12 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def X20 {V : Type u} (k : Nat) (b : V) :
    X12 V k →ₗ[Int] X12 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def X16 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    X12 V k →ₗ[Int] X12 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    X2 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [X2, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    X20 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [X20, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    X16 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [X16, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : X12 V 0) :
    X2 V 0 (X20 0 b c) = c := by
  have h : (X2 V 0).comp (X20 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change X2 V 0 (X20 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : X12 V (k + 1)) :
    X2 V (k + 1) (X20 (k + 1) b c) =
      c - X20 k b (X2 V k c) := by
  have h : (X2 V (k + 1)).comp (X20 (k + 1) b) =
      LinearMap.id - (X20 k b).comp (X2 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change X2 V (k + 1)
        (X20 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - X20 k b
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
    (c : X12 V (k + 2)) :
    X2 V k (X2 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (X2 V 0).comp (X2 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change X2 V 0
          (X2 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            X20 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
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
            X20 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : X12 V (k + 1)) :
    X16 k f (X2 V k c) =
      X2 W k (X16 (k + 1) f c) := by
  have h : (X16 k f).comp (X2 V k) =
      (X2 W k).comp (X16 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change X16 k f (X2 V k (Finsupp.single v a)) =
      X2 W k (X16 (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : X12 V k) :
    X16 (k + 1) f (X20 k b c) =
      X20 k (f b) (X16 k f c) := by
  have h : (X16 (k + 1) f).comp (X20 k b) =
      (X20 k (f b)).comp (X16 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change X16 (k + 1) f (X20 k b (Finsupp.single v a)) =
      X20 k (f b) (X16 k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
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

def X4 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    X12 V k →ₗ[Int] X12 V k :=
  Nat.rec (motive := fun k => X12 V k →ₗ[Int] X12 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (X20 k (b k v)
          (S (X2 V k (Finsupp.single v 1)))))) k

def X15 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    X12 V k →ₗ[Int] X12 V (k + 1) :=
  Nat.rec (motive := fun k =>
      X12 V k →ₗ[Int] X12 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (X20 (k + 1) (b k v)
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
      X20 k (b k v)
        (X4 b k
          (X2 V k (Finsupp.single v 1))) := by
  simp [X4, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : X15 b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    X15 b (k + 1) (Finsupp.single v 1) =
      X20 (k + 1) (b k v)
        (Finsupp.single v 1 -
          X4 b (k + 1) (Finsupp.single v 1) -
          X15 b k
            (X2 V k (Finsupp.single v 1))) := by
  simp [X15, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    X4 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change X4 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change X20 0 (b 0 v)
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
    X15 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change X15 b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : X12 V (k + 1)) :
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
    (c : X12 V (k + 1)) :
    X2 V (k + 1) (X15 b (k + 1) c) +
      X15 b k (X2 V k c) =
        c - X4 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (X2 V 1).comp (X15 b 1) +
          (X15 b 0).comp (X2 V 0) =
          LinearMap.id - X4 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V 1
            (X15 b 1 (Finsupp.single v 1)) +
          X15 b 0 (X2 V 0 (Finsupp.single v 1)) =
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
          (X15 b (k + 2)) +
          (X15 b (k + 1)).comp (X2 V (k + 1)) =
          LinearMap.id - X4 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V (k + 2)
            (X15 b (k + 2) (Finsupp.single v 1)) +
          X15 b (k + 1)
            (X2 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - X4 b (k + 2) (Finsupp.single v 1)
        have ht := ih (X2 V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : X2 V (k + 1)
            (Finsupp.single v 1 - X4 b (k + 2) (Finsupp.single v 1) -
              X15 b (k + 1)
                (X2 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : X12 V k) :
    X16 k f (X4 b k c) =
      X4 bW k (X16 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (X16 (k + 1) f).comp (X4 b (k + 1)) =
          (X4 bW (k + 1)).comp (X16 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X16 (k + 1) f
            (X4 b (k + 1) (Finsupp.single v 1)) =
          X4 bW (k + 1)
            (X16 (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : X12 V k) :
    X16 (k + 1) f (X15 b k c) =
      X15 bW k (X16 k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (X16 (k + 2) f).comp (X15 b (k + 1)) =
          (X15 bW (k + 1)).comp (X16 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X16 (k + 2) f
            (X15 b (k + 1) (Finsupp.single v 1)) =
          X15 bW (k + 1)
            (X16 (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (X16 (k + 1) f).map_sub,
          (X16 (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : X12 V k)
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
      change w ∈ (c.sum (fun v a => a • X20 k (b k v)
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

def X10 (n : Nat) : Fin (n + 1) → X3 n :=
  fun i => stdSimplex.vertex (S := Real) i

def X5 (d n : Nat)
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

def X7 {d n : Nat}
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
    (X5 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → X3 d) :
    X5 d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → X3 d) (x : X3 n) :
    (X7 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → X3 d) (i : Fin (n + 1)) :
    X7 v (X10 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [X7, X10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    X7 (X10 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [X7, X10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → X3 d)
    (w : Fin (k + 1) → X3 n) :
    (X7 v).comp (X7 w) =
      X7 (fun i => X7 v (w i)) := by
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
    X7 v (X5 n k w) =
      X5 d k (fun i => X7 v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → X3 d) (i : Fin (n + 2)) :
    (X7 v).comp (X21 n i) =
      X7 (v ∘ i.succAbove) := by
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
    dist (X5 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (X5 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (X5 d n v).val (v j).val ≤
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
      Metric.closedBall (X5 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (X5 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → X3 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : X3 n) : dist (X7 v x)
      (X7 v y) ≤ D := by
  have _ := hD
  have hmem (z : X3 n) :
      (X7 v z).val ∈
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
    (hw : w ∈ (X4 (X5 d)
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
            (X5 d (n + 1) v) t)
        (X4 (X5 d) (n + 1)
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
          (hu : Set.range u ⊆ A) : X5 d m u ∈ A := by
        change (X5 d m u).val ∈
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
        integralOrderedSubdivision_support (X5 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (X5 d (n + 1) v) (t j) ≤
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
    (hw : w ∈ (((X4 (X5 d)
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
      let c := ((X4 (X5 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • X20 n
        (X5 d n u)
        (X4 (X5 d) n
          (X2 (X3 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (X4 (X5 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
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

def X8 (d n : Nat) (s : C(X3 d, X)) :
    X12 (X3 d) (n + 1) →ₗ[Int]
      (X1 X).X n :=
  letI : MulAction Int ((X1 X).X n) :=
    ((X1 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (X1 X).X n) Int
    (fun v : Fin (n + 1) → X3 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (X1 X).X n)
        (X0 (s.comp (X7 v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(X3 d, X))
    (v : Fin (n + 1) → X3 d) (a : Int) :
    X8 d n s (Finsupp.single v a) =
      a • X0 (s.comp (X7 v)) (ULift.up 1) := by
  simp only [X8, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((X1 X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(X3 d, X))
    (c : X12 (X3 d) (n + 2)) :
    (X1 X).d (n + 1) n (X8 d (n + 1) s c) =
      X8 d n s
        (X2 (X3 d) (n + 1) c) := by
  have h : ((X1 X).d (n + 1) n).hom.comp
        (X8 d (n + 1) s) =
      (X8 d n s).comp
        (X2 (X3 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (X1 X).d (n + 1) n
        (X8 d (n + 1) s (Finsupp.single v 1)) =
      X8 d n s
        (X2 (X3 d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (X13.{u} ⟶ (X1 X).X n) →+
        (X1 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (X7 v)))
    rw [map_sum] at hg
    change (X1 X).d (n + 1) n
      (X0 (s.comp (X7 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (X1 X).X n => ((-1 : Int) ^ i.val) • x)
    change X0
        (s.comp ((X7 v).comp (X21 n i)))
          (ULift.up 1) =
      X0 (s.comp (X7 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → X3 e) (s : C(X3 e, X))
    (c : X12 (X3 d) (n + 1)) :
    X8 d n (s.comp (X7 v)) c =
      X8 e n s
        (X16 (n + 1) (X7 v) c) := by
  have h : X8 d n (s.comp (X7 v)) =
      (X8 e n s).comp
        (X16 (n + 1) (X7 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change X8 d n (s.comp (X7 v))
        (Finsupp.single w a) =
      X8 e n s
        (X16 (n + 1) (X7 v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (X1 X).X n => a • x)
    change X0
        (s.comp ((X7 v).comp (X7 w)))
          (ULift.up 1) =
      X0
        (s.comp (X7 ((X7 v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(X3 d, X)) (hs : X29 U s)
    (c : X12 (X3 d) (n + 1)) :
    X8 d n s c ∈ X6 U n := by
  classical
  have hgen (v : Fin (n + 1) → X3 d) (a : Int) :
      X8 d n s (Finsupp.single v a) ∈
        X6 U n := by
    rw [integralTupleRealization_single]
    apply (X6 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (X7 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨X7 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change X8 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ X6 U n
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

def X14 (X : Type u) [TopologicalSpace X] :
    X1 X ⟶ X1 X := by
  classical
  let R (n : Nat) (s : C(X3 n, X)) :=
    X8 n n s
      (X4 (X5 n) (n + 1)
        (Finsupp.single (X10 n) 1))
  let F (n : Nat) : (X1 X).X n ⟶ (X1 X).X n :=
    letI : MulAction Int ((X1 X).X n) :=
      ((X1 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (X1 X).X n) Int
        (fun s : C(X3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X1 X).X n) (R n s))).comp
        (X11 X n).toLinearMap)
  have hF (n : Nat) (s : C(X3 n, X)) (a : ULift.{u} Int) :
      F n (X0 s a) = a.down • R n s := by
    let : MulAction Int ((X1 X).X n) :=
      ((X1 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X1 X).X n) Int
      (fun t : C(X3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X1 X).X n) (R n t)))
      (X11 X n (X0 s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((X1 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(X3 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (X21 n i)) =
        X8 (n + 1) n s
          (X4 (X5 (n + 1)) (n + 1)
            (Finsupp.single (X10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := X10 (n + 1) ∘ i.succAbove
    have hw : X7 w = X21 n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (X10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → X3 n) :
        X7 w (X5 n k v) =
          X5 (n + 1) k (X7 w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : X7 w ∘ X10 n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (X5 n)
        (X5 (n + 1)) (X7 w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(X3 (n + 1), X)) :
      (X1 X).d (n + 1) n
          (F (n + 1) (X0 s (ULift.up 1))) =
        F n ((X1 X).d (n + 1) n
          (X0 s (ULift.up 1))) := by
    let ev : (X13.{u} ⟶ (X1 X).X n) →+
        (X1 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (X1 X).d (n + 1) n
      (X0 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (X0 (s.comp (X21 n i)))) =
        R n (s.comp (X21 n i)) := by
      change F n (X0 (s.comp (X21 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (X1 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (X0 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (X1 X).d (j + 1) j))))) =
    (CategoryStruct.comp (X0 s ) ( ((CategoryStruct.comp ((X1 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (X1 X).d (j + 1) j (F (j + 1) (X0 s a)) =
    F j ((X1 X).d (j + 1) j (X0 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (X1 X).X j => a.down • c) (hunit j s)

def X25 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (X1 X)) (X14 X) := by
  classical
  let R (n : Nat) (s : C(X3 n, X)) :=
    X8 n (n + 1) s
      (X15 (X5 n) (n + 1)
        (Finsupp.single (X10 n) 1))
  let T (n : Nat) : (X1 X).X n ⟶ (X1 X).X (n + 1) :=
    letI : MulAction Int ((X1 X).X (n + 1)) :=
      ((X1 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (X1 X).X (n + 1)) Int
        (fun s : C(X3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X1 X).X (n + 1)) (R n s))).comp
        (X11 X n).toLinearMap)
  let P (i j : Nat) : (X1 X).X i ⟶ (X1 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (X1 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(X3 n, X)) (a : ULift.{u} Int) :
      T n (X0 s a) = a.down • R n s := by
    let : MulAction Int ((X1 X).X (n + 1)) :=
      ((X1 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X1 X).X (n + 1)) Int
      (fun t : C(X3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X1 X).X (n + 1)) (R n t)))
      (X11 X n (X0 s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((X1 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(X3 n, X)) :
      (X14 X).f n (X0 s (ULift.up 1)) =
        X8 n n s
          (X4 (X5 n) (n + 1)
            (Finsupp.single (X10 n) 1)) := by
    let Q (t : C(X3 n, X)) :=
      X8 n n t
        (X4 (X5 n) (n + 1)
          (Finsupp.single (X10 n) 1))
    let : MulAction Int ((X1 X).X n) :=
      ((X1 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X1 X).X n) Int
      (fun t : C(X3 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X1 X).X n) (Q t)))
      (X11 X n (X0 s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((X1 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(X3 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (X21 n i)) =
        X8 (n + 1) (n + 1) s
          (X15 (X5 (n + 1)) (n + 1)
            (Finsupp.single (X10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := X10 (n + 1) ∘ i.succAbove
    have hw : X7 w = X21 n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (X10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → X3 n) :
        X7 w (X5 n k v) =
          X5 (n + 1) k (X7 w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : X7 w ∘ X10 n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (X5 n)
        (X5 (n + 1)) (X7 w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(X3 n, X)) :
      X0 s (ULift.up 1) =
        (dNext n P + prevD n P + (X14 X).f n)
          (X0 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (X0 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change X0 s (ULift.up 1) =
          0 + (X1 X).d 1 0 (T 0 (X0 s (ULift.up 1))) +
            (X14 X).f 0 (X0 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (X13.{u} ⟶ (X1 X).X n) →+
            (X1 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (X1 X).d (n + 1) n
          (X0 s (ULift.up 1)) = _ at hd
        have htd : T n ((X1 X).d (n + 1) n
            (X0 s (ULift.up 1))) =
          X8 (n + 1) (n + 1) s
            (X15 (X5 (n + 1)) (n + 1)
              (X2 (X3 (n + 1)) (n + 1)
                (Finsupp.single (X10 (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (X0 (s.comp (X21 n i)))) =
              R n (s.comp (X21 n i)) := by
            change T n
              (X0 (s.comp (X21 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (X1 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (X8 (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (X5 (n + 1))
            (n + 1) (Finsupp.single (X10 (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change X0 s (ULift.up 1) =
          T n ((X1 X).d (n + 1) n (X0 s (ULift.up 1))) +
            (X1 X).d (n + 2) (n + 1)
              (T (n + 1) (X0 s (ULift.up 1))) +
            (X14 X).f (n + 1)
              (X0 s (ULift.up 1))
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
    change (CategoryStruct.comp (X0 s ) ( 𝟙 ((X1 X).X n))) =
      (CategoryStruct.comp (X0 s ) (
        (dNext n P + prevD n P + (X14 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change X0 s a =
      (dNext n P + prevD n P + (X14 X).f n)
        (X0 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (X1 X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    X1 X ⟶ X1 X :=
  let S : CategoryTheory.End (X1 X) :=
    CategoryTheory.End.of (X14 X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (X1 X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (X1 X) :=
    CategoryTheory.End.of (X14 X)
  let T := X25 X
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
  have hc (r i : Nat) : 𝟙 ((X1 X).X i) =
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
    (c : (X1 X).X n) (hc : c ∈ X6 U n) :
    (X14 X).f n c ∈ X6 U n := by
  have hle : X6 U n ≤
      (X6 U n).comap ((X14 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (X14 X).f n
      (X0 s.val (ULift.up 1)) ∈ X6 U n
    have hS : (X14 X).f n
        (X0 s.val (ULift.up 1)) =
      X8 n n s.val
        (X4 (X5 n) (n + 1)
          (Finsupp.single (X10 n) 1)) := by
      let Q (t : C(X3 n, X)) :=
        X8 n n t
          (X4 (X5 n) (n + 1)
            (Finsupp.single (X10 n) 1))
      let : MulAction Int ((X1 X).X n) :=
        ((X1 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (X1 X).X n) Int
        (fun t : C(X3 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X1 X).X n) (Q t)))
        (X11 X n (X0 s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((X1 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (X1 X).X i) (hc : c ∈ X6 U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ X6 U j := by
  let S : CategoryTheory.End (X1 X) :=
    CategoryTheory.End.of (X14 X)
  have hpow (r n : Nat) (c : (X1 X).X n)
      (hc : c ∈ X6 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ X6 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (X1 X).X a)
      (hc : c ∈ X6 U a) :
      (X25 X).hom a b c ∈ X6 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : X6 U a ≤ (X6 U (a + 1)).comap
          ((X25 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (X25 X).hom a (a + 1)
          (X0 s.val (ULift.up 1)) ∈ X6 U (a + 1)
        have hgen : (X25 X).hom a (a + 1)
            (X0 s.val (ULift.up 1)) =
          X8 a (a + 1) s.val
            (X15 (X5 a) (a + 1)
              (Finsupp.single (X10 a) 1)) := by
          let Q (t : C(X3 a, X)) :=
            X8 a (a + 1) t
              (X15 (X5 a) (a + 1)
                (Finsupp.single (X10 a) 1))
          let : MulAction Int ((X1 X).X (a + 1)) :=
            ((X1 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [X25, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (X1 X).X (a + 1)) Int
            (fun t : C(X3 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (X1 X).X (a + 1)) (Q t)))
            (X11 X a (X0 s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((X1 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(X25 X).zero a b hab]
      exact (X6 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (X25 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (X1 X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ X6 U n := by
  let S : CategoryTheory.End (X1 X) :=
    CategoryTheory.End.of (X14 X)
  have hS (m : Nat) (s : C(X3 m, X)) :
      (X14 X).f m (X0 s (ULift.up 1)) =
        X8 m m s
          (X4 (X5 m) (m + 1)
            (Finsupp.single (X10 m) 1)) := by
    let Q (t : C(X3 m, X)) :=
      X8 m m t
        (X4 (X5 m) (m + 1)
          (Finsupp.single (X10 m) 1))
    let : MulAction Int ((X1 X).X m) :=
      ((X1 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X1 X).X m) Int
      (fun t : C(X3 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X1 X).X m) (Q t)))
      (X11 X m (X0 s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((X1 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(X3 d, X))
      (b : X12 (X3 d) (m + 1)) :
      (X14 X).f m (X8 d m s b) =
        X8 d m s
          (X4 (X5 d) (m + 1) b) := by
    have he : ((X14 X).f m).hom.comp
          (X8 d m s) =
        (X8 d m s).comp
          (X4 (X5 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (X14 X).f m
          (X8 d m s (Finsupp.single w 1)) =
        X8 d m s
          (X4 (X5 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → X3 m) :
          X7 w (X5 m k v) =
            X5 d k (X7 w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : X7 w ∘ X10 m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (X5 m)
          (X5 d) (X7 w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(X3 d, X))
      (b : X12 (X3 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (X8 d m s b) =
        X8 d m s
          ((X4 (X5 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (X14 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (X8 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (X1 X).X m)
      (hb : b ∈ X6 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ X6 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(X3 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (X0 s (ULift.up 1)) ∈ X6 U n := by
    cases n with
    | zero =>
        have hx : s (X10 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : X29 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (X10 0 0)] using hi
        refine ⟨0, ?_⟩
        change X0 s (ULift.up 1) ∈ X6 U 0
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
        let b := (X4 (X5 (m + 1))
          (m + 2) ^ r) (Finsupp.single (X10 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (X10 (m + 1) i)
              (X10 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (X10 (m + 1) i).property
            (X10 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → X3 (m + 1)) (hw : w ∈ b.support) :
            X29 U (s.comp (X7 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (X10 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (X7 w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (X10 (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : X8 (m + 1) (m + 1) s
            (Finsupp.single (X10 (m + 1)) 1) =
              X0 s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change X8 (m + 1) (m + 1) s b ∈ X6 U (m + 1)
        rw [← Finsupp.sum_single b]
        change X8 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ X6 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (X6 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (X11 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ X6 U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := X11 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (X0 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (X6 U n).toAddSubgroup.zsmul_mem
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
    (c : (X1 X).X n)
    (hc : (X1 X).d n (n - 1) c = 0)
    (hsmall : c ∈ X6 U n)
    (b : (X1 X).X (n + 1))
    (hb : (X1 X).d (n + 1) n b = c) :
    ∃ b' : (X1 X).X (n + 1),
      b' ∈ X6 U (n + 1) ∧
      (X1 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := X1 X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (X6 U (n + 1)).add_mem hk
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
    IsIso (HomologicalComplex.homologyMap (X18 U) n) := by
  let K := X1 X
  let L := X24 U
  let f := X18 U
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
    QuasiIso (X18 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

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

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (X1 A).X n)
    (hc : c ∈ X6 (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (X9 A).f n c ∈ X6 U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : X6 V n ≤
      (X6 U n).comap ((X9 A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (X9 A).f n (X0 s.val (ULift.up 1)) =
      X0 (v.comp s.val) (ULift.up 1) at he
    change (X9 A).f n (X0 s.val (ULift.up 1))
      ∈ X6 U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def X23 (U : I → Set X) (A : Set X) :
    X24 (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      X24 U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (X6 V n) := (X6 V n).module
    letI : Module Int (X6 U n) := (X6 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (X6 U n)
      (((X9 A).f n).hom.domRestrict (X6 V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((X9 A).comm i j)

theorem integralSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (X23 U A ) ( X18 U)) =
      (CategoryStruct.comp (X18 (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        X9 A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (X23 U A) := by
  let : Mono (X9 A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((X9 A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (X23 U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    X24 U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (X23 U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def X27 (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ X30 A :=
  cokernel.map (X23 U A) (X9 A)
    (X18 (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (X18 U) (integralSmallSubspaceChains_inclusion U A)

theorem integralSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( X27 U A)) =
      (CategoryStruct.comp (X18 U ) ( X28 A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (X27 U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (X23 U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := X18 V
      τ₂ := X18 U
      τ₃ := X27 U A
      comm₁₂ := integralSmallSubspaceChains_inclusion U A
      comm₂₃ := (integralSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (X27 U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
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
      (X31 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := X18 UA
  let jB := X18 UB
  let j := X18 U
  let : IsIso jA := integralSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := integralSmallChainInclusion_isIso_of_univ UB false hUB
  let f := X9 AB
  let g := X23 U A
  let q := (CategoryStruct.comp (inv jB ) ( X23 U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := X17.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( X9 A)) :=
    integralSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = X9 B := by
    dsimp only [q]
    rw [Category.assoc, integralSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( X9 B)) = (CategoryStruct.comp (t ) ( X9 A)) := by
    change (CategoryStruct.comp (X17.map _ ) ( X17.map _)) =
      (CategoryStruct.comp (X17.map _ ) ( X17.map _))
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
  have hqval (m : Nat) (b : (X1 B).X m) :
      j.f m (q.f m b) = (X9 B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (X24 UA).X m) :
      j.f m (g.f m a') = (X9 A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (X24 U).X m) :
      ∃ (b : (X1 B).X m) (c : (X24 UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((X9 A).f m).hom ⊔
        LinearMap.range ((X9 B).f m).hom := by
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
  have hinter (m : Nat) (b : (X1 B).X m)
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
  let c := X27 U A
  have hr : (CategoryStruct.comp (X28 AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = X31
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (X28 AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      integralSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (integralRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (X9 A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor X13 n
  change HomologicalComplex.homologyMap (X17.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (X17.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem integralToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (X26 A (n + 1)) := by
  let S := integralPairSequence_shortExact A
  have hA := integral_contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (X26 A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (X9 A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (X9 A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (X26 A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    X22 X (n + 2) ≅
      X22 ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := X31 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (X26 A (n + 2)) :=
    integralToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (X26 A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (integralPairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (integral_contractible_homology_isZero B (n + 2) (by omega))
      (integral_contractible_homology_isZero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero integral homology. -/
def integralContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    X22 X 1 ≅ kernel (HomologicalComplex.homologyMap
      (X9 ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := X31 (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (X26 A 1) :=
    integralToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    integral_open_cover_excision A B hA hB hcover 1
  let S := integralPairSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (integral_contractible_homology_isZero B 1 (by omega))
  exact asIso (X26 A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end Poincare.Topology

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def integralHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : X22 X n ≅ X22 Y n where
  hom := HomologicalComplex.homologyMap
    (X17.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (X17.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor X13 n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor X13 n

end Poincare.Topology

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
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
theorem exists_sphere_puncture_homeomorph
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
theorem exists_sphere_contractible_open_cover (n : Nat) :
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
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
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
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def intersectionPreimageHomeomorph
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
    X22 (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      X22 (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology

end FzIntegralSphereHomology

noncomputable section FzIntegralSphereBase

/-!
# The first integral sphere homology groups

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/


open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def integralSphereH1Iso :
    X22 (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      X13 := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (X19 AB) ≅
        kernel (X19
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (X19 AB)
      (X19
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (X19 AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    integralZeroSphereAugmentationKernelIso⟩

def integralSphereH2Iso :
    X22 (sphere (0 : EuclideanSpace Real (Fin 3)) 1) 2 ≅
      X13 :=
  integralSphereHomologySuccIso 0 ≪≫ integralSphereH1Iso

end Poincare.Topology

end FzIntegralSphereBase

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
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

def chainIso (X : TopCat.{0}) :
    ((singularChainComplexFunctor AddCommGrpCat).obj (U.obj R)).obj X ≅
    (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex AddCommGrpCat).mapIso (Functor.isoWhiskerLeft S freeIso)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex U) A
  exact e ≪≫ (eqToIso q).symm

def homologyIso (X : TopCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj X ≅
    U.obj (((singularHomologyFunctor (ModuleCat ℤ) n).obj R).obj X) := by
  let C := ((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X
  let e := ((singularHomologyFunctor AddCommGrpCat n).mapIso coeff.symm).app X
  let q := (HomologicalComplex.homologyFunctor AddCommGrpCat _ n).mapIso (chainIso X)
  exact e ≪≫ q ≪≫ (C.sc n).mapHomologyIso U

end IntegralComparison

end CoeffBridge

open AlgebraicTopology CategoryTheory Limits
open Poincare.Topology IntegralComparison

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1.H1 := by
  intro h
  let X := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let e := IntegralComparison.homologyIso X 2 ≪≫ IntegralComparison.U.mapIso integralSphereH2Iso ≪≫ IntegralComparison.coeff
  have hz : IsZero (AddCommGrpCat.of ℤ) := h.of_iso e.symm
  have eq : (0 : ℤ) = 1 := (AddCommGrpCat.isZero_iff_subsingleton.mp hz).elim _ _
  omega

