import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_317153

universe v u

/-- The kernel of the reflector `a : C ⥤ L.FullSubcategory`, consisting of objects mapped to zero
by the localization endofunctor `a ⋙ L.ι`. -/
def ReflectorKernel {C : Type u} [Category.{v} C] [Abelian C]
    (L : ObjectProperty C) (a : C ⥤ L.FullSubcategory) : ObjectProperty C :=
  fun X => IsZero ((a ⋙ L.ι).obj X)

/-- Predicate asserting that `u : A ⟶ B` is a kernel of `p : B ⟶ D` in `C`. -/
def IsKernelOf {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {A B D : C} (u : A ⟶ B) (p : B ⟶ D) : Prop :=
  ∃ w : u ≫ p = 0, Nonempty (IsLimit (KernelFork.ofι u w))

/-- A Serre subcategory of an abelian category `C`: closed under subobjects, quotients,
and extensions. -/
def IsSerreSubcategory {C : Type u} [Category.{v} C] [Abelian C]
    (S : ObjectProperty C) : Prop :=
  (∀ {A B : C} (f : A ⟶ B), Mono f → S B → S A) ∧
  (∀ {B D : C} (g : B ⟶ D), Epi g → S B → S D) ∧
  (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    Mono f → Epi g → IsKernelOf f g → S A → S D → S B)

/-- An object `Y` is `S`-closed (`S`-torsionfree and `S`-injective): `Hom(X, Y) = 0` for all
`X ∈ S`, and every short exact sequence `0 → Y → E → X → 0` with `X ∈ S` splits. -/
def IsSClosed {C : Type u} [Category.{v} C] [Abelian C]
    (S : ObjectProperty C) (Y : C) : Prop :=
  (∀ X : C, S X → ∀ f : X ⟶ Y, f = 0) ∧
  (∀ {E X : C} (u : Y ⟶ E) (p : E ⟶ X),
    Mono u → Epi p → IsKernelOf u p → S X → Nonempty (SplitMono u))

/--
MO 317153 (Criteria for a strict localization / Giraud subcategory of an abelian category):
Let `C` be an abelian category, `L : ObjectProperty C` a replete full subcategory, and
`adj : a ⊣ L.ι` a reflection of `C` onto `L.FullSubcategory`, with reflector kernel
`S = ReflectorKernel L a`. Then:
1. `L` is a strict localization (the localization functor `a ⋙ L.ι` preserves all kernels,
   and hence is exact) if and only if `S` is a Serre subcategory, `kernel (adj.unit.app X) ∈ S`
   for every `X : C`, and `L` coincides with the `S`-closed objects `IsSClosed S`.
2. Minimally, `L` is a strict localization if and only if `S` is closed under subobjects,
   `kernel (adj.unit.app X) ∈ S` for every `X : C`, and every `Y ∈ L` is `S`-injective.
3. Whenever `L` is a strict localization, `L` coincides precisely with the objects right-orthogonal
   to all `S`-isomorphisms (morphisms with kernel and cokernel in `S`).
-/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C]
      (L : ObjectProperty C) [L.IsClosedUnderIsomorphisms]
      (a : C ⥤ L.FullSubcategory) (adj : a ⊣ L.ι),
      let S := ReflectorKernel L a
      ((∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (a ⋙ L.ι)) ↔
        (IsSerreSubcategory S ∧
          (∀ X : C, S (kernel (adj.unit.app X))) ∧
          (∀ Y : C, L Y ↔ IsSClosed S Y))) ∧
      ((∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (a ⋙ L.ι)) ↔
        ((∀ {A B : C} (f : A ⟶ B), Mono f → S B → S A) ∧
          (∀ X : C, S (kernel (adj.unit.app X))) ∧
          (∀ Y : C, L Y → ∀ {E X : C} (u : Y ⟶ E) (p : E ⟶ X),
            Mono u → Epi p → IsKernelOf u p → S X → Nonempty (SplitMono u)))) ∧
      ((∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (a ⋙ L.ι)) →
        ∀ Y : C, L Y ↔
          ∀ {A B : C} (f : A ⟶ B), S (kernel f) → S (cokernel f) →
            Function.Bijective (fun g : B ⟶ Y => f ≫ g)) := by
  sorry

end OMA.S_mo_317153
