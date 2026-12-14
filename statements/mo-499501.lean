import Mathlib

namespace OMA.S_mo_499501

/-!
# Schlessinger's Condition (S1) Under Finite Compositions of Extensions (MO 499501)

In MathOverflow 499501, the question discusses Artin's generalization of Schlessinger's
condition (S1) for a deformation functor `F : Art_k ⥤ Type`: requiring the natural map
`F(A' ×_A A'') → F(A') ×_{F(A)} F(A'')` to be surjective for every morphism `A' → A`
and every surjection `A'' → A` of local Artin `k`-algebras, using the fact that every
surjection of local Artin rings factors as a finite composition of small (square-zero)
extensions.

We formalize the core categorical theorem behind this reduction: in any category `C`
with pullbacks, if a functor `F : C ⥤ Type` satisfies Schlessinger's surjectivity
condition `(S1)` for every morphism in a class `P` (such as small extensions), then `F`
satisfies `(S1)` for every finite composition of morphisms in `P`.
-/

/-- Schlessinger's surjectivity condition `(S1)` for a functor `F : C ⥤ Type` along a
morphism `f : A'' ⟶ A`: for every `h : A' ⟶ A` and compatible pair `(x', x'')` over `F(A)`,
there exists `z ∈ F(A' ×_A A'')` projecting to `x'` and `x''`. -/
def SatisfiesS1 {C : Type} [CategoryTheory.Category.{0} C]
    [CategoryTheory.Limits.HasPullbacks C]
    (F : CategoryTheory.Functor C Type)
    {A'' A : C} (f : A'' ⟶ A) : Prop :=
  ∀ {A' : C} (h : A' ⟶ A) (x' : F.obj A') (x'' : F.obj A''),
    F.map h x' = F.map f x'' →
    ∃ z : F.obj (CategoryTheory.Limits.pullback h f),
      F.map (CategoryTheory.Limits.pullback.fst h f) z = x' ∧
      F.map (CategoryTheory.Limits.pullback.snd h f) z = x''

/-- The closure of a class of morphisms `P` under identities and finite compositions. -/
inductive FiniteComp {C : Type} [CategoryTheory.Category.{0} C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : ∀ {X Y : C}, (X ⟶ Y) → Prop
  | id (X : C) : FiniteComp P (CategoryTheory.CategoryStruct.id X)
  | comp {X Y Z : C} {g : X ⟶ Y} {f : Y ⟶ Z} :
      P g → FiniteComp P f → FiniteComp P (CategoryTheory.CategoryStruct.comp g f)

theorem main :
    ∀ (C : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Limits.HasPullbacks C]
      (F : CategoryTheory.Functor C Type)
      (P : ∀ {X Y : C}, (X ⟶ Y) → Prop),
      (∀ {X Y : C} (g : X ⟶ Y), P g → SatisfiesS1 F g) →
      ∀ {A'' A : C} (f : A'' ⟶ A), FiniteComp P f → SatisfiesS1 F f := by
  sorry

end OMA.S_mo_499501
