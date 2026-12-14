import Mathlib

/-!
# Analogy between the exterior power and the power set

Source: https://mathoverflow.net/questions/127476
Credit: @Eloitor

Brandenburg asks for a common construction of the total algebra, as clarified
under Michor's answer. We formulate an affirmative conjecture using the last
bullet of the question. Our proposed common relation on a generator x is
x² = z x, where z is the absorbing scalar of the tensor unit. Exchanging two
generators acts by a specified sign s.

In sets both scalars are the identity, giving commuting idempotents. In modules
s is negation and z is zero, giving anticommutation and square zero even when
2 is not invertible. We use finite subsets for arbitrary sets, with union as in
the question. This product need not add cardinalities, so the common construction
is stated for monoid objects without a grading.
-/

namespace OMA.S_mo_127476

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonObj Classical

universe u v

section

variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]

/-- An involutive sign and an absorbing scalar in the endomorphisms of the unit. -/
def ScalarLaws (s z : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
  s ≫ s = 𝟙 (𝟙_ C) ∧ ∀ t : 𝟙_ C ⟶ 𝟙_ C, t ≫ z = z ∧ z ≫ t = z

/-- Exchange is imposed on the entire tensor square. For the square relation,
a point is a map out of the tensor unit, an element in both examples. -/
def GeneratorLaws (s z : 𝟙_ C ⟶ 𝟙_ C) {X : C} (A : Mon C) (i : X ⟶ A.X) : Prop :=
  let product := (i ⊗ₘ i) ≫ μ[A.X]
  let sign := (λ_ A.X).inv ≫ (s ▷ A.X) ≫ (λ_ A.X).hom
  (β_ X X).hom ≫ product = product ≫ sign ∧
    ∀ x : 𝟙_ C ⟶ X, (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ x) ≫ product = z ≫ x ≫ i

/-- A natural family of generators presenting each monoid by precisely these laws. -/
structure ExteriorFunctor (s z : 𝟙_ C ⟶ 𝟙_ C) where
  F : C ⥤ Mon C
  gen : 𝟭 C ⟶ F ⋙ Mon.forget C
  relations : ∀ X : C, GeneratorLaws s z (F.obj X) (gen.app X)
  universal : ∀ (X : C) (B : Mon C) (f : X ⟶ B.X), GeneratorLaws s z B f →
    ∃! h : F.obj X ⟶ B, gen.app X ≫ h.hom = f

/-- Recover both the monoid structure and the specified map of generators. -/
def Realizes {s z : 𝟙_ C ⟶ 𝟙_ C} (E : ExteriorFunctor s z)
    {X : C} (A : Mon C) (i : X ⟶ A.X) : Prop :=
  ∃ e : E.F.obj X ≅ A, E.gen.app X ≫ e.hom.hom = i

end

/-- The finite power set with unit the empty set and product given by union. -/
noncomputable def finitePowerSet (X : Type u) : Mon (Type u) where
  X := Finset X
  mon :=
    { one := TypeCat.ofHom (fun _ => ∅)
      mul := TypeCat.ofHom (fun p : Finset X × Finset X => p.1 ∪ p.2)
      one_mul := by
        apply ConcreteCategory.hom_ext
        exact fun p => Finset.empty_union p.2
      mul_one := by
        apply ConcreteCategory.hom_ext
        exact fun p => Finset.union_empty p.1
      mul_assoc := by
        apply ConcreteCategory.hom_ext
        exact fun p => Finset.union_assoc p.1.1 p.1.2 p.2 }

/-- One construction for cocomplete symmetric tensor categories with the stated
scalars and separately cocontinuous tensor, specializing to both examples. -/
theorem main :
    ∃ E : ∀ (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
        [HasColimits C] [∀ Y : C, PreservesColimits (tensorLeft Y)]
        [∀ Y : C, PreservesColimits (tensorRight Y)]
        (s z : 𝟙_ C ⟶ 𝟙_ C), ScalarLaws s z → ExteriorFunctor s z,
      (∃ h : ScalarLaws (C := Type u) (𝟙 _) (𝟙 _), ∀ X : Type u,
        Realizes (E (Type u) (𝟙 _) (𝟙 _) h) (finitePowerSet X)
          (TypeCat.ofHom (fun x : X => ({x} : Finset X)))) ∧
      (∀ (R : Type u) [CommRing R], ∃ h : ScalarLaws (C := ModuleCat.{u} R) (-𝟙 _) 0,
        ∀ (M : Type u) [AddCommGroup M] [Module R M],
          Realizes (E (ModuleCat.{u} R) (-𝟙 _) 0 h) (X := ModuleCat.of R M)
            (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of R (ExteriorAlgebra R M)))
            (ModuleCat.ofHom (ExteriorAlgebra.ι R (M := M)))) := by
  sorry

end OMA.S_mo_127476
