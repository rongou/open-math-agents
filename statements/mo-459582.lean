import Mathlib

namespace OMA.S_mo_459582

open CategoryTheory CategoryTheory.Limits

/-- An object of the Freyd envelope of a preadditive category `T` is a morphism `f : src ⟶ tgt` in `T`,
representing the cokernel of the Yoneda image `y(f)`. -/
structure FreydObj (T : Type) [Category.{0} T] where
  src : T
  tgt : T
  hom : src ⟶ tgt

/-- A representative of a morphism in the Freyd envelope of `T` is a commutative square in `T`. -/
structure FreydRep {T : Type} [Category.{0} T] (X Y : FreydObj T) where
  u : X.src ⟶ Y.src
  v : X.tgt ⟶ Y.tgt
  comm : X.hom ≫ v = u ≫ Y.hom

/-- Two representatives define the same morphism in the Freyd envelope iff their target components
differ by a morphism factoring through `Y.hom`. -/
def FreydRel {T : Type} [Category.{0} T] [Preadditive T] {X Y : FreydObj T}
    (f g : FreydRep X Y) : Prop :=
  ∃ h : X.tgt ⟶ Y.src, f.v - g.v = h ≫ Y.hom

/-- Composition of representatives in the Freyd envelope. -/
def FreydRep.comp {T : Type} [Category.{0} T] {X Y Z : FreydObj T}
    (f : FreydRep X Y) (g : FreydRep Y Z) : FreydRep X Z where
  u := f.u ≫ g.u
  v := f.v ≫ g.v
  comm := by rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]

/-- A morphism in the Freyd envelope is an epimorphism iff it is right-cancellable up to `FreydRel`. -/
def IsFreydEpi {T : Type} [Category.{0} T] [Preadditive T] {X Y : FreydObj T}
    (f : FreydRep X Y) : Prop :=
  ∀ (Z : FreydObj T) (g₁ g₂ : FreydRep Y Z),
    FreydRel (f.comp g₁) (f.comp g₂) → FreydRel g₁ g₂

/-- A morphism in the Freyd envelope is a monomorphism iff it is left-cancellable up to `FreydRel`. -/
def IsFreydMono {T : Type} [Category.{0} T] [Preadditive T] {X Y : FreydObj T}
    (f : FreydRep X Y) : Prop :=
  ∀ (Z : FreydObj T) (g₁ g₂ : FreydRep Z X),
    FreydRel (g₁.comp f) (g₂.comp f) → FreydRel g₁ g₂

/-- Characterization of epimorphisms and monomorphisms in the Freyd envelope of an additive category
(in particular, any triangulated category). -/
theorem main :
    ∀ (T : Type) [Category.{0} T] [Preadditive T] [HasBinaryBiproducts T]
      (X Y : FreydObj T) (f : FreydRep X Y),
      (IsFreydEpi f ↔ ∃ (s : Y.tgt ⟶ X.tgt) (t : Y.tgt ⟶ Y.src),
        s ≫ f.v + t ≫ Y.hom = 𝟙 Y.tgt) ∧
      (IsFreydMono f ↔ ∀ (W : T) (x : W ⟶ X.tgt),
        (∃ y : W ⟶ Y.src, x ≫ f.v = y ≫ Y.hom) →
        ∃ z : W ⟶ X.src, x = z ≫ X.hom) := by
  sorry

end OMA.S_mo_459582
