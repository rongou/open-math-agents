import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Equivalence

open CategoryTheory
open scoped Bicategory

namespace OMA.S_mo_425421

/-- Objects of the iso-comma category `C₁ ×_D C₂` for a cospan of functors
`F : C₁ ⥤ D` and `G : C₂ ⥤ D`: triples `(c₁, c₂, φ)` where `φ : F.obj c₁ ≅ G.obj c₂`. -/
structure IsoComma {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) where
  left : C₁
  right : C₂
  iso : F.obj left ≅ G.obj right

/-- Morphisms in the iso-comma category `IsoComma F G`. -/
structure IsoCommaHom {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    {F : C₁ ⥤ D} {G : C₂ ⥤ D} (x y : IsoComma F G) where
  left : x.left ⟶ y.left
  right : x.right ⟶ y.right
  w : F.map left ≫ y.iso.hom = x.iso.hom ≫ G.map right

instance instCategoryIsoComma {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) : Category (IsoComma F G) where
  Hom x y := IsoCommaHom x y
  id x :=
    { left := 𝟙 x.left
      right := 𝟙 x.right
      w := by simp }
  comp f g :=
    { left := f.left ≫ g.left
      right := f.right ≫ g.right
      w := by
        rw [F.map_comp, Category.assoc, g.w, ← Category.assoc, f.w, Category.assoc, G.map_comp] }

/-- Post-composition functor `(Z ⟶ X) ⥤ (Z ⟶ S)` induced by a 1-morphism `f : X ⟶ S`
in a bicategory `C`. -/
def postcompFunctor {C : Type*} [Bicategory C] (Z : C) {X S : C} (f : X ⟶ S) :
    (Z ⟶ X) ⥤ (Z ⟶ S) where
  obj a := a ≫ f
  map α := α ▷ f
  map_id a := Bicategory.id_whiskerRight a f
  map_comp α β := Bicategory.comp_whiskerRight α β f

/-- A 2-commutative cone `(P, p, q, φ)` over a cospan `X ⟶ S ⟵ Y` in a bicategory `C`. -/
structure TwoFiberCone {C : Type*} [Bicategory C] {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S) where
  pt : C
  fst : pt ⟶ X
  snd : pt ⟶ Y
  iso : fst ≫ f ≅ snd ≫ g

/-- The canonical comparison functor
`Hom_C(Z, P) ⥤ Hom_C(Z, X) ×_{Hom_C(Z, S)} Hom_C(Z, Y)`
associated with a 2-commutative cone `c` over `X ⟶ S ⟵ Y`. -/
def twoFiberComparison {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) (Z : C) :
    (Z ⟶ c.pt) ⥤ IsoComma (postcompFunctor Z f) (postcompFunctor Z g) where
  obj h :=
    { left := h ≫ c.fst
      right := h ≫ c.snd
      iso := (α_ h c.fst f) ≪≫ (Bicategory.whiskerLeftIso h c.iso) ≪≫ (α_ h c.snd g).symm }
  map {h₁ h₂} η :=
    { left := η ▷ c.fst
      right := η ▷ c.snd
      w := by
        dsimp [postcompFunctor]
        rw [Bicategory.associator_naturality_left_assoc,
            Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom,
            ← Bicategory.whisker_exchange_assoc,
            Bicategory.associator_inv_naturality_left, Category.assoc, Category.assoc] }
  map_id h := by
    show IsoCommaHom.mk _ _ _ = IsoCommaHom.mk _ _ _
    congr 1
    · exact Bicategory.id_whiskerRight h c.fst
    · exact Bicategory.id_whiskerRight h c.snd
  map_comp η₁ η₂ := by
    show IsoCommaHom.mk _ _ _ = IsoCommaHom.mk _ _ _
    congr 1
    · exact Bicategory.comp_whiskerRight η₁ η₂ c.fst
    · exact Bicategory.comp_whiskerRight η₁ η₂ c.snd

/-- The concise Hom-category definition of a 2-fiber product from MO 425421:
for every `Z : C`, `twoFiberComparison c Z` is an equivalence of categories. -/
def IsConciseTwoFiberProduct {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) : Prop :=
  ∀ Z : C, Functor.IsEquivalence (twoFiberComparison c Z)

/-- The elementary Stacks Project (Tag 003O) / nLab definition of a 2-fiber product
(bi-iso-comma object / bipullback): existence of mediating 1-morphisms up to compatible
2-isomorphisms, and unique existence of compatible mediating 2-morphisms. -/
def IsStacksTwoFiberProduct {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) : Prop :=
  (∀ (Z : C) (a : Z ⟶ X) (b : Z ⟶ Y) (ψ : a ≫ f ≅ b ≫ g),
    ∃ (h : Z ⟶ c.pt) (α : h ≫ c.fst ≅ a) (β : h ≫ c.snd ≅ b),
      (α_ h c.fst f).hom ≫ (h ◁ c.iso.hom) ≫ (α_ h c.snd g).inv ≫ (β.hom ▷ g) =
        (α.hom ▷ f) ≫ ψ.hom) ∧
  (∀ (Z : C) (h₁ h₂ : Z ⟶ c.pt) (σ : h₁ ≫ c.fst ⟶ h₂ ≫ c.fst) (τ : h₁ ≫ c.snd ⟶ h₂ ≫ c.snd),
    (σ ▷ f) ≫ (α_ h₂ c.fst f).hom ≫ (h₂ ◁ c.iso.hom) ≫ (α_ h₂ c.snd g).inv =
      (α_ h₁ c.fst f).hom ≫ (h₁ ◁ c.iso.hom) ≫ (α_ h₁ c.snd g).inv ≫ (τ ▷ g) →
    ∃! (η : h₁ ⟶ h₂), η ▷ c.fst = σ ∧ η ▷ c.snd = τ)

/-- An internal equivalence between two objects `X` and `Y` in a bicategory `C`. -/
structure BicategoryEquiv {C : Type*} [Bicategory C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  homInvId : hom ≫ inv ≅ 𝟙 X
  invHomId : inv ≫ hom ≅ 𝟙 Y

/-- A strict iso-comma object: `twoFiberComparison c Z` is an isomorphism of categories
(bijective on objects, full, and faithful) for every `Z : C`. -/
def IsStrictIsoCommaObject {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) : Prop :=
  ∀ Z : C,
    Function.Bijective (twoFiberComparison c Z).obj ∧
    Functor.Full (twoFiberComparison c Z) ∧
    Functor.Faithful (twoFiberComparison c Z)

/-- First projection functor `IsoComma F G ⥤ C₁`. -/
def isoCommaFst {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) : IsoComma F G ⥤ C₁ where
  obj x := x.left
  map f := f.left

/-- Second projection functor `IsoComma F G ⥤ C₂`. -/
def isoCommaSnd {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) : IsoComma F G ⥤ C₂ where
  obj x := x.right
  map f := f.right

/-- The canonical 2-fiber cone in `Cat` given by the iso-comma category `IsoComma f g`. -/
def catIsoCommaCone {X Y S : Cat.{0, 0}} (f : X ⟶ S) (g : Y ⟶ S) : TwoFiberCone f g where
  pt := Cat.of (IsoComma f.toFunctor g.toFunctor)
  fst := Cat.Hom.ofFunctor (isoCommaFst f.toFunctor g.toFunctor)
  snd := Cat.Hom.ofFunctor (isoCommaSnd f.toFunctor g.toFunctor)
  iso :=
    { hom :=
        Cat.Hom₂.ofNatTrans
          { app := fun x => x.iso.hom
            naturality := fun _ _ m => m.w }
      inv :=
        Cat.Hom₂.ofNatTrans
          { app := fun x => x.iso.inv
            naturality := fun x y m => by
              change g.toFunctor.map m.right ≫ y.iso.inv = x.iso.inv ≫ f.toFunctor.map m.left
              exact (Iso.comp_inv_eq _).mpr ((Category.assoc _ _ _).trans ((congrArg (x.iso.inv ≫ ·) m.w).trans (Iso.inv_hom_id_assoc _ _))).symm }
      hom_inv_id := by
        apply congrArg Cat.Hom₂.ofNatTrans
        ext x
        exact x.iso.hom_inv_id
      inv_hom_id := by
        apply congrArg Cat.Hom₂.ofNatTrans
        ext x
        exact x.iso.inv_hom_id }

/-- MO 425421: The concise Hom-category definition of a 2-fiber product is not wrong —
(1) in every bicategory `C`, it is equivalent to the elementary Stacks Project / nLab
    definition of a 2-fiber product;
(2) in `Cat`, the iso-comma category `IsoComma f g` satisfies this universal property;
(3) any two 2-fiber products of the same cospan are internally equivalent in `C`;
(4) requiring an isomorphism of Hom-categories (strict iso-comma object) implies the
    2-fiber product property, and is strictly stronger in `Cat`. -/
theorem main :
    (∀ {C : Type} [Bicategory.{0, 0} C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
      (c : TwoFiberCone f g),
      IsConciseTwoFiberProduct c ↔ IsStacksTwoFiberProduct c) ∧
    (∀ {X Y S : Cat.{0, 0}} (f : X ⟶ S) (g : Y ⟶ S),
      IsConciseTwoFiberProduct (catIsoCommaCone f g)) ∧
    (∀ {C : Type} [Bicategory.{0, 0} C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
      (c₁ c₂ : TwoFiberCone f g),
      IsConciseTwoFiberProduct c₁ → IsConciseTwoFiberProduct c₂ →
      Nonempty (BicategoryEquiv c₁.pt c₂.pt)) ∧
    ((∀ {C : Type} [Bicategory.{0, 0} C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
      (c : TwoFiberCone f g),
      IsStrictIsoCommaObject c → IsConciseTwoFiberProduct c) ∧
     (∃ (X Y S : Cat.{0, 0}) (f : X ⟶ S) (g : Y ⟶ S) (c : TwoFiberCone f g),
      IsConciseTwoFiberProduct c ∧ ¬ IsStrictIsoCommaObject c)) := by
  sorry

end OMA.S_mo_425421
