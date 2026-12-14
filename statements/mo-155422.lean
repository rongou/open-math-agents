import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Equivalence

/-!
# Homotopy category of groupoids (`mo-155422`)

Formalization of the homotopy category of small groupoids `HoGpd` (morphisms being natural
isomorphism classes of functors) and its localization and pullback properties:
1. A functor between small groupoids is an equivalence if and only if its image in `HoGpd`
   is an isomorphism (so localizing `HoGpd` at equivalences yields nothing new).
2. `HoGpd` satisfies the universal property of the localization of the category of small
   groupoids at equivalences: any functor inverting equivalences automatically identifies
   naturally isomorphic functors and factors uniquely through the quotient functor.
3. The iso-comma groupoid (2-pullback) of a cospan of groupoids does not in general yield a
   pullback square in `HoGpd`.
4. `HoGpd` does not have all pullbacks.
-/

namespace OMA.S_mo_155422

open CategoryTheory

/-- A bundled small groupoid. -/
structure SmallGroupoid where
  obj : Type
  [grp : Groupoid.{0, 0} obj]

instance (G : SmallGroupoid) : Groupoid.{0, 0} G.obj := G.grp

/-- The 1-category of small groupoids and functors between them. -/
instance : Category.{0, 1} SmallGroupoid where
  Hom G H := G.obj ⥤ H.obj
  id G := 𝟭 G.obj
  comp F₁ F₂ := F₁ ⋙ F₂
  id_comp _ := Functor.id_comp _
  comp_id _ := Functor.comp_id _
  assoc _ _ _ := Functor.assoc _ _ _

/-- Natural isomorphism as an equivalence relation on functors between small groupoids. -/
def natIsoSetoid (G H : SmallGroupoid) : Setoid (G.obj ⥤ H.obj) where
  r F₁ F₂ := Nonempty (F₁ ≅ F₂)
  iseqv :=
    { refl := fun F => ⟨Iso.refl F⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Objects of the homotopy category `ho(Gpd)` of small groupoids. -/
structure HoGpd where
  val : SmallGroupoid

/-- The homotopy category `ho(Gpd)`: objects are small groupoids and morphisms are natural
isomorphism classes of functors. -/
instance : Category.{0, 1} HoGpd where
  Hom G H := Quotient (natIsoSetoid G.val H.val)
  id G := Quotient.mk (natIsoSetoid G.val G.val) (𝟭 G.val.obj)
  comp {G H K} f g :=
    Quotient.lift₂
      (fun (F₁ : G.val.obj ⥤ H.val.obj) (F₂ : H.val.obj ⥤ K.val.obj) =>
        Quotient.mk (natIsoSetoid G.val K.val) (F₁ ⋙ F₂))
      (fun _ _ _ _ h₁ h₂ => by
        rcases h₁ with ⟨e₁⟩
        rcases h₂ with ⟨e₂⟩
        exact Quotient.sound (show Nonempty _ from ⟨Functor.isoWhiskerRight e₁ _ ≪≫ Functor.isoWhiskerLeft _ e₂⟩))
      f g
  id_comp {G H} f := by
    refine Quotient.inductionOn f (fun F => ?_)
    exact congrArg (Quotient.mk (natIsoSetoid G.val H.val)) (Functor.id_comp F)
  comp_id {G H} f := by
    refine Quotient.inductionOn f (fun F => ?_)
    exact congrArg (Quotient.mk (natIsoSetoid G.val H.val)) (Functor.comp_id F)
  assoc {G H K L} f g h := by
    refine Quotient.inductionOn₃ f g h (fun F₁ F₂ F₃ => ?_)
    exact congrArg (Quotient.mk (natIsoSetoid G.val L.val)) (Functor.assoc F₁ F₂ F₃)

/-- The canonical quotient functor from small groupoids to `HoGpd`. -/
def hoQuotient : SmallGroupoid ⥤ HoGpd where
  obj G := ⟨G⟩
  map {G H} F := Quotient.mk (natIsoSetoid G H) F
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Objects of the iso-comma groupoid (2-pullback) of a cospan `F₁ : G₁ ⥤ H`, `F₂ : G₂ ⥤ H`. -/
structure IsoCommaObj {G₁ G₂ H : SmallGroupoid}
    (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj) where
  left : G₁.obj
  right : G₂.obj
  iso : F₁.obj left ≅ F₂.obj right

/-- Morphisms in the iso-comma groupoid of `F₁` and `F₂`. -/
structure IsoCommaHom {G₁ G₂ H : SmallGroupoid}
    {F₁ : G₁.obj ⥤ H.obj} {F₂ : G₂.obj ⥤ H.obj}
    (X Y : IsoCommaObj F₁ F₂) where
  left : X.left ⟶ Y.left
  right : X.right ⟶ Y.right
  comm : F₁.map left ≫ Y.iso.hom = X.iso.hom ≫ F₂.map right

/-- Category structure on the iso-comma groupoid of `F₁` and `F₂`. -/
instance isoCommaCategory {G₁ G₂ H : SmallGroupoid}
    (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj) :
    Category.{0, 0} (IsoCommaObj F₁ F₂) where
  Hom := IsoCommaHom
  id X :=
    { left := 𝟙 X.left
      right := 𝟙 X.right
      comm := by simp }
  comp f g :=
    { left := f.left ≫ g.left
      right := f.right ≫ g.right
      comm := by
        rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
          Category.assoc, Functor.map_comp] }
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp

/-- Groupoid structure on the iso-comma groupoid of `F₁` and `F₂`. -/
instance isoCommaGroupoidInst {G₁ G₂ H : SmallGroupoid}
    (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj) :
    Groupoid.{0, 0} (IsoCommaObj F₁ F₂) where
  inv {X Y} f :=
    { left := Groupoid.inv f.left
      right := Groupoid.inv f.right
      comm := by
        have h := congrArg (fun k => F₁.map (Groupoid.inv f.left) ≫ k ≫ F₂.map (Groupoid.inv f.right)) f.comm
        rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, Groupoid.inv_comp,
          Functor.map_id, Category.id_comp, Category.assoc, ← Functor.map_comp,
          Groupoid.comp_inv, Functor.map_id, Category.comp_id] at h
        exact h.symm }
  inv_comp f := by
    cases f
    change IsoCommaHom.mk _ _ _ = IsoCommaHom.mk _ _ _
    congr 1 <;> exact Groupoid.inv_comp _
  comp_inv f := by
    cases f
    change IsoCommaHom.mk _ _ _ = IsoCommaHom.mk _ _ _
    congr 1 <;> exact Groupoid.comp_inv _

/-- The bundled iso-comma groupoid of a cospan `F₁ : G₁ ⥤ H`, `F₂ : G₂ ⥤ H`. -/
def isoCommaGroupoid {G₁ G₂ H : SmallGroupoid}
    (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj) : SmallGroupoid :=
  ⟨IsoCommaObj F₁ F₂⟩

/-- First projection functor from the iso-comma groupoid. -/
def isoCommaFst {G₁ G₂ H : SmallGroupoid}
    (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj) :
    (isoCommaGroupoid F₁ F₂).obj ⥤ G₁.obj where
  obj X := X.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Second projection functor from the iso-comma groupoid. -/
def isoCommaSnd {G₁ G₂ H : SmallGroupoid}
    (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj) :
    (isoCommaGroupoid F₁ F₂).obj ⥤ G₂.obj where
  obj X := X.right
  map f := f.right
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A commutative square `(p₁, p₂)` over a cospan `(f, g)` in a category `C` is a pullback
square if every cone `(u, v)` over `(f, g)` factors uniquely through `(p₁, p₂)`. -/
def IsPullbackSquare {C : Type 1} [Category.{0, 1} C] {A B D P : C}
    (f : A ⟶ D) (g : B ⟶ D) (p₁ : P ⟶ A) (p₂ : P ⟶ B) : Prop :=
  p₁ ≫ f = p₂ ≫ g ∧
  ∀ (X : C) (u : X ⟶ A) (v : X ⟶ B),
    u ≫ f = v ≫ g → ∃! (w : X ⟶ P), w ≫ p₁ = u ∧ w ≫ p₂ = v

/-- Main theorem on the homotopy category of groupoids (`mo-155422`):
1. A functor between small groupoids is an equivalence iff its class in `HoGpd` is an isomorphism.
2. `HoGpd` is the 1-categorical localization of `SmallGroupoid` at equivalences.
3. The iso-comma groupoid does not in general give a pullback square in `HoGpd`.
4. `HoGpd` does not have all pullbacks. -/
theorem main :
    (∀ (G H : SmallGroupoid) (F : G.obj ⥤ H.obj),
      F.IsEquivalence ↔ IsIso (hoQuotient.map F)) ∧
    (∀ (C : Type 1) [Category.{0, 1} C] (Φ : SmallGroupoid ⥤ C),
      (∀ (G H : SmallGroupoid) (F : G.obj ⥤ H.obj), F.IsEquivalence → IsIso (Φ.map F)) →
        (∀ (G H : SmallGroupoid) (F₁ F₂ : G.obj ⥤ H.obj),
          Nonempty (F₁ ≅ F₂) → Φ.map F₁ = Φ.map F₂) ∧
        ∃! (Ψ : HoGpd ⥤ C), hoQuotient ⋙ Ψ = Φ) ∧
    (∃ (G₁ G₂ H : SmallGroupoid) (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj),
      ¬ IsPullbackSquare
          (hoQuotient.map F₁) (hoQuotient.map F₂)
          (hoQuotient.map (isoCommaFst F₁ F₂)) (hoQuotient.map (isoCommaSnd F₁ F₂))) ∧
    (∃ (A B D : HoGpd) (f : A ⟶ D) (g : B ⟶ D),
      ¬ ∃ (P : HoGpd) (p₁ : P ⟶ A) (p₂ : P ⟶ B), IsPullbackSquare f g p₁ p₂) := by
  sorry

end OMA.S_mo_155422
