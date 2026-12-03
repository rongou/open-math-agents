import Mathlib
/-! # Adjunction with a degree structure a la Galois correspondence
https://mathoverflow.net/questions/490068 -/
namespace OMA.S_mo_490068
open CategoryTheory

structure Degree (C : Type*) [Category C] where
  val : {X Y : C} → (X ⟶ Y) → ℕ∞
  pos : ∀ {X Y} (f : X ⟶ Y), 1 ≤ val f
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f * val g
  one : ∀ {X Y} (f : X ⟶ Y), val f = 1 ↔ IsIso f

theorem main : ∀ {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (A : F ⊣ G) (I : Degree C) (J : Degree D),
    (∀ {X Y : C} (f : X ⟶ Y), J.val (F.map f) ≤ I.val f) →
    (∀ {X Y : D} (f : X ⟶ Y), I.val (G.map f) ≤ J.val f) →
    (∀ {X Y : C} (f : X ⟶ Y), IsIso (A.unit.app X) → IsIso (A.unit.app Y) →
      J.val (F.map f) = I.val f) ∧
    (∀ {X Y : D} (f : X ⟶ Y), IsIso (A.counit.app X) → IsIso (A.counit.app Y) →
      I.val (G.map f) = J.val f) := by sorry
end OMA.S_mo_490068
