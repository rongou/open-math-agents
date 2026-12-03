import Mathlib

/-! # Is there a construction capturing indexed families of adjunctions?
https://mathoverflow.net/questions/256466
-/
namespace OMA.S_mo_256466
open CategoryTheory
universe u v w x
structure Diagram (I : Type*) [Category I] (C : I → Type u) [∀ i, Category.{v} (C i)] where
  map : ∀ {i j : I}, (i ⟶ j) → C i ⥤ C j
  map_id : ∀ i, map (𝟙 i) = 𝟭 _
  map_comp : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k), map (f ≫ g) = map f ⋙ map g

theorem main : ∀ (I : Type*) [Category I] (A : I → Type u) (B : I → Type w)
    [∀ i, Category.{v} (A i)] [∀ i, Category.{x} (B i)] (C : Diagram I A) (D : Diagram I B)
    (L : ∀ i, A i ⥤ B i) (R : ∀ i, B i ⥤ A i) (a : ∀ i, L i ⊣ R i)
    (s : ∀ {i j} (f : i ⟶ j), TwoSquare (C.map f) (L i) (L j) (D.map f)),
    (∀ i, HEq (s (𝟙 i)) (TwoSquare.mk (𝟭 _) (L i) (L i) (𝟭 _) (𝟙 (L i)))) →
    (∀ {i j k} (f : i ⟶ j) (g : j ⟶ k), HEq (s (f ≫ g)) ((s f).hComp (s g))) →
    ∃ t : ∀ {i j} (f : i ⟶ j), TwoSquare (R i) (D.map f) (C.map f) (R j),
      (∀ {i j} (f : i ⟶ j), t f = mateEquiv (a i) (a j) (s f)) ∧
      (∀ i, HEq (t (𝟙 i)) (TwoSquare.mk (R i) (𝟭 _) (𝟭 _) (R i) (𝟙 (R i)))) ∧
      ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k), HEq (t (f ≫ g)) ((t f).vComp (t g)) := by sorry
end OMA.S_mo_256466
