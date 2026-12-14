import Mathlib.CategoryTheory.Products.Basic

/-!
# Product of orthogonal factorization systems on a product category

Source: https://mathoverflow.net/questions/233747 (question body, first bullet).
Credit: @yhay81

The first bullet of the question notes that given orthogonal factorization systems
`(E, M)` on a category `A` and `(U, V)` on a category `B`, there is a product
orthogonal factorization system `(E × U, M × V)` on the product category `A × B`.

Here we define a class of morphisms in a small category `C` as a predicate
`∀ {X Y : C}, (X ⟶ Y) → Prop`, and define an orthogonal factorization system `(L, R)`
by the two axioms:
1. Every morphism `f : X ⟶ Y` factors as `f = e ≫ m` with `L e` and `R m`.
2. Every `e : X ⟶ Y` with `L e` is uniquely left-orthogonal to every `m : Z ⟶ W` with
   `R m`: for every commuting square `e ≫ v = u ≫ m`, there exists a unique diagonal
   `d : Y ⟶ Z` with `e ≫ d = u` and `d ≫ m = v`.

We then state that if `(E, M)` is an orthogonal factorization system on `A` and `(U, V)`
is an orthogonal factorization system on `B`, then the componentwise product classes
`(fun f => E f.1 ∧ U f.2, fun f => M f.1 ∧ V f.2)` form an orthogonal factorization
system on `A × B`.

Not stated here: the subsequent bullets on tensor products of presentable categories,
the small object argument, and preservation of reflective/modality properties.
-/

namespace OMA.S_mo_233747

open CategoryTheory

/-- A pair `(L, R)` of classes of morphisms in a small category `C` is an orthogonal
factorization system if every morphism factors as an `L`-morphism followed by an
`R`-morphism, and every `L`-morphism has a unique diagonal lift against every
`R`-morphism. -/
def IsOFS {C : Type} [SmallCategory C]
    (L R : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop :=
  (∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (e : X ⟶ Z) (m : Z ⟶ Y),
    L e ∧ R m ∧ e ≫ m = f) ∧
  (∀ {X Y Z W : C} (e : X ⟶ Y) (m : Z ⟶ W) (u : X ⟶ Z) (v : Y ⟶ W),
    L e → R m → e ≫ v = u ≫ m →
    ∃! d : Y ⟶ Z, e ≫ d = u ∧ d ≫ m = v)

theorem main : ∀ (A : Type) [SmallCategory A] (B : Type) [SmallCategory B]
    (E M : ∀ {X Y : A}, (X ⟶ Y) → Prop)
    (U V : ∀ {X Y : B}, (X ⟶ Y) → Prop),
    IsOFS E M → IsOFS U V →
    IsOFS (C := A × B)
      (fun {X Y} (f : X ⟶ Y) => E (Prod.fst f) ∧ U (Prod.snd f))
      (fun {X Y} (f : X ⟶ Y) => M (Prod.fst f) ∧ V (Prod.snd f)) := by
  sorry

end OMA.S_mo_233747
