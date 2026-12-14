import Mathlib.CategoryTheory.Grothendieck

/-!
# Opfibration (cocartesian lifting) property of the Grothendieck construction

Source: https://mathoverflow.net/questions/35683 (question body, opening paragraph).
Credit: @yhay81

The question recalls that for a category `C` and a functor `F : C ⥤ Cat`, the Grothendieck
construction `∫ F` is a category equipped with a natural (op)fibration `∫ F → C`, whose
objects are pairs `(c, x)` and whose morphisms `(c, x) → (c', x')` are pairs `(f, g)` with
`f : c ⟶ c'` and `g : F(f)(x) ⟶ x'`.

Here we use Mathlib's `CategoryTheory.Grothendieck F` and its projection functor
`CategoryTheory.Grothendieck.forget F : Grothendieck F ⥤ C`, and state the cocartesian
lifting (opfibration) property: for every object `X : Grothendieck F` and morphism
`f : X.base ⟶ c'` in `C`, the canonical lift
`φ : X ⟶ ⟨c', (F.map f).toFunctor.obj X.fiber⟩` given by `⟨f, 𝟙 _⟩` projects to `f` and
satisfies the universal cocartesian property (for any `Z`, `u : X ⟶ Z`, and `h : c' ⟶ Z.base`
with `f ≫ h = u.base`, there is a unique `v` with `(forget F).map v = h` and `φ ≫ v = u`).

Not stated here: the open-ended question of how to characterize "nice" models `(C, F, e)`
of a category `D`.
-/

namespace OMA.S_mo_35683

open CategoryTheory

theorem main :
    ∀ (C : Type) [Category.{0} C] (F : C ⥤ Cat.{0, 0})
      (X : Grothendieck F) (c' : C) (f : X.base ⟶ c'),
      let Y : Grothendieck F := ⟨c', (F.map f).toFunctor.obj X.fiber⟩
      let φ : X ⟶ Y := ⟨f, 𝟙 ((F.map f).toFunctor.obj X.fiber)⟩
      (Grothendieck.forget F).map φ = f ∧
      ∀ (Z : Grothendieck F) (u : X ⟶ Z) (h : c' ⟶ Z.base),
        f ≫ h = u.base →
        ∃! v : Y ⟶ Z, (Grothendieck.forget F).map v = h ∧ φ ≫ v = u := by
  sorry

end OMA.S_mo_35683
