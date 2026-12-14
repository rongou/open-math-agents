import Mathlib.CategoryTheory.EqToHom

/-!
# Characterization of gaunt categories (skeletal with trivial automorphism groups)

Source: https://mathoverflow.net/questions/244732, fifth comment on the question ("gaunt
$n$-categories, which are (necessarily strict) $n$-categories in which all isomorphisms are
identities").

For 1-categories (`[Category.{0} C]`), we formalize the equivalence between:
1. `C` is gaunt: every isomorphism `e : X ≅ Y` is an identity (`∃ h : X = Y, e.hom = eqToHom h`),
2. `C` is skeletal (`∀ X Y : C, Nonempty (X ≅ Y) → X = Y`) and every object has trivial
   automorphism group (`∀ X : C, ∀ e : X ≅ X, e = Iso.refl X`).

Credit: @yhay81

Not stated here: gaunt `n`-categories, `(\infty, n)`-categories, or model structures on
monads/operads for weak `n`-categories.
-/

namespace OMA.S_mo_244732

open CategoryTheory

theorem main :
    ∀ (C : Type) [Category.{0} C],
      (∀ (X Y : C) (e : X ≅ Y), ∃ h : X = Y, e.hom = eqToHom h) ↔
      ((∀ X Y : C, Nonempty (X ≅ Y) → X = Y) ∧
       (∀ (X : C) (e : X ≅ X), e = Iso.refl X)) := by
  sorry

end OMA.S_mo_244732
