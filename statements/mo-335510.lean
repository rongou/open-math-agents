import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

/-!
# Saturation of a class of morphisms under a functor satisfies 2-out-of-3 and 2-out-of-6

Source: https://mathoverflow.net/questions/335510 (question body).

The question considers the saturation `W̄` of a class of morphisms `W` in a category `C`, defined
as the class of morphisms of `C` that become isomorphisms under the localization functor
`L : C ⥤ C[W⁻¹]`. Here we formalize the fundamental closure properties of the saturated class
`{f | IsIso (L.map f)}` for any functor `L : C ⥤ D`:
1. it contains all isomorphisms (in particular all identities);
2. it is closed under composition;
3. it satisfies the 2-out-of-3 property;
4. it satisfies the 2-out-of-6 property (if `f ≫ g` and `g ≫ h` become isomorphisms under `L`,
   then so do `f`, `g`, `h`, and `f ≫ g ≫ h`).

Credit: @yhay81

Not stated here: Dwyer-Kan hammock localizations `L^H(C, W)` and `L^H(C, U, W)`, DK-equivalences
of simplicial categories, and the open question characterizing when `L^H(C, U, W) → L^H(C, W)` is
a DK-equivalence.
-/

namespace OMA.S_mo_335510

open CategoryTheory

/-- For any functor `L : C ⥤ D`, the class of morphisms inverted by `L` (`IsIso (L.map f)`)
contains all isomorphisms, is closed under composition, and satisfies both the 2-out-of-3 and
2-out-of-6 properties. -/
theorem main :
    ∀ {C D : Type*} [Category C] [Category D] (L : C ⥤ D),
      (∀ {X Y : C} (f : X ⟶ Y), IsIso f → IsIso (L.map f)) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        IsIso (L.map f) → IsIso (L.map g) → IsIso (L.map (f ≫ g))) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        IsIso (L.map (f ≫ g)) → IsIso (L.map f) → IsIso (L.map g)) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        IsIso (L.map (f ≫ g)) → IsIso (L.map g) → IsIso (L.map f)) ∧
      (∀ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        IsIso (L.map (f ≫ g)) → IsIso (L.map (g ≫ h)) →
        IsIso (L.map f) ∧ IsIso (L.map g) ∧ IsIso (L.map h) ∧ IsIso (L.map (f ≫ g ≫ h))) := by
  sorry

end OMA.S_mo_335510
