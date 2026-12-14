import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Full faithfulness of the slice-category functor `c ↦ (Over c, Over.forget c)`

Source: https://mathoverflow.net/questions/432534 (question body, Observation 1).

Observation 1 of the question notes that for a category `C`, the slice-category construction
`c ↦ (C / c, dom : C / c → C)` is fully faithful as a functor into categories over `C`.

Here we formalize the 1-categorical version for any small category `C`: for any objects
`c d : C`, the map sending a morphism `f : c ⟶ d` to the functor `Over.map f : Over c ⥤ Over d`
together with the strict triangle `Over.map f ⋙ Over.forget d = Over.forget c` is a bijection
between `c ⟶ d` and `{H : Over c ⥤ Over d // H ⋙ Over.forget d = Over.forget c}`.

Credit: @yhay81

Not stated here: the `∞`-categorical version in `Pr^L_κ`, the left adjoint `ev_1`, or
Observation 2.
-/

open CategoryTheory

namespace OMA.S_mo_432534

theorem main :
    ∀ (C : Type) [SmallCategory C] (c d : C),
      Function.Bijective
        (fun f : c ⟶ d =>
          (⟨Over.map f, rfl⟩ :
            {H : Over c ⥤ Over d // H ⋙ Over.forget d = Over.forget c})) := by
  sorry

end OMA.S_mo_432534
