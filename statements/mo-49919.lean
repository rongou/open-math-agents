import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Yoneda

/-!
# About Michael Barr immersion theorem for regular categories, and pretopos

Source: https://mathoverflow.net/questions/49919
Credit: @yhay81

In the proof of Barr's embedding theorem for regular categories, the
contravariant Yoneda embedding `h⁻ : Cᵒᵖ ⥤ (C ⥤ Type)` sends every
regular epimorphism (coequalizer) in `C` to a regular monomorphism
(equalizer, and in particular a monomorphism) in `C ⥤ Type`.
We formalize this directly: if `f : X ⟶ Y` is a coequalizer of a parallel
pair `u, v : Z ⟶ X` in a small category `C`, then
`coyoneda.map f.op : coyoneda.obj (op Y) ⟶ coyoneda.obj (op X)` is an
equalizer of `coyoneda.map u.op` and `coyoneda.map v.op` in `C ⥤ Type`
and is a monomorphism.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_49919

theorem main :
    ∀ (C : Type) [SmallCategory C] (Z X Y : C)
      (u v : Z ⟶ X) (f : X ⟶ Y) (hf : u ≫ f = v ≫ f),
      Nonempty (IsColimit (Cofork.ofπ f hf)) →
      ∃ (hcond : coyoneda.map f.op ≫ coyoneda.map u.op =
          coyoneda.map f.op ≫ coyoneda.map v.op),
        Nonempty (IsLimit (Fork.ofι (coyoneda.map f.op) hcond)) ∧
        Mono (coyoneda.map f.op) := by
  sorry

end OMA.S_mo_49919
