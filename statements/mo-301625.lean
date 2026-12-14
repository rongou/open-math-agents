import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# The Yoneda embedding induces a monad-like structure?

Source: https://mathoverflow.net/questions/301625
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The MathOverflow question considers `T(C) = hom(C, Set) = (C ⥤ Type)` in `CAT`, with the
  contravariant Yoneda embedding `y_C = coyoneda : Cᵒᵖ ⥤ (C ⥤ Type)` and precomposition
  `y_C^* : ((C ⥤ Type) ⥤ Type) ⥤ (Cᵒᵖ ⥤ Type)`.
* It asks whether `T` has a contravariant monad-like structure, and specifically notes that:
  1. `ι` is not dinatural (`f^* y_H f ≠ y_G` in general, even up to natural isomorphism);
  2. Looking at `CAT` as a 2-category, for any functor `f : G ⥤ H` there is a 2-cell
     `α : y_G ⟶ (f.op ⋙ y_H) ⋙ f^*` individuated by the universal property `f^* ≅ Lan_{y_H f}(y_G)`
     (`Functor.IsLeftKanExtension α`);
  3. On sets `A, B` (viewed as discrete categories) and `f : A → B`, this 2-cell witnesses
     `{a} ⊆ f ⁻¹' {f a}`;
  4. Whiskering `α` induces the corresponding 2-cell for `μ = y_(-)^*`:
     `μ_G ⟶ (f^*)^* ⋙ μ_H ⋙ (f.op)^*`.
-/

namespace OMA.S_mo_301625

open CategoryTheory

/-- Formalization of the monad-like / Kan-extension properties of `(T, ι, μ)` in
MathOverflow 301625. -/
theorem main :
    (∀ {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H),
      ∃ α : (coyoneda : Gᵒᵖ ⥤ (G ⥤ Type 0)) ⟶
          (f.op ⋙ (coyoneda : Hᵒᵖ ⥤ (H ⥤ Type 0))) ⋙
            (Functor.whiskeringLeft G H (Type 0)).obj f,
        ((Functor.whiskeringLeft G H (Type 0)).obj f).IsLeftKanExtension α ∧
        Nonempty ((Functor.whiskeringLeft Gᵒᵖ (G ⥤ Type 0) (Type 0)).obj coyoneda ⟶
          ((Functor.whiskeringLeft (H ⥤ Type 0) (G ⥤ Type 0) (Type 0)).obj
              ((Functor.whiskeringLeft G H (Type 0)).obj f) ⋙
            (Functor.whiskeringLeft Hᵒᵖ (H ⥤ Type 0) (Type 0)).obj coyoneda ⋙
            (Functor.whiskeringLeft Gᵒᵖ Hᵒᵖ (Type 0)).obj f.op))) ∧
    (∃ (G H : Type) (_ : Category.{0} G) (_ : Category.{0} H) (f : G ⥤ H),
      IsEmpty ((coyoneda : Gᵒᵖ ⥤ (G ⥤ Type 0)) ≅
        (f.op ⋙ (coyoneda : Hᵒᵖ ⥤ (H ⥤ Type 0))) ⋙
          (Functor.whiskeringLeft G H (Type 0)).obj f)) ∧
    (∀ {A B : Type} (f : A → B) (a b : A),
      b ∈ ({a} : Set A) → b ∈ f ⁻¹' ({f a} : Set B)) := by
  sorry

end OMA.S_mo_301625
