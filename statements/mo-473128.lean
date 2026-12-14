import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Simplicial right Kan extensions and Cartesian transformations

Source: https://mathoverflow.net/questions/473128

For any category `C` and any diagram `F : Fin 2 × AugmentedSimplexCategoryᵒᵖ ⥤ C`
(representing a natural transformation `F₀ ⇒ F₁` between augmented simplicial objects in `C`),
let `J ⊆ Fin 2 × AugmentedSimplexCategoryᵒᵖ` be the full subcategory spanned by
`(0, [-1])` and `{1} × AugmentedSimplexCategoryᵒᵖ`.
Then `F` is a pointwise right Kan extension of its restriction `J.ι ⋙ F` along `J.ι`
if and only if `F` defines a Cartesian natural transformation from `F₀` to `F₁`, i.e., for every
morphism `f : x ⟶ y` in `AugmentedSimplexCategoryᵒᵖ`, the naturality square
`F(0, x) → F(1, x)`, `F(0, x) → F(0, y)`, `F(1, x) → F(1, y)`, `F(0, y) → F(1, y)`
is a pullback square.

Credit: @yhay81
-/

open CategoryTheory

namespace OMA.S_mo_473128

/-- The full subcategory `{(0, [-1])} ∪ ({1} × Δ₊ᵒᵖ)` of `Δ¹ × Δ₊ᵒᵖ`. -/
def subDiag : ObjectProperty (Fin 2 × AugmentedSimplexCategoryᵒᵖ) :=
  fun p => (p.1 = 0 ∧ p.2 = Opposite.op WithInitial.star) ∨ p.1 = 1

/-- The unique arrow `0 ⟶ 1` in `Fin 2`. -/
def arrow01 : (0 : Fin 2) ⟶ (1 : Fin 2) :=
  homOfLE (by decide)

theorem main :
    ∀ {C : Type*} [Category* C]
      (F : (Fin 2 × AugmentedSimplexCategoryᵒᵖ) ⥤ C),
      Nonempty
        ((Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))).IsPointwiseRightKanExtension) ↔
      ∀ {x y : AugmentedSimplexCategoryᵒᵖ} (f : x ⟶ y),
        IsPullback
          (F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)))
          (F.map ((𝟙 (0 : Fin 2), f) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), y)))
          (F.map ((𝟙 (1 : Fin 2), f) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), y)))
          (F.map ((arrow01, 𝟙 y) : ((0 : Fin 2), y) ⟶ ((1 : Fin 2), y))) := by
  sorry

end OMA.S_mo_473128
