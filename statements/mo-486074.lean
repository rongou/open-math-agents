import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal structure is a property of a braided monoidal category

Source: https://mathoverflow.net/questions/486074 (question body, example n = 1, k = 2).

In motivating a generalization of the stabilization hypothesis, the question states that
being a symmetric monoidal category is a property rather than extra structure on a braided
monoidal category — specifically, the condition that the square of the braiding is the
identity — so the forgetful map from symmetric monoidal structures to braided monoidal
structures is injective.
Here `CategoryTheory.SymmetricCategory C` extends `CategoryTheory.BraidedCategory C` on a
monoidal category `C`, and we prove both that `SymmetricCategory.toBraidedCategory` is
injective and that a `BraidedCategory C` extends to a `SymmetricCategory C` if and only if
`∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)`.

Credit: @yhay81

Not stated: the main question asking for a general theorem on `k`-surjectivity /
`n`-connectivity of forgetful functors `Alg_{E_{k+1}}(Cat_n) → Alg_{E_k}(Cat_n)` below the
stabilization range `k < n + 2`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace OMA.S_mo_486074

/-- On any monoidal category `C`, the forgetful map `SymmetricCategory C → BraidedCategory C` is
injective, and a braided structure `b` lies in its image if and only if the square of the
braiding is the identity. -/
theorem main :
    ∀ (C : Type) [Category.{0} C] [MonoidalCategory C],
      Function.Injective (fun s : SymmetricCategory C => s.toBraidedCategory) ∧
      ∀ (b : BraidedCategory C),
        (∃ s : SymmetricCategory C, s.toBraidedCategory = b) ↔
        (∀ X Y : C, (@BraidedCategory.braiding C _ _ b X Y).hom ≫
          (@BraidedCategory.braiding C _ _ b Y X).hom = 𝟙 (X ⊗ Y)) := by
  sorry

end OMA.S_mo_486074
