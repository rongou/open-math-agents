import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Monoidal and symmetric structures on `Mon C` for braided and symmetric categories

Source: https://mathoverflow.net/questions/395336 (question body of unanswered question).

The question recalls the classical ordinary-category pattern before asking about $\mathbb{E}_n$-monoidal
$\infty$-categories:
1. if $\mathcal{C}$ is a braided monoidal category, then $\mathsf{Mon}(\mathcal{C})$ admits
   monoidal category structures via both the braiding $\beta_{A,B}$ and the reverse braiding
   $\beta_{B,A}^{-1}$ (`reverseBraiding C`);
2. if $\mathcal{C}$ is symmetric, then $\mathsf{Mon}(\mathcal{C})$ is a symmetric monoidal
   category, and the two braided tensor multiplications on $M \otimes N$ coincide.

Here we formalize these statements using Mathlib's `CategoryTheory.Mon`, `MonObj`,
`BraidedCategory`, `SymmetricCategory`, `reverseBraiding`, and `MonoidalCategory.tensorμ`.

Credit: @yhay81

Not stated here: $\mathbb{E}_{n-k}$-monoidal structures on $\mathbb{E}_{n-m}$-algebras in
$\mathbb{E}_n$-monoidal $\infty$-categories, or the $O(m)$-action on the $\mathbb{E}_m$-operad.
-/

namespace OMA.S_mo_395336

open CategoryTheory MonoidalCategory BraidedCategory

/-- For a braided monoidal category `C`, `Mon C` admits a monoidal category structure and
`M.X ⊗ N.X` admits monoid structures for both the given braiding and `reverseBraiding C`;
for a symmetric monoidal category `C`, `Mon C` is symmetric monoidal and the two braided tensor
multiplications on `M.X ⊗ N.X` coincide. -/
theorem main :
    (∀ (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C],
      Nonempty (MonoidalCategory (Mon C)) ∧
      ∀ (M N : Mon C),
        (∃ h₁ : MonObj (M.X ⊗ N.X),
          @MonObj.mul C _ _ (M.X ⊗ N.X) h₁ =
            @tensorμ C _ _ _ M.X N.X M.X N.X ≫ (MonObj.mul ⊗ₘ MonObj.mul)) ∧
        (∃ h₂ : MonObj (M.X ⊗ N.X),
          @MonObj.mul C _ _ (M.X ⊗ N.X) h₂ =
            @tensorμ C _ _ (reverseBraiding C) M.X N.X M.X N.X ≫ (MonObj.mul ⊗ₘ MonObj.mul))) ∧
    (∀ (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C],
      (∃ (_ : MonoidalCategory (Mon C)), Nonempty (SymmetricCategory (Mon C))) ∧
      ∀ (M N : Mon C),
        @tensorμ C _ _ _ M.X N.X M.X N.X ≫ (MonObj.mul ⊗ₘ MonObj.mul) =
        @tensorμ C _ _ (reverseBraiding C) M.X N.X M.X N.X ≫ (MonObj.mul ⊗ₘ MonObj.mul)) := by
  sorry

end OMA.S_mo_395336
