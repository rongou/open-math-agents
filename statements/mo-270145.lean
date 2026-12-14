import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Phantom category with trivial Hochschild cohomology

Source: https://mathoverflow.net/questions/270145

The question asks whether there exists a nontrivial (phantom) admissible subcategory `C`
with trivial Hochschild cohomology. Since the 0-th Hochschild cohomology `HH⁰(C)` is the
center `End(𝟭 C)` of `C`, we ask whether there exists a preadditive category `C` containing
a nonzero object `X` (`¬ IsZero X`) such that `End(𝟭 C)` is trivial (`Subsingleton`).

Credit: @yhay81
-/

namespace OMA.S_mo_270145

open CategoryTheory CategoryTheory.Limits

/-- Does there exist a preadditive category `C` with a nonzero object whose 0-th Hochschild
cohomology `End(𝟭 C)` is trivial? -/
theorem main :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C),
      (∃ X : C, ¬ IsZero X) ∧
      Subsingleton (𝟭 C ⟶ 𝟭 C) := by
  sorry

end OMA.S_mo_270145
