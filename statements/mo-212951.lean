import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Not every small category admits a preadditive (Ab-enriched) structure

Source: https://mathoverflow.net/questions/212951 (comment by Qiaochu Yuan on the unanswered question).
Credit: @yhay81

In the first comment on the question, Qiaochu Yuan notes by analogy that the forgetful functor
from $\mathrm{Ab}$-enriched (preadditive) categories to ordinary categories is not an
equivalence because most categories do not have zero morphisms and hence admit no
$\mathrm{Ab}$-enrichment. This statement formalizes this obstruction: in any preadditive
category, every Hom-type is nonempty, and consequently the thin category associated to the
preorder `Fin 2` (where `0 ≤ 1` but `¬ (1 ≤ 0)`) admits no `CategoryTheory.Preadditive`
structure.

Not stated here: Lurie's dg-nerve functor, Quillen equivalences, or $\infty$-categories.
-/

namespace OMA.S_mo_212951

open CategoryTheory

/-- The preorder category `Fin 2` admits no preadditive (`Ab`-enriched) structure. -/
theorem main : IsEmpty (Preadditive (Fin 2)) := by
  sorry

end OMA.S_mo_212951
