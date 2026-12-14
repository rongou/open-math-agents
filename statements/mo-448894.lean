import Mathlib.CategoryTheory.Limits.ColimitLimit
import Mathlib.CategoryTheory.Limits.Fubini

/-!
# Canonical colimit-limit comparison morphism and Fubini rule for colimits

Source: https://mathoverflow.net/questions/448894 (question body, canonical map
`colim_k lim_j F(j, k) → lim_j colim_k F(j, k)` and the Fubini rule that colimits always
commute with colimits).
Credit: @yhay81

The question recalls the canonical map `colim_{k ∈ K} lim_{j ∈ J} F(j, k) → lim_{j ∈ J} colim_{k ∈ K} F(j, k)`
and notes that colimits always commute with colimits by the Fubini rule. We formalize both
statements for small categories `J`, `K`, a category `C` with `J`-limits, `J`-colimits,
`K`-colimits, and `(J × K)`-colimits, and any bifunctor `F : J × K ⥤ C`:
1. There is a unique morphism `colim_k lim_j F(j, k) ⟶ lim_j colim_k F(j, k)` compatible with
   the canonical projections and inclusions.
2. There is an isomorphism `colim_k colim_j F(j, k) ≅ colim_j colim_k F(j, k)` compatible with
   the double colimit inclusions.

Not stated here: the characterization of small `∞`-categories `J` whose limits commute with
all colimits in `T(h)`-local spectra.
-/

namespace OMA.S_mo_448894

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.prod CategoryTheory.Prod

theorem main :
    ∀ (J K C : Type) [SmallCategory J] [SmallCategory K] [SmallCategory C]
      [HasLimitsOfShape J C] [HasColimitsOfShape J C] [HasColimitsOfShape K C]
      [HasColimitsOfShape (J × K) C] (F : J × K ⥤ C),
      (∃! f : colimit (curry.obj (CategoryTheory.Prod.swap K J ⋙ F) ⋙ lim) ⟶ limit (curry.obj F ⋙ colim),
        ∀ (j : J) (k : K),
          colimit.ι (curry.obj (CategoryTheory.Prod.swap K J ⋙ F) ⋙ lim) k ≫ f ≫ limit.π (curry.obj F ⋙ colim) j =
            limit.π ((curry.obj (CategoryTheory.Prod.swap K J ⋙ F)).obj k) j ≫ colimit.ι ((curry.obj F).obj j) k) ∧
      (∃ e : colimit (curry.obj (CategoryTheory.Prod.swap K J ⋙ F) ⋙ colim) ≅ colimit (curry.obj F ⋙ colim),
        ∀ (j : J) (k : K),
          colimit.ι ((curry.obj (CategoryTheory.Prod.swap K J ⋙ F)).obj k) j ≫
            colimit.ι (curry.obj (CategoryTheory.Prod.swap K J ⋙ F) ⋙ colim) k ≫ e.hom =
          colimit.ι ((curry.obj F).obj j) k ≫ colimit.ι (curry.obj F ⋙ colim) j) := by
  sorry

end OMA.S_mo_448894
