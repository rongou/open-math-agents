import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Embeddings of groups and posets into categories

Source: https://mathoverflow.net/questions/354473 (question body).

The question recalls two standard embeddings into `Cat`:
(1) viewing a group `G` as a one-object category `SingleObj G`, where functors
`SingleObj G ⥤ SingleObj H` correspond bijectively to group homomorphisms `G →* H`; and
(2) viewing a poset (preorder) `P` as a thin category, where functors `P ⥤ Q` correspond
bijectively to monotone maps `P →o Q`.

Credit: @yhay81

Not stated: the main question asking for other cohomology-preserving embeddings of categories
into `Cat`.
-/

open CategoryTheory

namespace OMA.S_mo_354473

/-- Functors between one-object categories `SingleObj G ⥤ SingleObj H` are in bijection with
group homomorphisms `G →* H`, and functors between preorders `P ⥤ Q` (as thin categories) are
in bijection with monotone maps `P →o Q`. -/
theorem main :
    (∀ (G H : Type) [Group G] [Group H],
      Nonempty ((SingleObj G ⥤ SingleObj H) ≃ (G →* H))) ∧
    (∀ (P Q : Type) [Preorder P] [Preorder Q],
      Nonempty ((P ⥤ Q) ≃ (P →o Q))) := by
  sorry

end OMA.S_mo_354473
