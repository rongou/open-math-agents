import Mathlib

/-!
# Left autonomy implies right autonomy in a braided monoidal category

Antonin Delpeuch and Jamie Vicary, *The Word Problem for Braided Monoidal Categories
is Unknot-Hard*, Lemma 9.
https://arxiv.org/abs/2105.04237

A braided monoidal category in which every object has a left dual also admits
a right dual for every object. The braiding transports the evaluation and
coevaluation to the opposite tensor order.
-/

namespace OMA.S_arxiv_2105_04237

open CategoryTheory

theorem main :
    ∀ (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
      [LeftRigidCategory C], Nonempty (RightRigidCategory C) := by
  sorry

end OMA.S_arxiv_2105_04237
