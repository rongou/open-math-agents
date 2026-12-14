import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Lattice

/-!
# Unbounded Well-Ordered Subsets of Lattices Without Top Element

Source: https://mathoverflow.net/questions/433157 (question body).
In discussing the choice strength of the converse of the Knaster-Tarski theorem (Davis's
theorem), the question states that the part using the axiom of choice reduces to proving that
if `(A, ≤)` is a lattice with no top element, then `A` has an unbounded subset well-ordered
by `≤`.

Conventions: a lattice is a `Lattice A`, having no top element is `¬ ∃ t : A, ∀ x : A, x ≤ t`,
a subset `W : Set A` well-ordered by `≤` is `IsChain (· ≤ ·) W ∧ W.IsWF`, and unboundedness
is `∀ a : A, ¬ ∀ w ∈ W, w ≤ a`.

Credit: @yhay81

Not stated here: the reverse-mathematical strength of the converse of Knaster-Tarski over ZF.
-/

namespace OMA.S_mo_433157

/-- Every lattice `(A, ≤)` with no top element contains an unbounded subset well-ordered
by `≤`. -/
theorem main :
    ∀ (A : Type*) [Lattice A],
      (¬ ∃ t : A, ∀ x : A, x ≤ t) →
        ∃ W : Set A, IsChain (· ≤ ·) W ∧ W.IsWF ∧ ∀ a : A, ¬ ∀ w ∈ W, w ≤ a := by
  sorry

end OMA.S_mo_433157
