import Mathlib

/-!
# The printed reformulation of regularity in "Topological regularity for toposes"

Source: https://mathoverflow.net/questions/258398, first paragraph of the question body.
The body defines: a topological space X is regular if a point not belonging to a closed set can
be separated from it by disjoint opens. It then says: "Equivalently, this means if x ∈ U for an
open set U, then there are opens V and W with x ∈ W, V ∩ W = ∅, and U ∪ W = X."

Conventions: the first definition is Mathlib's `RegularSpace` (a point outside a closed set and
that set have disjoint neighbourhood filters; no T0 or T1 axiom), which is the body's definition
without separation axioms. The second sentence is stated exactly as printed, with x ∈ W.

Credit: @yhay81

Not stated here: the locale-theoretic notion in the next paragraph (V well inside U), which is
presumably what was meant with x ∈ V, and the question's main topic, regularity for toposes.
This statement is a side remark of the question, taken literally.
-/

namespace OMA.S_mo_258398

/-- The condition printed after "Equivalently" in the question body. -/
def PrintedCondition (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ x ∈ W ∧ V ∩ W = ∅ ∧ U ∪ W = Set.univ

/-- The printed condition is equivalent to regularity for every topological space. -/
theorem main : ∀ (X : Type) [TopologicalSpace X], RegularSpace X ↔ PrintedCondition X := by
  sorry

end OMA.S_mo_258398
