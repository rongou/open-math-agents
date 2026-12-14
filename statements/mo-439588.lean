import Mathlib.SetTheory.Cardinal.Basic

/-!
# Characterization of Well-Orders via Strictly Increasing Cardinalities

Source: https://mathoverflow.net/questions/439588 (question body).
In motivating the question of whether "strongly unbounded logics are unbounded" is equivalent
to "no descending sequence of cardinals", the question body states: a linear order `I` is a
well-order if and only if there is a family of sets `X_i` (`i ∈ I`) such that
`i < j → |X_i| < |X_j|`.

Conventions: a linear order is a `LinearOrder` on `I : Type`, being a well-order is
`WellFounded ((· < ·) : I → I → Prop)`, and cardinalities of types `X i : Type` are given by
`Cardinal.mk (X i)`.

Credit: @yhay81

Not stated here: the reverse-mathematical equivalence over ZF between "strongly unbounded
logics are unbounded" and "no descending sequence of cardinals".
-/

namespace OMA.S_mo_439588

/-- A linear order `I` is well-founded if and only if there exists a family of types
`X : I → Type` with strictly increasing cardinalities `i < j → #(X i) < #(X j)`. -/
theorem main :
    ∀ (I : Type) [LinearOrder I],
      WellFounded ((· < ·) : I → I → Prop) ↔
        ∃ X : I → Type, ∀ i j : I, i < j → Cardinal.mk (X i) < Cardinal.mk (X j) := by
  sorry

end OMA.S_mo_439588
