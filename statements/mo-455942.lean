import Mathlib

/-! # Simplicial resolution for commutative group scheme
https://mathoverflow.net/questions/455942

Take V = Spec k and G the additive line over an algebraically closed field.
On geometric points the disjoint union of symmetric powers is the monoid of
finite multisets of scalars, with augmentation given by summation. The
bottom extra degeneracy of a contraction must section this augmentation.
-/
namespace OMA.S_mo_455942

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
    ¬ ∃ s : k →+ Multiset k, ∀ x : k, (s x).sum = x := by sorry
end OMA.S_mo_455942
