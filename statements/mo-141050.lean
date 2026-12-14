import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Invariant subring of an integrally closed domain is integrally closed

Source: https://mathoverflow.net/questions/141050 (comment on the unanswered question).
Credit: @yhay81

In the comments on the question, the author remarks that if a variety (or coordinate ring) is
normal, then its quotient under a group action is still normal. This statement formalizes the
underlying commutative-algebra theorem: for any integrally closed integral domain `A` and any
group `G` acting on `A` by ring automorphisms (`MulSemiringAction G A`), the invariant subring
`FixedPoints.subring A G` is integrally closed (`IsIntegrallyClosed (FixedPoints.subring A G)`).

Not stated here: seminormality of symmetric products of nodal curves or SLC singularities.
-/

namespace OMA.S_mo_141050

/-- If `A` is an integrally closed domain and a group `G` acts on `A` by ring automorphisms,
then the fixed-point subring `FixedPoints.subring A G` is integrally closed. -/
theorem main :
    ∀ (A G : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
      [Group G] [MulSemiringAction G A],
      IsIntegrallyClosed (FixedPoints.subring A G) := by
  sorry

end OMA.S_mo_141050
