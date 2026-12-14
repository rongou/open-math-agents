import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Torsion

/-!
# Primary decomposition and cardinality product formula for finite abelian groups

Source: https://mathoverflow.net/questions/356154 (comment on the question:
"Finite abelian groups are products of the ℓ-primary parts, and the
cardinality of a finite set multiplies under products").

For any finite additive abelian group `G` (`[AddCommGroup G] [Fintype G]`),
let `P := (Fintype.card G).primeFactors` and let `AddCommGroup.primaryComponent G p`
be the `p`-primary subgroup `{g : G | ∃ k : ℕ, p ^ k • g = 0}`. We prove:
1. `G` is isomorphic as an additive group to the product of its `p`-primary
   components over `p ∈ P`:
   `Nonempty (G ≃+ ∀ p : P, AddCommGroup.primaryComponent G p)`;
2. the cardinality of `G` factors as the product of the cardinalities of its
   `p`-primary components:
   `Fintype.card G = ∏ p ∈ P, Nat.card (AddCommGroup.primaryComponent G p)`.

Credit: @yhay81

Not stated: Lefschetz trace formulas for `ℓ^∞`-torsion of abelian varieties
over finite fields or étale cohomology lifts.
-/

open scoped BigOperators

namespace OMA.S_mo_356154

/-- Every finite additive abelian group is isomorphic to the product of its
`p`-primary components over prime divisors of its order, and its cardinality
equals the product of their cardinalities. -/
theorem main :
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      Nonempty (G ≃+ ∀ p : (Fintype.card G).primeFactors,
        AddCommGroup.primaryComponent G p.1) ∧
      Fintype.card G =
        ∏ p ∈ (Fintype.card G).primeFactors,
          Nat.card (AddCommGroup.primaryComponent G p) := by
  sorry

end OMA.S_mo_356154
