import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Algebra.Equiv

/-!
# Action of a group `G` by `k`-algebra automorphisms on the group algebra `k[M]` of a `G`-lattice

Source: https://mathoverflow.net/questions/470315 (question body, version 3).
Credit: @yhay81

In the statement of the multiplicative Noether's problem, the question notes that for a
`G`-lattice `M`, the group `G` acts by `k`-algebra automorphisms on the group algebra
`k[M]` (sending the basis element corresponding to `m ∈ M` to `g • m`).

We formalize this for any group `G`, commutative ring `k`, and additive abelian group `M`
equipped with a distributive action `[DistribMulAction G M]`: there exists a group
homomorphism `φ : G →* (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M)` satisfying
`φ g (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (g • m) r` for all `g : G`,
`m : M`, and `r : k`.

Not stated here: rationality of the invariant function field `Frac(k[M])^G` or the inverse
Galois problem.
-/

namespace OMA.S_mo_470315

/-- For any group `G` acting by additive automorphisms on an additive abelian group `M` and
any commutative ring `k`, `G` acts by `k`-algebra automorphisms on `AddMonoidAlgebra k M`
via `single m r ↦ single (g • m) r`. -/
theorem main :
    ∀ {G k M : Type} [Group G] [CommRing k] [AddCommGroup M] [DistribMulAction G M],
      ∃ φ : G →* (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M),
        ∀ (g : G) (m : M) (r : k),
          φ g (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (g • m) r := by
  sorry

end OMA.S_mo_470315
