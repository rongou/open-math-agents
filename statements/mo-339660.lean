import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.FiniteType

/-!
# No ring homomorphisms from `ℝ` or `ℂ` into nonzero finitely generated `ℤ`-algebras

Source: https://mathoverflow.net/questions/339660 (comment by Simon Henry on the unanswered question).

The comment remarks that, unlike in `Set` or `Vect`, many rings admit no ring homomorphisms to
nonzero finitely presented rings; in particular, neither $\mathbb{R}$ nor $\mathbb{C}$ admits
any ring homomorphism to a nonzero finitely presented commutative ring.

Here we state the slightly stronger fact for every nonzero finitely generated commutative
$\mathbb{Z}$-algebra `A` (`[CommRing A] [Nontrivial A] [Algebra.FiniteType ℤ A]`, which in
particular includes all nonzero finitely presented commutative rings): both `ℝ →+* A` and
`ℂ →+* A` are empty (`IsEmpty`).

Credit: @yhay81

Not stated here: the codensity monad of the inclusion $\mathbf{FP\text{-}Ring} \to \mathbf{Ring}$
and the characterization of its algebras asked in the question body.
-/

namespace OMA.S_mo_339660

/-- There is no ring homomorphism from `ℝ` or `ℂ` into any nonzero finitely generated commutative
`ℤ`-algebra (in particular, into any nonzero finitely presented commutative ring). -/
theorem main :
    ∀ (A : Type*) [CommRing A] [Nontrivial A] [Algebra.FiniteType ℤ A],
      IsEmpty (ℝ →+* A) ∧ IsEmpty (ℂ →+* A) := by
  sorry

end OMA.S_mo_339660
