import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.CharP.Defs

/-!
# Points with residue fields having big inseparability degree cannot be contained in smooth hypersurfaces

Source: https://mathoverflow.net/questions/443366 (comment on the question by Ben C: the maximal
ideal `(x^{p^n} - t, y)` in `k[x, y]` where `t ∈ k` is not a `p`-th power, relying on the
irreducibility of `X^p - t` over a field `k` of characteristic `p`).
Credit: @yhay81

For a prime `p` (`[Fact p.Prime]`), a field `k` of characteristic `p` (`[CharP k p]`), and an
element `t : k` that is not a `p`-th power in `k` (`∀ a : k, a ^ p ≠ t`), we state that the
polynomial `Polynomial.X ^ p - Polynomial.C t ∈ k[X]` is irreducible.

Not stated here: the general `X^{p^n} - t` case, the counterexample in `Spec(k[x, y])`, and the
main question on smooth hypersurfaces containing points of high inseparability degree.
-/

open scoped Polynomial

namespace OMA.S_mo_443366

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (t : k),
      (∀ a : k, a ^ p ≠ t) →
      Irreducible (Polynomial.X ^ p - Polynomial.C t : k[X]) := by
  sorry

end OMA.S_mo_443366
