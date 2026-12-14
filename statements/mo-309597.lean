import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear recurrence modulo m implies ultimate periodicity

Source: https://mathoverflow.net/questions/309597 (question body: the implication in the
statement of the Specker-Blatter theorem that satisfying a linear recurrence relation modulo `m`
implies ultimate periodicity modulo `m`).

Conventions: for `m : ℕ` with `NeZero m`, order `k : ℕ` with `1 ≤ k`, coefficients
`c : Fin k → ZMod m`, and a sequence `a : ℕ → ZMod m` satisfying
`∀ n : ℕ, a (n + k) = ∑ i : Fin k, c i * a (n + i.val)`, we state that `a` is ultimately
periodic: `∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n`.

Credit: @yhay81

Not stated here: the Specker-Blatter theorem itself (that monadic second-order definable
classes with unary and binary relations satisfy a linear recurrence modulo `m`) and the
specific questions about Specker's 1988 proof.
-/

namespace OMA.S_mo_309597

/-- Any sequence in `ZMod m` (`m ≠ 0`) satisfying a homogeneous linear recurrence of order
`k ≥ 1` is ultimately periodic. -/
theorem main :
    ∀ (m k : ℕ) [NeZero m],
      1 ≤ k →
        ∀ (c : Fin k → ZMod m) (a : ℕ → ZMod m),
          (∀ n : ℕ, a (n + k) = ∑ i : Fin k, c i * a (n + i.val)) →
            ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n := by
  sorry

end OMA.S_mo_309597
