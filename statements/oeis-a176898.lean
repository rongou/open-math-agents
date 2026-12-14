import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# A176898: Sun's conjecture on a congruence for sums of `a(n) / 108^n`

Source: https://oeis.org/A176898
Credit: @ahmedeidmansy

`a(n) = C(6n,3n) * C(3n,n) / (2 * (2n+1) * C(2n,n))` (OEIS A176898), an integer for every `n ≥ 1` (the formula gives 1/2 at `n = 0`, which is not used).
The entry records a conjecture of Zhi-Wei Sun: for every prime `p > 3`,
`∑_{n=1}^{p-1} a(n) / 108^n ≡ 0 (mod p)` if `p ≡ 1, 11 (mod 12)`, and `≡ -1 (mod p)` otherwise.

Formalization notes. `a n` is the natural-number quotient; the formula is an exact quotient
(the sequence is integral), so this is the true value. The sum is taken in `ZMod p`, where `108`
is invertible because `p > 3`.
-/

namespace OMA.S_oeis_a176898

/-- `a(n) = C(6n,3n) * C(3n,n) / (2 * (2n+1) * C(2n,n))` (OEIS A176898). -/
def a (n : ℕ) : ℕ :=
  ((6 * n).choose (3 * n) * (3 * n).choose n) / (2 * (2 * n + 1) * (2 * n).choose n)

/-- Sun's conjecture on A176898. -/
theorem main : ∀ p : ℕ, p.Prime → 3 < p →
    (∑ n ∈ Finset.Ico 1 p, (a n : ZMod p) * ((108 : ZMod p) ^ n)⁻¹) =
      if p % 12 = 1 ∨ p % 12 = 11 then 0 else -1 := by
  sorry

end OMA.S_oeis_a176898
