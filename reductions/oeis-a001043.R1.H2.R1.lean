import OMAReductions.R_oeis_a001043_R1
import Mathlib

/-!
# Reduction `oeis-a001043.R1.H2.R1`

`R1` (merged) splits Zhi-Wei Sun's conjecture for sums of consecutive primes into `R1.H1` (even
`m`: every positive rational) and `R1.H2` (odd `m > 1`: every `c/d` with `d` odd).

This reduction splits `R1.H2` at its base case `m = 3`. For odd `m > 1` the block of length `m`
that starts at the prime `2` is the only block with even sum: every other block consists of `m`
odd primes with `m` odd, so its sum is odd, and the reciprocal sum can only have odd reduced
denominator. The case `m = 3` is the shortest odd block (`2 + 3 + 5 = 10` for the block starting
at `2`, then `15, 23, 31, 41, 49, 59, ...`), and no explicit representation is known for it.

The division is exactly a case split: `1 < m` and `Odd m` give `m = 3` or `m > 3`.
-/

namespace OMA.R_oeis_a001043_R1_H2_R1

open OMA.S_oeis_a001043

/-- The `m = 3` case. -/
def H1 : Prop :=
  ∀ c d : ℕ, 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

/-- The odd cases `m > 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 < m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1.H2 := by
  intro hthree hbig m hm1 hmOdd c d hc hd hdOdd
  have hne2 : m ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hmOdd
    omega
  have h3le : 3 ≤ m := by omega
  rcases eq_or_lt_of_le h3le with h | h
  · subst h
    exact hthree c d hc hd hdOdd
  · exact hbig m h hmOdd c d hc hd hdOdd

end OMA.R_oeis_a001043_R1_H2_R1
