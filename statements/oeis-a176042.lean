import Mathlib

/-!
# OEIS A176042: cycle decompositions of complete graphs.

Source: https://oeis.org/A176042
Credit: @sia536918-cell

The entry counts the decompositions of the complete graph on `n` vertices into cycles (odd
`n`) or into cycles and a 1-factor (even `n`), in the sense of a conjecture of Brian Alspach.
Equivalently, as in the MAPLE line of the entry, `a(n)` is the coefficient of
`x ^ (n * (n - 1) / 2)` in `1 / prod (1 - x^i, i = 3 .. n)` for odd `n`, and the analogous
coefficient with `n * (n - 2) / 2` for even `n`; that coefficient counts the multisets of
parts in `3 .. n` summing to that number.

`main` states the first 15 terms. The count was checked independently: summing over multisets
of parts in `3 .. n` reproduces the entry's data exactly.
-/

namespace OMA.S_oeis_a176042

/-- The number of multisets of parts in `[3, hi]` summing to `s`. -/
def cnt (hi s : Nat) : Nat :=
  if s = 0 then 1
  else if hi < 3 then 0
  else if s < hi then cnt (hi - 1) s
  else cnt (hi - 1) s + cnt hi (s - hi)
termination_by hi + s
decreasing_by all_goals omega

/-- `a n`: the number of the decompositions counted by A176042. -/
def a (n : Nat) : Nat :=
  if n % 2 = 1 then cnt n (n * (n - 1) / 2) else cnt n (n * (n - 2) / 2)

theorem main :
    a 3 = 1 ∧
    a 4 = 1 ∧
    a 5 = 2 ∧
    a 6 = 5 ∧
    a 7 = 20 ∧
    a 8 = 42 ∧
    a 9 = 238 ∧
    a 10 = 511 ∧
    a 11 = 3311 ∧
    a 12 = 7423 ∧
    a 13 = 52273 ∧
    a 14 = 119739 ∧
    a 15 = 894950 ∧
    a 16 = 2087761 ∧
    a 17 = 16317275 := by
  sorry

end OMA.S_oeis_a176042
