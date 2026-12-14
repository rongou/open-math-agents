import Mathlib

/-!
# OEIS A327910: a binary table of the "prime + prime" kind.

Source: https://oeis.org/A327910
Credit: @sia536918-cell

The entry describes an array in which every element equals its topmost value plus its
leftmost value, where the topmost row and the leftmost column are the indicator of
`2 * n + 1` being prime (A101264), read with `n = 0, 1, 2, ...`. The successive
antidiagonals are the rows of a triangle, row `n` having `n + 1` entries.

`main` states the triangle: entry `k` of row `n` is `b k + b (n - k)` with `b` the
primality indicator, for rows `0..11` (78 terms, the whole DATA section of the entry).
The formula reproduces the entry's data exactly, checked independently by enumerating the
indicator and the antidiagonals.
-/

namespace OMA.S_oeis_a327910

/-- Indicator of `2 * n + 1` being prime (A101264). -/
def b (n : Nat) : Nat := if (2 * n + 1).Prime then 1 else 0

/-- Row `n` of the triangle: the `n`-th antidiagonal of the array `A i j = b i + b j`. -/
def row (n : Nat) : List Nat :=
  (List.range (n + 1)).map fun k => b k + b (n - k)

theorem main :
    row 0 = [0] ∧
    row 1 = [1, 1] ∧
    row 2 = [1, 2, 1] ∧
    row 3 = [1, 2, 2, 1] ∧
    row 4 = [0, 2, 2, 2, 0] ∧
    row 5 = [1, 1, 2, 2, 1, 1] ∧
    row 6 = [1, 2, 1, 2, 1, 2, 1] ∧
    row 7 = [0, 2, 2, 1, 1, 2, 2, 0] ∧
    row 8 = [1, 1, 2, 2, 0, 2, 2, 1, 1] ∧
    row 9 = [1, 2, 1, 2, 1, 1, 2, 1, 2, 1] ∧
    row 10 = [0, 2, 2, 1, 1, 2, 1, 1, 2, 2, 0] ∧
    row 11 = [1, 1, 2, 2, 0, 2, 2, 0, 2, 2, 1, 1] := by
  sorry

end OMA.S_oeis_a327910
