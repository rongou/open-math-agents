import Mathlib

/-!
# OEIS A180638: Phan Thanh Nam's upper bound for the number of bound electrons.

Source: https://oeis.org/A180638
Credit: @sia536918-cell

The entry records the bound of Phan Thanh Nam: a nucleus of charge `Z` binds fewer than
`1.22 * Z + 3.1 * Z ^ (1/3)` non-relativistic electrons (improving Lieb's `2Z + 1` for
`Z <= 6`). The sequence lists the integer part of that bound, `Z = 1, 2, 3, ...`. OFFSET 1.

`main` states the bound of each listed `Z` as an integer, that is
`floor (1.22 * Z + 3.1 * Z^(1/3))`, for every `Z` in `1..73` (the whole DATA section of the
entry). The values were checked independently against the entry's data.
-/

namespace OMA.S_oeis_a180638

/-- The integer part of Nam's bound `1.22 * Z + 3.1 * Z ^ (1/3)`. -/
noncomputable def bound (Z : Nat) : Int :=
  ⌊(1.22 : ℝ) * (Z : ℝ) + 3.1 * (Z : ℝ) ^ (1 / 3 : ℝ)⌋

theorem main :
    bound 1 = 4 ∧
    bound 2 = 6 ∧
    bound 3 = 8 ∧
    bound 4 = 9 ∧
    bound 5 = 11 ∧
    bound 6 = 12 ∧
    bound 7 = 14 ∧
    bound 8 = 15 ∧
    bound 9 = 17 ∧
    bound 10 = 18 ∧
    bound 11 = 20 ∧
    bound 12 = 21 ∧
    bound 13 = 23 ∧
    bound 14 = 24 ∧
    bound 15 = 25 ∧
    bound 16 = 27 ∧
    bound 17 = 28 ∧
    bound 18 = 30 ∧
    bound 19 = 31 ∧
    bound 20 = 32 ∧
    bound 21 = 34 ∧
    bound 22 = 35 ∧
    bound 23 = 36 ∧
    bound 24 = 38 ∧
    bound 25 = 39 ∧
    bound 26 = 40 ∧
    bound 27 = 42 ∧
    bound 28 = 43 ∧
    bound 29 = 44 ∧
    bound 30 = 46 ∧
    bound 31 = 47 ∧
    bound 32 = 48 ∧
    bound 33 = 50 ∧
    bound 34 = 51 ∧
    bound 35 = 52 ∧
    bound 36 = 54 ∧
    bound 37 = 55 ∧
    bound 38 = 56 ∧
    bound 39 = 58 ∧
    bound 40 = 59 ∧
    bound 41 = 60 ∧
    bound 42 = 62 ∧
    bound 43 = 63 ∧
    bound 44 = 64 ∧
    bound 45 = 65 ∧
    bound 46 = 67 ∧
    bound 47 = 68 ∧
    bound 48 = 69 ∧
    bound 49 = 71 ∧
    bound 50 = 72 ∧
    bound 51 = 73 ∧
    bound 52 = 75 ∧
    bound 53 = 76 ∧
    bound 54 = 77 ∧
    bound 55 = 78 ∧
    bound 56 = 80 ∧
    bound 57 = 81 ∧
    bound 58 = 82 ∧
    bound 59 = 84 ∧
    bound 60 = 85 ∧
    bound 61 = 86 ∧
    bound 62 = 87 ∧
    bound 63 = 89 ∧
    bound 64 = 90 ∧
    bound 65 = 91 ∧
    bound 66 = 93 ∧
    bound 67 = 94 ∧
    bound 68 = 95 ∧
    bound 69 = 96 ∧
    bound 70 = 98 ∧
    bound 71 = 99 ∧
    bound 72 = 100 ∧
    bound 73 = 102 := by
  sorry

end OMA.S_oeis_a180638
