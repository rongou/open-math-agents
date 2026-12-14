import Mathlib

/-!
# On Richard Guy's problem D5 in "Unsolved problems in Number Theory"

Source: https://mathoverflow.net/questions/340273
Credit: @rochefall
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @rochefall.

The source recalls that Guy's problem D5 contains the Diophantine equation
`x^3 + y^3 + 2 z^3 = k` in integers `x, y, z`, and says that for `k < 1000` only the two
candidates `k = 148` and `k = 671` are left, i.e. these are the only values below `1000` for
which no integer solution is known. It then asks whether there is any known computational
effort for these two equations.

The literal question (is there a known computational effort?) is not a mathematical
proposition. `main` formalizes the mathematical problem it is about: both remaining equations
are solvable in integers,

  `x^3 + y^3 + 2 z^3 = 148`  and  `x^3 + y^3 + 2 z^3 = 671`.

This is the direction expected by Guy's D5 question (is every integer a sum of four cubes with
two of them equal?). A proof exhibits one integer solution of each equation; a disproof shows
that at least one of the two has none.

Formalization notes:
- `x, y, z` range over all of `ℤ` (negative values and zero allowed), as in the sum of three
  cubes problem the source compares with. No primitivity or size condition is imposed, since
  the source imposes none.
- The two cases are stated as one conjunction because the source asks about both equations
  together. The general D5 question for all `k` is not formalized here.
-/

namespace OMA.S_mo_340273

theorem main :
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + 2 * z ^ 3 = 148) ∧
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + 2 * z ^ 3 = 671) := by
  sorry

end OMA.S_mo_340273
