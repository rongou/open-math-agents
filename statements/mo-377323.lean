import Mathlib

/-!
# The generic Clifford function `g - r - ⌊g/(r+1)⌋` is not always concave

Source: https://mathoverflow.net/questions/377323 (What are the possible Clifford functions of
a curve?), the only answer. The question guesses that Clifford functions of curves are concave.
The answer derives from Brill–Noether theory that the generic Clifford function of a curve of
genus `g` is `c(r) = g - r - ⌊g/(r+1)⌋` for `0 ≤ r ≤ g - 1`, and claims that this function is
concave, reducing it to `f(r-1) + f(r+1) ≥ 2 f(r)` for `1 ≤ r ≤ g - 2` with
`f(r) = ⌊g/(r+1)⌋` (an easy calculation, it says).

This file states that concavity claim, as the inequality `c(r-1) + c(r+1) ≤ 2 c(r)` for every
genus `g` and every integer `1 ≤ r ≤ g - 2`; it is false (prove `OMA.disproof`), e.g. for
`g = 8`, `r = 3`: `c(2) + c(4) = 4 + 3 = 7 > 6 = 2 c(3)`.

Conventions: `g, r` are natural numbers, `c` is computed in `ℤ`, and `⌊g/(r+1)⌋` is the natural
number division `g / (r + 1)`.

Credit: @yhay81

Not stated: the Brill–Noether formula for the generic Clifford function, the question's own
concavity guess for the Clifford functions of all curves, and its characterization question.
-/

namespace OMA.S_mo_377323

/-- The generic Clifford function `c(r) = g - r - ⌊g/(r+1)⌋`. -/
def c (g r : ℕ) : ℤ := (g : ℤ) - r - ((g / (r + 1) : ℕ) : ℤ)

theorem main : ∀ g r : ℕ, 1 ≤ r → r + 2 ≤ g → c g (r - 1) + c g (r + 1) ≤ 2 * c g r := by
  sorry

end OMA.S_mo_377323
