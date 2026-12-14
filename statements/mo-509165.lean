import Mathlib

/-!
# Is Ramanujan's $G_{1255}$ connected to the snub dodecadodecahedron?

Source: https://mathoverflow.net/questions/509165
Credit: @bry789123-star

The post states, as a fact it builds on: if `r` is the real root of the cubic
`r^3 - 9 r^2 + 4 r - 1 = 0`, then the two real roots of `2 x^4 - 5 x^3 + 3 x + 1 = 0` are
`x = (5 + sqrt (1 + 8 r) -+ sqrt (74 - 8 r + 58 / sqrt (1 + 8 r))) / 8`.
Stated here: the two displayed numbers are different, and a real `x` is a root of the
quartic exactly when it is one of them.
The post's wider question (whether the constants of the snub polyhedra are related to the
Ramanujan class invariants `G_n`, in particular `G_1255`) is not what is stated.
-/

namespace OMA.S_mo_509165

theorem main : ∀ r : ℝ, r ^ 3 - 9 * r ^ 2 + 4 * r - 1 = 0 →
    (5 + Real.sqrt (1 + 8 * r) - Real.sqrt (74 - 8 * r + 58 / Real.sqrt (1 + 8 * r))) / 8 ≠
      (5 + Real.sqrt (1 + 8 * r) + Real.sqrt (74 - 8 * r + 58 / Real.sqrt (1 + 8 * r))) / 8 ∧
    ∀ x : ℝ, 2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 = 0 ↔
      (x = (5 + Real.sqrt (1 + 8 * r) -
            Real.sqrt (74 - 8 * r + 58 / Real.sqrt (1 + 8 * r))) / 8 ∨
       x = (5 + Real.sqrt (1 + 8 * r) +
            Real.sqrt (74 - 8 * r + 58 / Real.sqrt (1 + 8 * r))) / 8) := by
  sorry

end OMA.S_mo_509165
