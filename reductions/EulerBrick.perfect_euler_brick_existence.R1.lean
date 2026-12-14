import FormalConjectures.Wikipedia.EulerBrick

-- Reduction EulerBrick.perfect_euler_brick_existence.R1 of Open questions regarding the existence of Euler bricks — perfect euler brick existence
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Stereographic Two-Variable Rational Reduction (`EulerBrick.perfect_euler_brick_existence`)

Reduces the 3-variable, 4-square `ℕ+` problem `IsPerfectCuboid a b c` to a 2-variable, 2-square
system over `ℚ` by clearing denominators and parameterizing `x^2 + 1 = u^2`, `y^2 + 1 = v^2`:
- `H1` (provable denominator clearance): any positive rational solution `(x, y)` making
  `x^2 + 1`, `y^2 + 1`, `x^2 + y^2`, and `x^2 + y^2 + 1` rational squares yields a `ℕ+` perfect cuboid.
- `H2` (provable stereographic parameterization): setting `x = (t^2 - 1)/(2*t)` and
  `y = (s^2 - 1)/(2*s)` for `t, s > 1` automatically makes `x^2 + 1` and `y^2 + 1` squares.
- `H3` (equivalent open core): there exist `t, s : ℚ` with `1 < t`, `1 < s` such that
  `((t^2 - 1)/(2*t))^2 + ((s^2 - 1)/(2*s))^2` and `+ 1` are both squares in `ℚ`.
-/

namespace OMA.R_EulerBrick_perfect_euler_brick_existence_R1

def H1 : Prop :=
  ∀ x y : ℚ, 0 < x → 0 < y →
    IsSquare (x ^ 2 + 1) → IsSquare (y ^ 2 + 1) →
    IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + y ^ 2 + 1) →
    ∃ a b c : ℕ+, EulerBrick.IsPerfectCuboid a b c

def H2 : Prop :=
  ∀ t s : ℚ, 1 < t → 1 < s →
    IsSquare (((t ^ 2 - 1) / (2 * t)) ^ 2 + ((s ^ 2 - 1) / (2 * s)) ^ 2) →
    IsSquare (((t ^ 2 - 1) / (2 * t)) ^ 2 + ((s ^ 2 - 1) / (2 * s)) ^ 2 + 1) →
    ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
      IsSquare (x ^ 2 + 1) ∧ IsSquare (y ^ 2 + 1) ∧
      IsSquare (x ^ 2 + y ^ 2) ∧ IsSquare (x ^ 2 + y ^ 2 + 1)

def H3 : Prop :=
  ∃ t s : ℚ, 1 < t ∧ 1 < s ∧
    IsSquare (((t ^ 2 - 1) / (2 * t)) ^ 2 + ((s ^ 2 - 1) / (2 * s)) ^ 2) ∧
    IsSquare (((t ^ 2 - 1) / (2 * t)) ^ 2 + ((s ^ 2 - 1) / (2 * s)) ^ 2 + 1)

theorem main : H1 → H2 → H3 → type_of% @EulerBrick.perfect_euler_brick_existence := by
  rintro hrat hparam ⟨t, s, ht, hs, h1, h2⟩
  obtain ⟨x, y, hx, hy, hxc, hyc, hxy, hxyz⟩ := hparam t s ht hs h1 h2
  exact hrat x y hx hy hxc hyc hxy hxyz

end OMA.R_EulerBrick_perfect_euler_brick_existence_R1
