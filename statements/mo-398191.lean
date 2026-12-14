import Mathlib.Data.Real.Basic

/-!
# Which polygons tessellate the hyperbolic plane?

Source: https://mathoverflow.net/questions/398191
Credit: @yhay81

The question asks whether there exist hyperbolic triangles and quadrilaterals that cannot
tessellate the hyperbolic plane `ℍ²`, and comment [6] notes that an equiangular hyperbolic
triangle with every angle `59°` cannot tile `ℍ²`.

In any tiling of `ℍ²` by congruent copies of an equiangular `n`-gon of interior angle `α`,
meeting around a vertex requires `k α = 2π` (vertex-to-vertex) or `k α = π` (vertex on an
edge) for some `k ∈ ℕ`. We prove:
1. An equiangular hyperbolic triangle of angle `59° = (59 / 180) π` is a valid hyperbolic
   triangle (`3 · 59 < 180`), yet no `k : ℕ` satisfies `k · 59 = 360` or `k · 59 = 180`.
2. An equiangular hyperbolic quadrilateral of angle `89° = (89 / 180) π` is a valid
   hyperbolic quadrilateral (`4 · 89 < 360`), yet no `k : ℕ` satisfies `k · 89 = 360` or
   `k · 89 = 180`.
3. General angle-divisibility criterion and infinite family: for every `n ≥ 3` and every
   `m ≥ 3`, the angle `α = (a / b) π` with `a = 2^m (n - 2) - 1` and `b = 2^m n` defines a
   valid equiangular hyperbolic `n`-gon (`0 < n a < (n - 2) b`) for which no `k : ℕ`
   satisfies `k a = 2 b` or `k a = b`.
-/

namespace OMA.S_mo_398191

theorem main :
    (3 * 59 < 180 ∧ ∀ k : ℕ, k * 59 ≠ 360 ∧ k * 59 ≠ 180) ∧
    (4 * 89 < 360 ∧ ∀ k : ℕ, k * 89 ≠ 360 ∧ k * 89 ≠ 180) ∧
    (∀ (n a b : ℕ), 3 ≤ n → 0 < a → 0 < b →
      ((∃ k : ℕ, k * a = 2 * b ∨ k * a = b) ↔ a ∣ 2 * b)) ∧
    (∀ (n m : ℕ), 3 ≤ n → 3 ≤ m →
      let a : ℕ := 2 ^ m * (n - 2) - 1
      let b : ℕ := 2 ^ m * n
      0 < a ∧ n * a < (n - 2) * b ∧ ∀ k : ℕ, k * a ≠ 2 * b ∧ k * a ≠ b) := by
  sorry

end OMA.S_mo_398191
