import FormalConjectures.Wikipedia.SnakeInTheBox

/-!
# Second decomposition of the known snake-in-the-box values

`SnakeInBox.snake_small_dimensions` is a list equality for the dimensions `0` to `8`. The first
reduction groups the eight values; this one splits the equality along a different axis. A value
can be missed in two ways: a snake that long might not exist, or a longer snake might exist. The
lower bounds are constructive (each is witnessed by an explicit snake) and say nothing about the
upper bounds, while the upper bounds are the hard combinatorial part and say nothing about which
lengths are attained. Both directions together are exactly the equality.
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R2

open SnakeInBox List

/-- Every listed length is attained: a snake that long exists in that dimension. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 9 →
    ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0 ≤ LongestSnakeInTheBox k

/-- No longer snake exists in those dimensions. -/
def H2 : Prop :=
  ∀ k : ℕ, k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

theorem main : H1 → H2 → type_of% @SnakeInBox.snake_small_dimensions := by
  intro h1 h2
  have key : ∀ k : ℕ, k < 9 →
      LongestSnakeInTheBox k = ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0 := by
    intro k hk
    exact le_antisymm (h2 k hk) (h1 k hk)
  simp only [show (range 9 : List ℕ) = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, map_cons, map_nil,
    key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega),
    key 5 (by omega), key 6 (by omega), key 7 (by omega), key 8 (by omega)]
  simp

end OMA.R_SnakeInBox_snake_small_dimensions_R2
