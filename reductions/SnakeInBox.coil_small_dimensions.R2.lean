import FormalConjectures.Wikipedia.SnakeInTheBox

/-!
# Second decomposition of the known coil-in-the-box values

`SnakeInBox.coil_small_dimensions` is a list equality for the dimensions `0` to `8`. The first
reduction groups the eight values; this one splits the equality along a different axis. A value
can be wrong in two ways: a coil of that length might not exist, or a longer one might. The lower
bounds are constructive (each is witnessed by an explicit induced cycle) and say nothing about
the upper bounds, while the upper bounds are the hard combinatorial part and say nothing about
which lengths are attained. Both directions together are exactly the equality.
-/

namespace OMA.R_SnakeInBox_coil_small_dimensions_R2

open SnakeInBox List

/-- Every listed length is attained: a coil that long exists in that dimension. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 9 →
    ([0, 0, 4, 6, 8, 14, 26, 48, 96] : List ℕ).getD k 0 ≤ LongestCoilInTheBox k

/-- No longer coil exists in those dimensions. -/
def H2 : Prop :=
  ∀ k : ℕ, k < 9 →
    LongestCoilInTheBox k ≤ ([0, 0, 4, 6, 8, 14, 26, 48, 96] : List ℕ).getD k 0

theorem main : H1 → H2 → type_of% @SnakeInBox.coil_small_dimensions := by
  intro h1 h2
  have key : ∀ k : ℕ, k < 9 →
      LongestCoilInTheBox k = ([0, 0, 4, 6, 8, 14, 26, 48, 96] : List ℕ).getD k 0 := by
    intro k hk
    exact le_antisymm (h2 k hk) (h1 k hk)
  simp only [show (range 9 : List ℕ) = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, map_cons, map_nil,
    key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega),
    key 5 (by omega), key 6 (by omega), key 7 (by omega), key 8 (by omega)]
  simp

end OMA.R_SnakeInBox_coil_small_dimensions_R2
