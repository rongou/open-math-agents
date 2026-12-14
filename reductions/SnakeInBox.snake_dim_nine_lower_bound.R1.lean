import FormalConjectures.Wikipedia.SnakeInTheBox

/-!
# Reduction of the dimension-nine snake lower bound

`SnakeInBox.snake_dim_nine_lower_bound` says `190 ≤ LongestSnakeInTheBox 9`. The bound is the
supremum of the lengths of snakes, so it splits into two independent obligations. The hard part is
a construction: an explicit induced path of length 190 in the nine-dimensional cube. The other part
is the bridge that any snake of that length certifies a lower bound for the supremum, which is a
general statement about `LongestSnakeInTheBox` and holds in every dimension.
-/

namespace OMA.R_SnakeInBox_snake_dim_nine_lower_bound_R1

open SnakeInBox SimpleGraph

/-- The construction: an induced path of length 190 exists in the nine-dimensional cube. -/
def H1 : Prop := ∃ S : Subgraph (Hypercube 9), IsSnakeInGraphOfLength (Hypercube 9) S 190

/-- The bridge: any snake of length 190 bounds the longest snake from below. -/
def H2 : Prop :=
  ∀ S : Subgraph (Hypercube 9), IsSnakeInGraphOfLength (Hypercube 9) S 190 →
    190 ≤ LongestSnakeInTheBox 9

theorem main : H1 → H2 → type_of% @SnakeInBox.snake_dim_nine_lower_bound := by
  intro h1 h2
  obtain ⟨S, hS⟩ := h1
  exact h2 S hS

end OMA.R_SnakeInBox_snake_dim_nine_lower_bound_R1
