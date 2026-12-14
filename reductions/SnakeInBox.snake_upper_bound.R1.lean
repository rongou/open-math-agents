import FormalConjectures.Wikipedia.SnakeInTheBox

/-!
# Reduction of the snake-in-the-box upper bound

`SnakeInBox.snake_upper_bound` says `LongestSnakeInTheBox n ≤ 2 ^ (n - 1)` for `n ≥ 1`. The bound
has two different proofs below and above dimension nine. For `n ≤ 8` the exact values of the
longest snake are known, so the bound is a consequence of the table of values. From `n = 9`
onwards no exact value is known in general, and the bound needs the combinatorial argument of
Danzer and Klee. The finite range and the asymptotic range are independent obligations, and the
threshold `8` is where the table stops.
-/

namespace OMA.R_SnakeInBox_snake_upper_bound_R1

open SnakeInBox

/-- The finite range: the bound in the dimensions where the exact values are known. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 8 → LongestSnakeInTheBox n ≤ 2 ^ (n - 1)

/-- The general range: the bound from dimension nine onwards. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → LongestSnakeInTheBox n ≤ 2 ^ (n - 1)

theorem main : H1 → H2 → type_of% @SnakeInBox.snake_upper_bound := by
  intro h1 h2
  intro n hn
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_SnakeInBox_snake_upper_bound_R1
