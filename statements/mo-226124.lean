import Mathlib

/-!
# A winning move for the first player in 3 x 3 x ω Ordinal Chomp

Source: https://mathoverflow.net/questions/226124
Credit: @z7Bri

Ordinal Chomp is played between two players on `3 × 3 × ω` (`Fin 3 × Fin 3 × ℕ`).
A move picks any remaining cell `(i, j, k)` and removes all `(i', j', k')` with
`i ≤ i'`, `j ≤ j'`, and `k ≤ k'`. The player forced to take `(0, 0, 0)` loses.

The question asks whether the first player has a winning move (and hence a winning
strategy) from the full board `Set.univ`. Because the board is infinite, a winning
strategy may have arbitrary ordinal height under infinite branching, which is
captured faithfully by the strictly positive inductive predicate `Wins`: a position
`S` is winning for the player to move iff there exists a non-poison move `c ∈ S`
such that every non-poison reply `d` leaves a winning position `chomp (chomp S c) d`.
-/

namespace OMA.S_mo_226124

/-- A cell on the `3 × 3 × ω` Ordinal Chomp board. -/
abbrev Cell := Fin 3 × Fin 3 × ℕ

/-- Removing `c` and all cells coordinatewise `≥ c` from the remaining board `S`. -/
def chomp (S : Set Cell) (c : Cell) : Set Cell :=
  S \ {p : Cell | c.1 ≤ p.1 ∧ c.2.1 ≤ p.2.1 ∧ c.2.2 ≤ p.2.2}

/-- `Wins S` holds when the player to move from board state `S` has a winning strategy:
there is a legal non-poison move `c ∈ S` (`c ≠ (0, 0, 0)`) such that for every legal
non-poison reply `d ∈ chomp S c` (`d ≠ (0, 0, 0)`), the resulting position
`chomp (chomp S c) d` is again winning for the player to move. -/
inductive Wins : Set Cell → Prop
  | move {S : Set Cell} (c : Cell) (hc : c ∈ S) (hne : c ≠ (0, 0, 0))
      (hreply : ∀ d ∈ chomp S c, d ≠ (0, 0, 0) → Wins (chomp (chomp S c) d)) : Wins S

/-- Does the first player have a winning move in `3 × 3 × ω` Ordinal Chomp? -/
theorem main : Wins Set.univ := by
  sorry

end OMA.S_mo_226124
