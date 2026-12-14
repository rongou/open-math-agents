import Mathlib

/-!
# Shuffles of a toroidal square

Source: https://mathoverflow.net/questions/271115
Credit: @Katsurado

Question 1 asks whether the one-shuffle column transversal and the stated
diameter bound extend beyond the proved sizes. We count one parallel row move
or one parallel column move as half a shuffle, as in section 1.4 of
https://arxiv.org/abs/1701.02325. Consecutive moves in the same orientation
combine into one. Question 2 asks about sharpness without specifying a bound.
-/

namespace OMA.S_mo_271115

abbrev Cell (n : ℕ) := Fin n × Fin n

abbrev Shifts (n : ℕ) := Fin n → Fin n

/-- Each row shifts by its own offset, with addition modulo the side length. -/
def shiftRows {n : ℕ} (h : Shifts n) (p : Cell n) : Cell n :=
  (p.1, p.2 + h p.1)

/-- Each column shifts by its own offset. -/
def shiftColumns {n : ℕ} (v : Shifts n) (p : Cell n) : Cell n :=
  (p.1 + v p.2, p.2)

/-- After the vertical move and then the horizontal move, each column contains
exactly one of the marked cells. -/
def hasColumnTransversal (n : ℕ) : Prop :=
  ∀ S : Finset (Cell n), S.card = n →
    ∃ v h : Shifts n, ∀ j : Fin n,
      ∃! p : Cell n, p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j

/-- Every named color occurs in exactly n positions. -/
def balanced {n : ℕ} (A : Cell n → Fin n) : Prop :=
  ∀ c : Fin n, (Finset.univ.filter (fun p : Cell n => A p = c)).card = n

/-- The two alternatives encode a horizontal or a vertical move. -/
def advance {n : ℕ} (p : Cell n) : Sum (Shifts n) (Shifts n) → Cell n
  | .inl h => shiftRows h p
  | .inr v => shiftColumns v p

/-- A path of at most 2b half-shuffles transports each starting cell's color
to its final position. Either orientation can come first. -/
def diameterAtMost (n b : ℕ) : Prop :=
  ∀ A B : Cell n → Fin n, balanced A → balanced B →
    ∃ moves : List (Sum (Shifts n) (Shifts n)), moves.length ≤ 2 * b ∧
      ∀ p : Cell n, B (moves.foldl advance p) = A p

/-- The two assertions of Question 1 at each size outside 2 through 34 and 37. -/
theorem main : ∀ n : ℕ, 34 < n → n ≠ 37 →
    hasColumnTransversal n ∧ diameterAtMost n (if n % 2 = 0 then 6 * n - 3 else 6 * n + 3) := by
  sorry

end OMA.S_mo_271115
