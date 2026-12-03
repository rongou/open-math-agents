import Mathlib

/-!
# A257331: the "5" arm of a coprime spiral; every integer > 1 occurs in one of the four arms

Source: https://oeis.org/A257331 (N. J. A. Sloane)
Arms: OEIS A257329, A257330, A257331, A257332 (the four arms of the same spiral)
Credit: @ColeBallard

Place 2, 3, 5, 7 clockwise around a grid point (the four cells around the center of a
unit square). This divides the grid into four spiral arms. Each arm takes steps in directions
rotated from east, south, west, north, in successive runs of lengths 1, 3, 5, 7, and so on, and the
arms are extended one cell at a time in rotation, first the 2 arm, then 3, 5, 7, then again
2, and so on. Each new cell receives the least integer greater than 1 not used before that is coprime
to every previously filled cell among its eight neighbors (cells sharing an edge or a corner); so in the finished grid every cell is coprime to all
its neighbors and all entries are distinct.

Here `a n` is the entry of the `n`-th filled cell, so arm `r` (`r = 0, 1, 2, 3` for 2, 3, 5, 7) is
`k ↦ a (4 * k + r)`, and A257331(k + 1) = `a (4 * k + 2)` (offset 1). Simulating this definition reproduces the
first 10000 terms of each of the four OEIS b-files A257329, A257330, A257331, A257332.

Conjecture (stated in the entry): every number > 1 appears in one of the four arms.
The cell positions follow the convention of OEIS A257338 (statements/oeis-a257338.lean).
-/

namespace OMA.S_oeis_a257331

/-- The arm starting at 2 turns after each odd-length run. -/
def basePosition : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 =>
    let (x, y) := basePosition k
    match Nat.sqrt k % 4 with
    | 0 => (x + 1, y)
    | 1 => (x, y - 1)
    | 2 => (x - 1, y)
    | _ => (x, y + 1)

/-- Rotate the base arm about the point halfway between the four starting cells. -/
def position (n : ℕ) : ℤ × ℤ :=
  let (x, y) := basePosition (n / 4)
  match n % 4 with
  | 0 => (x, y)
  | 1 => (y, -x - 1)
  | 2 => (-x - 1, -y - 1)
  | _ => (-y - 1, x)

/-- Grid neighbors: the eight cells around a cell (king moves). -/
def Adjacent (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ (u.1 - v.1).natAbs ≤ 1 ∧ (u.2 - v.2).natAbs ≤ 1

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  1 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

/-- A257331(k + 1) = `a (4 * k + 2)` is the "5" arm; the conjecture is that every integer greater
than 1 occurs in one of the four arms, i.e. is some `a n`. -/
theorem main :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 1 < v → ∃ n : ℕ, a n = v := by
  sorry

end OMA.S_oeis_a257331
