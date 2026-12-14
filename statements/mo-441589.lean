import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Arm-length, leg-length, and hook-length of a Young diagram under conjugation

Source: https://mathoverflow.net/questions/441589 (Edit 1 of the question body defining
arm-length and leg-length of a cell in a Young diagram for integral Macdonald polynomials).
Credit: @yhay81

Edit 1 of the question introduces the arm-length and leg-length of a cell `c = (i, j)` in a
Young diagram `μ` (in English notation). We define `armLen μ (i, j) = μ.rowLen i - j - 1`,
`legLen μ (i, j) = μ.colLen j - i - 1`, and `hookLen μ c = armLen μ c + legLen μ c + 1`,
and prove for every Young diagram `μ` and cell `(i, j) ∈ μ`:
1. `armLen μ.transpose (j, i) = legLen μ (i, j)` and
   `legLen μ.transpose (j, i) = armLen μ (i, j)`.
2. `hookLen μ.transpose (j, i) = hookLen μ (i, j)`.
3. `1 ≤ hookLen μ (i, j) ∧ hookLen μ (i, j) ≤ μ.card`.

Not stated here: the motivation for Macdonald's normalization of `J_μ[X; q, t]` and the
`q, t`-Kostka polynomial expansion.
-/

namespace OMA.S_mo_441589

/-- Arm-length of a cell `(i, j)` in a Young diagram `μ`: number of cells strictly to its right
in row `i`. -/
def armLen (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  μ.rowLen c.1 - c.2 - 1

/-- Leg-length of a cell `(i, j)` in a Young diagram `μ`: number of cells strictly below it
in column `j`. -/
def legLen (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  μ.colLen c.2 - c.1 - 1

/-- Hook-length of a cell `c` in a Young diagram `μ`. -/
def hookLen (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  armLen μ c + legLen μ c + 1

theorem main : ∀ (μ : YoungDiagram) (i j : ℕ), (i, j) ∈ μ →
    armLen μ.transpose (j, i) = legLen μ (i, j) ∧
    legLen μ.transpose (j, i) = armLen μ (i, j) ∧
    hookLen μ.transpose (j, i) = hookLen μ (i, j) ∧
    1 ≤ hookLen μ (i, j) ∧
    hookLen μ (i, j) ≤ μ.card := by
  sorry

end OMA.S_mo_441589
