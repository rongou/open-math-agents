import OMAStatements.S_oeis_a228040
import Mathlib

/-!
Reduction oeis-a228040.R2 of A228040: Decimal expansion of sum of reciprocals, row 2 of Wythoff array, W = A035513.
Credit: @hafidh561

Split off the two rows whose reciprocal sums are already settled in the literature, leaving the
conjecture for rows n >= 3.

* `H1`: the sum for row 1. Row 1 is `1, 2, 3, 5, 8, ...`, i.e. `w 1 k = F (k + 2)`, so the sum is
  `sum_{j >= 2} 1 / F j = c - 1` with `c` the constant of A079586; its irrationality is the
  Andre-Jeannin theorem (1989) on sums of reciprocals of Fibonacci numbers, and is stated as known
  in the A228040 comments.
* `H2`: the sum for row 2. Row 2 is `4, 7, 11, 18, 29, ...`, i.e. `w 2 k = L (k + 3)` (the Lucas
  numbers from `L 3 = 4`), so the sum is `sum_{j >= 3} 1 / L j`. Andre-Jeannin (1989) also proves
  the irrationality of `sum_{j >= 1} 1 / L j`, and subtracting the rational terms `1/2 + 1/1 + 1/3`
  keeps it irrational.
* `H3`: the remaining rows, n >= 3. This is strictly weaker than the target: it omits two rows.

Both `H1` and `H2` are standard named theorems absent from Mathlib. `main` is complete.
-/

namespace OMA.R_oeis_a228040_R2

open OMA.S_oeis_a228040

/-- Row 1 (the Fibonacci tail): the sum of reciprocals of the Fibonacci numbers from `F 2 = 1` on,
irrational by Andre-Jeannin 1989. -/
def H1 : Prop := Irrational (∑' k : ℕ, (1 : ℝ) / (w 1 k : ℝ))

/-- Row 2 (the Lucas tail): irrational by Andre-Jeannin 1989 for the Lucas numbers. -/
def H2 : Prop := Irrational (∑' k : ℕ, (1 : ℝ) / (w 2 k : ℝ))

/-- The conjecture for every row `n >= 3`. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → Irrational (∑' k : ℕ, (1 : ℝ) / (w n k : ℝ))


/-- Row 1 is the Fibonacci tail: `w 1 k = F (k + 2)`, so `H1` is the statement that
`∑_{j ≥ 2} 1 / F j` is irrational. -/
lemma w_one (k : ℕ) : w 1 k = Nat.fib (k + 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      have h5 : Nat.sqrt 5 = 2 := (Nat.eq_sqrt.mpr (by norm_num)).symm
      have hg : g 1 = 1 := by norm_num [g, h5]
      norm_num [w, hg, Nat.fib]
    | 1 =>
      have h5 : Nat.sqrt 5 = 2 := (Nat.eq_sqrt.mpr (by norm_num)).symm
      have hg : g 1 = 1 := by norm_num [g, h5]
      norm_num [w, hg, Nat.fib]
    | j + 2 =>
      have ih1 := ih j (by omega)
      have ih2 := ih (j + 1) (by omega)
      calc w 1 (j + 2) = w 1 j + w 1 (j + 1) := by rw [w]
        _ = Nat.fib (j + 2) + Nat.fib (j + 1 + 2) := by rw [ih1, ih2]
        _ = Nat.fib (j + 2 + 2) := by
              rw [Nat.fib_add_two (n := j + 2)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228040.main := by
  intro h1 h2 h3 n hn
  rcases lt_or_ge n 3 with h | h
  · interval_cases n
    · exact h1
    · exact h2
  · exact h3 n h

end OMA.R_oeis_a228040_R2
