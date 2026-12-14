import OMAStatements.S_oeis_a286062
import Mathlib

-- Shorter proof of oeis-a286062. Credit: @AssamTx
-- The word is the image of a block substitution on Fin 3 (blocks 00, 01, 1); the block counts
-- evolve linearly, which gives the order-3 recurrence for the lengths.

open OMA.S_oeis_a286062

namespace G286062

def L : Fin 3 → List Bool := ![ [false, false], [false, true], [true]]
def R : Fin 3 → List (Fin 3) := ![ [0, 2], [0, 2, 2], [1, 2]]

def B : ℕ → List (Fin 3)
  | 0 => [0]
  | n+1 => (B n).flatMap R

theorem hw (n : ℕ) : word n = (B n).flatMap L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word, ih, B]
    generalize B n = l
    induction l with
    | nil => rfl
    | cons b l ih => fin_cases b <;> simpa [L, R, rewrite] using ih

theorem hc (l : List (Fin 3)) :
    ((l.flatMap L).length : ℤ) = 2 * l.count 0 + 2 * l.count 1 + l.count 2 ∧
    ((l.flatMap R).count 0 : ℤ) = l.count 0 + l.count 1 ∧
    ((l.flatMap R).count 1 : ℤ) = l.count 2 ∧
    ((l.flatMap R).count 2 : ℤ) = l.count 0 + 2 * l.count 1 + l.count 2 := by
  induction l with
  | nil => simp
  | cons b l ih => fin_cases b <;> simp [L, R] at ih ⊢ <;> omega

end G286062

open G286062 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286062.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => decide +kernel
    | j+3 =>
      have := hc (B j); have := hc (B (j+1)); have := hc (B (j+2)); have := hc (B (j+3))
      simp only [hw, B] at *
      rw [reference, ← ih j (by omega), ← ih (j+1) (by omega), ← ih (j+2) (by omega)]
      simp only [B]
      linarith
