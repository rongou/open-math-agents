-- oeis-a228797.R1.H1: (1-x-3x^2-x^3) A(x) = 2x, from the order-3 recurrence of the column-state totals.
import OMAReductions.R_oeis_a228797_R1
import Mathlib

open OMA.S_oeis_a228797

namespace OMA.P_a228797

theorem rec3 (n : ℕ) : a (n + 3) = a (n + 2) + 3 * a (n + 1) + a n := by
  rcases n with _ | n
  · decide
  · simp only [a, state, extend, Columns.total]
    ring

theorem pc (n : ℕ) : productCoeff n = (if n = 1 then 2 else 0) := by
  rcases n with _ | _ | _ | n
  · decide
  · decide
  · decide
  · rw [if_neg (by omega)]
    simp only [productCoeff]
    rw [rec3]; ring

end OMA.P_a228797

theorem OMA.solution : OMA.R_oeis_a228797_R1.H1 := OMA.P_a228797.pc
