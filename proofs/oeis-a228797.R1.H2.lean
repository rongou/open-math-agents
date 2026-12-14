-- oeis-a228797.R1.H2: closed form by strong induction from the recurrence a(n+3) = a(n+2) + 3a(n+1) + a(n);
-- 1 +- sqrt 2 and -1 are the roots of x^3 - x^2 - 3x - 1.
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

theorem OMA.solution : OMA.R_oeis_a228797_R1.H2 := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ n : ℕ, (a (n + 1) : ℝ) = closedForm (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | n
      · have : a 1 = 2 := by decide
        rw [this, closedForm]; push_cast; ring
      · have : a 2 = 2 := by decide
        rw [this, closedForm]; push_cast; linear_combination (-1 : ℝ) * hr
      · have : a 3 = 8 := by decide
        rw [this, closedForm]; push_cast; linear_combination (-3 : ℝ) * hr
      · have e := OMA.P_a228797.rec3 (n + 1)
        have i0 := ih n (by omega)
        have i1 := ih (n + 1) (by omega)
        have i2 := ih (n + 2) (by omega)
        rw [show n + 3 + 1 = n + 1 + 3 by ring, e]
        push_cast
        rw [i0, i1, i2]
        simp only [closedForm]
        have hc : ((1 + Real.sqrt 2) ^ (n + 1) * (Real.sqrt 2 + 2) + (1 - Real.sqrt 2) ^ (n + 1) * (2 - Real.sqrt 2)) / 2 * (Real.sqrt 2 ^ 2 - 2) = 0 := by rw [hr]; ring
        linear_combination (-1 : ℝ) * hc
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact key m
