import OMAStatements.S_oeis_a110199
import Mathlib.Tactic

-- Odd indices have no increment. At an even index the two increments are
-- consecutive Catalan numbers, so only the central binomial recurrence is needed.
open OMA.S_oeis_a110199 in
theorem OMA.solution : type_of% @OMA.S_oeis_a110199.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+3 ∨ n = 2*k+4 := ⟨(n-3)/2, by omega⟩
  all_goals simp [a, show ∀ c, (2*k+c)/2 = k+c/2 by omega, Finset.sum_range_succ, add_assoc]
  · ring
  · have h := Nat.succ_mul_centralBinom_succ (k+1)
    simp only [← succ_mul_catalan_eq_centralBinom] at h
    zify at h
    apply mul_left_cancel₀ (by positivity : (k:ℤ)+2 ≠ 0)
    linear_combination -2*h
