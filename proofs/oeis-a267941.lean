import OMAStatements.S_oeis_a267941
import Mathlib

open OMA.S_oeis_a267941 PowerSeries

theorem re (l c r : Bool) : Nat.testBit 253 (4 * l.toNat + 2 * c.toNat + r.toNat) = (l || c || !r) := by
  cases l <;> cases c <;> cases r <;> decide

theorem st (k : ℕ) (x : ℤ) : state 253 (k + 2) x := by
  induction k generalizing x with
  | zero =>
    show step 253 (step 253 (state 253 0)) x
    simp [step, re, state]
    omega
  | succ k ih =>
    show step 253 (state 253 (k + 2)) x
    simp [step, ih]; decide

theorem ae (k : ℕ) : (a (k + 2) : ℤ) + 1 = 2 ^ (2 * (k + 2) + 1) := by
  unfold a rowValue
  rw [funext (st k)]
  simpa using geom_sum_mul_add (1 : ℤ) (2 * (k + 2) + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a267941.main := by
  have r : ∀ m, (a (m + 4) : ℤ) = 5 * a (m + 3) - 4 * a (m + 2) := fun m => by
    linear_combination ae (m + 2) - 5 * ae (m + 1) + 4 * ae m
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using r m
  rw [eq_mul_inv_iff_mul_eq (by simp), show ∀ F : ℚ⟦X⟧, F * ((1 - X) * (1 - 4 * X)) = F - C 5 * (X ^ 1 * F) + C 4 * (X ^ 2 * F) from fun F => by simp only [map_ofNat]; ring,
    show (1 - 2 * X + 20 * X ^ 2 - 16 * X ^ 3 : ℚ⟦X⟧) = 1 - C 2 * X ^ 1 + C 20 * X ^ 2 - C 16 * X ^ 3 by simp only [map_ofNat]; ring]
  ext n
  simp only [A, map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow, coeff_one]
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [show a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 31 ∧ a 3 = 127 by decide] <;> norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have := r m
  simp
  qify at this
  linarith
