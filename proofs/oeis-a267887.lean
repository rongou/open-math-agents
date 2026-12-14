import OMAStatements.S_oeis_a267887

/-!
# A267887: the rows of Rule 237, read in base 10

From row 2 on, every cell is ON (and every cell outside the row is ON). Row `n + 1` is
therefore row `n` followed by two ON cells, so `a (n + 3) = 100 * a (n + 2) + 11`.
-/

namespace OMA.S_oeis_a267887

open Finset

lemma eca_iff : ∀ l c r : Bool, eca 237 l c r = true ↔ ¬((¬l = true ∧ ¬c = true ∧ r = true) ∨ (l = true ∧ ¬c = true ∧ ¬r = true)) := by
  decide

lemma state_iff (t : ℕ) (i : ℤ) : state (t + 2) i = true := by
  induction t generalizing i with
  | zero => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t ih => rw [state, ih, ih, ih]; rfl

lemma a_step (n : ℕ) : a (n + 3) = 100 * a (n + 2) + 11 := by
  simp only [a, show ∀ i, state (n + 3) i = true from state_iff (n + 1), state_iff n, ↓reduceIte]
  rw [show 2 * (n + 3) + 1 = 2 * (n + 2) + 1 + 1 + 1 from rfl, sum_range_succ,
    sum_range_succ, mul_sum, add_assoc,
    show 2 * (n + 3) - (2 * (n + 2) + 1) = 1 by omega,
    show 2 * (n + 3) - (2 * (n + 2) + 1 + 1) = 0 by omega]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp at hk
  rw [show 2 * (n + 3) - k = 2 * (n + 2) - k + 2 by omega, pow_add]
  ring

end OMA.S_oeis_a267887

open OMA.S_oeis_a267887 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267887.main := by
  have P : ∀ n, 3 < n → (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 : a (m + 4) = 100 * a (m + 3) + 11 := a_step (m + 1)
    have h2 := a_step m
    show (a (m + 4) : ℤ) = 101 * a (m + 3) - 100 * a (m + 2)
    omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 - 100 * X)) =
      B - C 101 * (B * X ^ 1) + C 100 * (B * X ^ 2) := fun B => by simp only [map_ofNat]; ring
  rw [e, show (1 - 91 * X + 10201 * X ^ 2 - 10100 * X ^ 3 : ℤ⟦X⟧) =
    1 - C 91 * X ^ 1 + C 10201 * X ^ 2 - C 10100 * X ^ 3 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
  obtain h | h := lt_or_ge n 4
  · interval_cases n <;> decide +kernel
  · split_ifs <;> first | omega | linarith [P n (by omega)]
