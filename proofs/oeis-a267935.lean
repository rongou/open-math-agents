import OMAStatements.S_oeis_a267935

/-!
# A267935: the rows of Rule 249, read in base 2

From row 3 on, every cell is ON (and every cell outside the row is ON). Row `n + 1` is
therefore row `n` followed by two ON cells, so `a (n + 4) = 4 * a (n + 3) + 3`.
-/

namespace OMA.S_oeis_a267935

open PowerSeries Finset

lemma eca_iff : ∀ l c r : Bool, eca 249 l c r = true ↔ ¬(¬l ∧ (c ∧ ¬r ∨ ¬c ∧ r)) := by decide

lemma state_iff (t : ℕ) (i : ℤ) : state (t + 3) i = true := by
  induction t generalizing i with
  | zero => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t ih => rw [state, ih, ih, ih]; rfl

lemma a_step (n : ℕ) : a (n + 4) = 4 * a (n + 3) + 3 := by
  simp only [a, show ∀ i, state (n + 4) i = true from state_iff (n + 1), state_iff n, ↓reduceIte]
  rw [show 2 * (n + 4) + 1 = 2 * (n + 3) + 1 + 1 + 1 from rfl, sum_range_succ,
    sum_range_succ, mul_sum, add_assoc,
    show 2 * (n + 4) - (2 * (n + 3) + 1) = 1 by omega,
    show 2 * (n + 4) - (2 * (n + 3) + 1 + 1) = 0 by omega]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show 2 * (n + 4) - k = 2 * (n + 3) - k + 2 by omega, pow_add]
  ring

end OMA.S_oeis_a267935

open OMA.S_oeis_a267935 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267935.main := by
  have P : ∀ n, 4 < n → (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h1 : a (m + 5) = 4 * a (m + 4) + 3 := a_step (m + 1)
    have h2 := a_step m
    show (a (m + 5) : ℤ) = 5 * a (m + 4) - 4 * a (m + 3)
    omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 - 4 * X)) =
      B - C 5 * B * X ^ 1 + C 4 * B * X ^ 2 := fun B => by simp only [map_ofNat]; ring
  rw [e, show (1 - 4 * X + 26 * X ^ 2 - 4 * X ^ 3 - 16 * X ^ 4 : ℤ⟦X⟧) =
    1 - C 4 * X ^ 1 + C 26 * X ^ 2 - C 4 * X ^ 3 - C 16 * X ^ 4 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
  obtain h | h := lt_or_ge n 5
  · interval_cases n <;> decide +kernel
  · split_ifs <;> first | omega | linarith [P n (by omega)]

