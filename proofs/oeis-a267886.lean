import OMAStatements.S_oeis_a267886

/-!
# A267886: the rows of Rule 235, read in base 2

An all-ON row has value one less than the next power of two by the finite geometric sum.
Earlier proofs by @caa1982, @Smarcastic, @dmae97 and @romechenko.
Shorter proof by @Abomination81, retaining the generating-function argument from @romechenko.
-/

namespace OMA.S_oeis_a267886

open PowerSeries

lemma eca_iff : ∀ l c r : Bool, eca 235 l c r = true ↔ ¬(¬r ∧ (l ∧ ¬c ∨ ¬l ∧ c)) := by decide

lemma state_iff (t : ℕ) (i : ℤ) : state (t + 3) i = true := by
  induction t generalizing i with
  | zero => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t ih => rw [state, ih, ih, ih]; rfl

lemma row_value (n : ℕ) : a (n + 3) + 1 = 2 ^ (2 * (n + 3) + 1) := by
  simp only [a, state_iff, ↓reduceIte]
  have h := Finset.sum_range_reflect (fun i : ℕ ↦ (2:ℕ)^i) (2*(n+3)+1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  simpa using geom_sum_mul_add (1 : ℕ) (2*(n+3)+1)

lemma a_step (n : ℕ) : a (n + 4) = 4 * a (n + 3) + 3 := by
  have h := row_value (n+1)
  rw [show 2*(n+1+3)+1 = 2*(n+3)+1+2 by omega, pow_add] at h
  linarith [row_value n]

end OMA.S_oeis_a267886

open OMA.S_oeis_a267886 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267886.main := by
  have P : ∀ n, 4 < n → (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h1 : a (m + 5) = 4 * a (m + 4) + 3 := a_step (m + 1)
    have h2 := a_step m
    show (a (m + 5) : ℤ) = 5 * a (m + 4) - 4 * a (m + 3)
    omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 - 4 * X)) =
      B - C 5 * B * X ^ 1 + C 4 * B * X ^ 2 := fun B => by simp only [map_ofNat]; ring
  rw [e, show (1 - X + 11 * X ^ 2 + 8 * X ^ 3 - 16 * X ^ 4 : ℤ⟦X⟧) =
    C 1 - X + C 11 * X ^ 2 + C 8 * X ^ 3 - C 16 * X ^ 4 by simp only [map_ofNat, map_one]]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X, coeff_mk]
  obtain h | h := lt_or_ge n 5
  · interval_cases n <;> decide +kernel
  · split_ifs <;> first | omega | linarith [P n (by omega)]

