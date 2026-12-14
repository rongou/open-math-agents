import OMAReductions.R_oeis_a267360_R1


-- Step oeis-a267360.R1.H1: hypothesis H1 of reduction oeis-a267360.R1.
-- The body below is the merged root proof proofs/oeis-a267360.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a267360_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-! # OEIS A267360: rows of Rule 125 in base 2 -/

namespace OMA.S_oeis_a267360

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 125 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    r = false ∨ l = true ∧ c = false ∨ l = false ∧ c = true := by
  cases l <;> cases c <;> cases r <;> decide

lemma r1 (x : ℤ) : state 125 1 x = true ↔ x ≠ -1 := by
  simp only [state, step, bit_iff, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]; omega
lemma r2 (x : ℤ) : state 125 2 x = true ↔ -2 ≤ x ∧ x ≤ 0 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r1]; omega
lemma r3 (x : ℤ) : state 125 3 x = true ↔ x ≠ -3 ∧ x ≠ -1 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r2]; omega
lemma r4 (x : ℤ) : state 125 4 x = true ↔ -4 ≤ x ∧ x ≤ 0 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r3]; omega

lemma state_iff (m : ℕ) : ∀ x : ℤ, state 125 (m + 5) x = true ↔
    m % 2 = 0 ∧ x ≠ -((m : ℤ) + 5) ∧ ¬(-((m : ℤ) + 3) ≤ x ∧ x ≤ -((m : ℤ) + 1)) ∨
    m % 2 = 1 ∧ (-((m : ℤ) + 5) ≤ x ∧ x ≤ -((m : ℤ) + 1) ∨ x = -(m : ℤ) + 1) := by
  induction m with
  | zero =>
    intro x; show state 125 5 x = true ↔ _
    rw [state, step, bit_iff]; simp [Bool.eq_false_iff, r4]; omega
  | succ m ih =>
    intro x; show state 125 ((m + 5) + 1) x = true ↔ _
    rw [state, step, bit_iff]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      simp [Bool.eq_false_iff, ih, hm, show (m + 1) % 2 = 1 - m % 2 by omega] <;> omega

lemma a_step2 (m : ℕ) : a (m + 7) = 16 * a (m + 5) + (if m % 2 = 0 then 15 else 0) := by
  nth_rw 1 [a]; unfold rowValue
  rw [show 2 * (m + 7) + 1 = 4 + (2 * (m + 5) + 1) by omega, Finset.sum_range_add]
  have hbot : (∑ x ∈ Finset.range 4, (state 125 (m + 7) ((m + 7 : ℕ) - x)).toNat * 2 ^ x) =
      if m % 2 = 0 then 15 else 0 := by
    have hr : ∀ x < 4, state 125 (m + 7) ((m + 7 : ℕ) - (x : ℕ)) = decide (m % 2 = 0) := fun x hx =>
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), decide_eq_true_eq]; push_cast; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
  have htop : (∑ x ∈ Finset.range (2 * (m + 5) + 1),
      (state 125 (m + 7) ((m + 7 : ℕ) - ↑(4 + x))).toNat * 2 ^ (4 + x)) = 16 * a (m + 5) := by
    unfold a rowValue; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show state 125 (m + 7) ((m + 7 : ℕ) - ↑(4 + k)) = state 125 (m + 5) ((m + 5 : ℕ) - k) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), state_iff m]; push_cast; omega)]
    ring
  rw [hbot, htop]; omega

end OMA.S_oeis_a267360

open OMA.S_oeis_a267360 PowerSeries in
theorem OMA.root : type_of% @OMA.S_oeis_a267360.main := by
  have P : ∀ n, 8 < n → (a n : ℤ) = 17 * a (n - 2) - 16 * a (n - 4) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have s0 := a_step2 m; have s2 := a_step2 (m + 2)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 7 = m + 9 by ring, show m + 2 + 5 = m + 7 by ring] at s2
    show (a (m + 9) : ℤ) = 17 * a (m + 7) - 16 * a (m + 5)
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 <;> omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X)) =
      B - C 17 * (B * X ^ 2) + C 16 * (B * X ^ 4) :=
    fun B => by simp only [map_ofNat]; ring
  have key : A * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X)) =
      1 + 3 * X + 11 * X ^ 2 - 4 * X ^ 3 + 36 * X ^ 4 - 176 * X ^ 5 + 16 * X ^ 6 + 192 * X ^ 7 - 64 * X ^ 8 := by
    rw [e, show (1 + 3 * X + 11 * X ^ 2 - 4 * X ^ 3 + 36 * X ^ 4 - 176 * X ^ 5 + 16 * X ^ 6 + 192 * X ^ 7 - 64 * X ^ 8 : ℚ⟦X⟧) =
      1 + C 3 * X ^ 1 + C 11 * X ^ 2 - C 4 * X ^ 3 + C 36 * X ^ 4 - C 176 * X ^ 5 + C 16 * X ^ 6 + C 192 * X ^ 7 - C 64 * X ^ 8 by
      simp only [map_ofNat]; ring, A]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 8 n with h | h
    · have q : (a n : ℚ) = 17 * a (n - 2) - 16 * a (n - 4) := by exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have a5 : a 5 = 575 := by decide +kernel
      have a6 : a 6 = 8000 := by decide +kernel
      have a7 : a 7 = 9215 := by decide +kernel
      have a8 : a 8 = 128000 := by decide +kernel
      have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 3 := by decide
      have a2 : a 2 = 28 := by decide
      have a3 : a 3 = 47 := by decide
      have a4 : a 4 = 496 := by decide
      interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a267360_R1.H1 := OMA.root.1
