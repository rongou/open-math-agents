import OMAStatements.S_oeis_a133722

namespace OMA.A133722Aux

open Polynomial OMA.S_oeis_a133722

private theorem c0 (l : ℕ) : A133713 l 0 = 1 := by
  unfold A133713
  simp

private theorem c1 (l : ℕ) : A133713 l 1 = l.choose 2 := by
  unfold A133713
  rw [show Finset.Icc 1 (1 + 1) = {1, 2} by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega]
  simp [Finset.prod_insert, Finset.sum_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    coeff_X_pow, coeff_one, coeff_X]

private theorem c2 (l : ℕ) : A133713 l 2 = (l.choose 2 + 1).choose 2 + l.choose 3 := by
  unfold A133713
  rw [show Finset.Icc 1 (2 + 1) = {1, 2, 3} by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega]
  simp [Finset.prod_insert, Finset.sum_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    coeff_X_pow, coeff_one, coeff_X, show ∀ x : ℕ, x + 2 - 1 = x + 1 from fun x => by omega]
  omega

private theorem a3 (q : ℕ) : a (3 * q + 3) = 1 := by
  unfold a T
  rw [show (3 * q + 3 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + 3) = 0 by omega]
  exact c0 _

private theorem a2 (q : ℕ) : a (3 * q + 2) = (q + 1).choose 2 := by
  unfold a T
  rw [show (3 * q + 2 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + 2) = 1 by omega]
  exact c1 _

private theorem a1 (q : ℕ) : a (3 * q + 1) = ((q + 1).choose 2 + 1).choose 2 + (q + 1).choose 3 := by
  unfold a T
  rw [show (3 * q + 1 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + 1) = 2 by omega]
  exact c2 _

private theorem ch3 (q : ℕ) : (((q + 1).choose 3 : ℕ) : ℚ) = ((q : ℚ) + 1) * q * (q - 1) / 6 := by
  induction q with
  | zero => simp [show Nat.choose 1 3 = 0 by decide]
  | succ q ih =>
    rw [show (q + 1 + 1).choose 3 = (q + 1).choose 2 + (q + 1).choose 3 from Nat.choose_succ_succ' (q + 1) 2]
    push_cast
    rw [ih, Nat.cast_choose_two]
    push_cast
    ring

private theorem a1Q (q : ℕ) : (a (3 * q + 1) : ℚ) =
    (((q : ℚ) + 1) * q / 2 + 1) * (((q : ℚ) + 1) * q / 2) / 2 + ((q : ℚ) + 1) * q * (q - 1) / 6 := by
  rw [a1]
  push_cast
  rw [Nat.cast_choose_two, ch3]
  push_cast
  rw [Nat.cast_choose_two]
  push_cast
  ring

private theorem a2Q (q : ℕ) : (a (3 * q + 2) : ℚ) = ((q : ℚ) + 1) * q / 2 := by
  rw [a2, Nat.cast_choose_two]
  push_cast
  ring

private theorem a3Q (q : ℕ) : (a (3 * q + 3) : ℚ) = 1 := by
  rw [a3]
  simp

private theorem hrec (p : ℕ) :
    (a (p + 16) : ℤ) =
      5 * a (p + 13) - 10 * a (p + 10) + 10 * a (p + 7) - 5 * a (p + 4) + a (p + 1) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ p = 3 * q + r :=
    ⟨p / 3, p % 3, Nat.mod_lt _ (by decide), by omega⟩
  have idx (k : ℕ) : 3 * q + r + (3 * k + 1) = 3 * (q + k) + (r + 1) := by omega
  rw [idx 5, idx 4, idx 3, idx 2, idx 1, idx 0]
  qify
  interval_cases r
  · simp only [Nat.reduceAdd, a1Q]
    push_cast
    ring
  · simp only [Nat.reduceAdd, a2Q]
    push_cast
    ring
  · simp only [Nat.reduceAdd, a3Q]
    norm_num

/-- The values of the sequence, by the closed forms (and 0 at index 0). -/
def b (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n % 3 = 0 then 1 else if n % 3 = 2 then (((n / 3 + 1).choose 2 : ℕ) : ℤ)
  else (((((n / 3 + 1).choose 2 + 1).choose 2 + (n / 3 + 1).choose 3 : ℕ)) : ℤ)

private theorem hab (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = b n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r + 1 :=
    ⟨(n - 1) / 3, (n - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [show 3 * q + 0 + 1 = 3 * q + 1 by ring, a1]
    unfold b
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (3 * q + 1) / 3 = q by omega]
  · rw [show 3 * q + 1 + 1 = 3 * q + 2 by ring, a2]
    unfold b
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (3 * q + 2) / 3 = q by omega]
  · rw [show 3 * q + 2 + 1 = 3 * q + 3 by ring, a3]
    unfold b
    rw [if_neg (by omega), if_pos (by omega)]
    simp

end OMA.A133722Aux

open PowerSeries OMA.S_oeis_a133722 OMA.A133722Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a133722.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub]
    exact hrec k
  · have hb (n : ℕ) : (if n = 0 then (0 : ℤ) else (a n : ℤ)) = b n := by
      split_ifs with hn
      · simp [hn, b]
      · exact hab n (by omega)
    simp only [hb]
    ext m
    rw [show ((1 - X) ^ 5 * (1 + X + X ^ 2) ^ 5 : ℤ⟦X⟧) =
          1 - X ^ 3 * C 5 + X ^ 6 * C 10 - X ^ 9 * C 10 + X ^ 12 * C 5 - X ^ 15 by
        simp only [map_ofNat]
        ring,
      show (X ^ 3 * (1 + X + X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 6 * X ^ 6 + X ^ 8 -
          4 * X ^ 9 + X ^ 12) : ℤ⟦X⟧) =
          X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 * C 4 + X ^ 7 * C 2 - X ^ 8 * C 2 +
            X ^ 9 * C 6 + X ^ 11 - X ^ 12 * C 4 + X ^ 15 by
        simp only [map_ofNat]
        ring]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases h : m < 16
    · interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 16 := ⟨m - 16, by omega⟩
      have he := hrec k
      simp (disch := omega) only [hab] at he
      simp (disch := omega) only [if_pos, if_neg,
        Nat.add_sub_assoc, Nat.reduceSub, zero_mul, add_zero, sub_zero]
      linarith only [he]
