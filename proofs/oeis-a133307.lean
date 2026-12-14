import OMAStatements.S_oeis_a133307

/- Use the factorization (X + 7)(X + 6) to extract the binomial coefficients. -/
namespace OMA.S_oeis_a133307

open Polynomial Finset

private noncomputable def q : ℚ[X] := C 42 + C 13 * X + X ^ 2

private noncomputable def diagonal (k : ℕ) : ℚ := (q ^ (k + 1)).coeff k

private lemma encode (k : ℕ) : diagonal k = 6 * ((k : ℚ) + 1) * a (k + 1) := by
  have factor : q = (X + C 7) * (X + C 6) := by
    norm_num [q, C_ofNat]
    ring
  calc
    diagonal k =
        6 * ∑ i ∈ range (k + 1),
          ((k + 1).choose i : ℚ) * ((k + 1).choose (i + 1) : ℚ) *
            6 ^ i * 7 ^ (k + 1 - i) := by
      rw [diagonal, factor, mul_pow, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [coeff_X_add_C_pow, coeff_X_add_C_pow, show k + 1 - (k - i) = i + 1 by omega,
        Nat.choose_symm_of_eq_add (show k + 1 = (k - i) + (i + 1) by omega),
        pow_succ (6 : ℚ) i]
      ring
    _ = _ := by
      rw [a, if_neg (Nat.succ_ne_zero k), Nat.cast_add, Nat.cast_one]
      field_simp

private lemma recurrence (k : ℕ) :
    (((k : ℚ) + 3) ^ 2 - 1) * diagonal (k + 2) -
      ((k : ℚ) + 3) * (2 * (k : ℚ) + 5) * 13 * diagonal (k + 1) +
      ((k : ℚ) + 3) * ((k : ℚ) + 2) * diagonal k = 0 := by
  let p : ℚ[X] := -C (((k : ℚ) + 4) * 42) - C 13 * X + C ((k : ℚ) + 2) * X ^ 2
  have identity :
      C (((k : ℚ) + 3) ^ 2 - 1) * q ^ (k + 3) -
        C (((k : ℚ) + 3) * (2 * (k : ℚ) + 5) * 13) * (q ^ (k + 2) * X) +
        C (((k : ℚ) + 3) * ((k : ℚ) + 2)) * (q ^ (k + 1) * X ^ 2) =
      (q ^ (k + 2) * p).derivative * X - C ((k : ℚ) + 2) * (q ^ (k + 2) * p) := by
    have dq : q.derivative = C 13 + 2 * X := by simp [q, C_ofNat, derivative_pow]
    have dp : p.derivative = -C 13 + 2 * C ((k : ℚ) + 2) * X := by
      simp [p, C_ofNat, derivative_pow, derivative_mul]
      ring
    rw [derivative_mul, derivative_pow_succ q (k + 1), dq, dp,
      show q ^ (k + 3) = q ^ (k + 1) * q ^ 2 by rw [← pow_add],
      show q ^ (k + 2) = q ^ (k + 1) * q by rw [pow_succ]]
    generalize q ^ (k + 1) = R
    simp only [q, p, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_one]
    ring
  have h := congrArg (fun r : ℚ[X] => r.coeff (k + 2)) identity
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_mul_X_pow,
    coeff_derivative, Nat.cast_add, Nat.cast_one] at h
  unfold diagonal
  linear_combination h

end OMA.S_oeis_a133307

open OMA.S_oeis_a133307 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133307.main := by
  intro n hn
  match n with
  | 0 | 1 => omega
  | 2 => norm_num [a, Finset.sum_range_succ, Nat.choose]
  | k + 3 =>
    have h := recurrence k
    rw [encode, encode, encode] at h
    change (((k + 3 : ℕ) : ℚ) + 1) * a (k + 3) +
      13 * (-2 * ((k + 3 : ℕ) : ℚ) + 1) * a (k + 2) +
      (((k + 3 : ℕ) : ℚ) - 2) * a (k + 1) = 0
    push_cast at h ⊢
    apply mul_left_cancel₀ (show 6 * ((k : ℚ) + 2) * ((k : ℚ) + 3) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination h
