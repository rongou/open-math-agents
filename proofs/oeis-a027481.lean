import OMAStatements.S_oeis_a027481

-- Original Lean proof by @agchua.

open OMA.S_oeis_a027481 PowerSeries
open scoped BigOperators PowerSeries

private lemma near1 (n : ℕ) : (Nat.stirlingFirst (n + 1) n : ℚ) = ((n : ℚ) + 1) * n / 2 := by
  rw [Nat.stirlingFirst_succ_self_left, Nat.cast_choose_two, Nat.cast_add_one]
  ring

private lemma near2 (n : ℕ) : (Nat.stirlingFirst (n + 2) n : ℚ) =
    ((n : ℚ) + 2) * (n + 1) * n * (3 * n + 5) / 24 := by
  induction n with
  | zero => norm_num [Nat.stirlingFirst]
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ]
    push_cast
    rw [near1, ih]
    push_cast
    ring

private def P (x : ℚ) : ℚ :=
  (x + 3) * (x + 2) * (x + 1) * (3 * x + 8) / 24 * (1 + (x + 3) * (x + 2)) +
    (x + 3) * (x + 2) / 2 * ((x + 2) * (x + 1) / 2) * (x + 3)

private lemma closed (m : ℕ) : a (m + 3) = P m := by
  have hz : ∑ k ∈ Finset.Icc 1 m, A (m + 3) k * A k (m + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have := (Finset.mem_Icc.mp hk).2
    simp [A, Nat.stirlingFirst_eq_zero_of_lt (show k < m + 1 by omega)]
  have fac (k : ℕ) : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ k
  have hF : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  unfold a T
  rw [show m + 3 - 2 = m + 1 by omega, Finset.sum_Icc_succ_top (Nat.succ_pos (m + 2)),
    Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), Finset.sum_Icc_succ_top (Nat.succ_pos m), hz]
  unfold A
  rw [near1 (m + 1), near1 (m + 2), near2 (m + 1), fac (m + 2), fac (m + 1), fac m]
  simp only [P, Nat.stirlingFirst_self, Nat.cast_one, zero_add]
  push_cast
  field_simp
  ring

private noncomputable def B : ℚ⟦X⟧ := mk fun n => ((6 + n).choose 6 : ℚ)

private lemma gf : mk (fun n : ℕ => P n) * (1 - X) ^ 7 = 23 + 54 * X + 13 * X ^ 2 := by
  have h : mk (fun n : ℕ => P n) = (C 23 + C 54 * X ^ 1 + C 13 * X ^ 2) * B := by
    ext n
    simp only [B, add_mul, mul_assoc, coeff_mk, map_add, coeff_C_mul, coeff_X_pow_mul']
    rcases n with _ | _ | n
    · norm_num [P, Nat.choose]
    · norm_num [P, Nat.choose]
    · simp (disch := omega) only [if_pos,
        show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega]
      norm_num [P, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval,
        descPochhammer_zero, Nat.factorial, Nat.cast_add]
      ring
  rw [h, mul_assoc, show B * (1 - X)^7 = 1 from mk_add_choose_mul_one_sub_pow_eq_one ℚ 6,
    mul_one, pow_one]
  simp only [map_ofNat]

theorem OMA.solution : type_of% @OMA.S_oeis_a027481.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have shift (j : ℕ) (hj : j ≤ 7) : a (m + 10 - j) = P (m + (7 - j) : ℕ) := by
      rw [show m + 10 - j = (m + (7 - j)) + 3 by omega, closed]
    change a ((m + 7) + 3) = _
    rw [closed]
    simp (disch := omega) only [shift, Nat.reduceSub]
    unfold P
    push_cast
    ring
  · have e : mk (fun n => a (n + 3)) = mk (fun n : ℕ => P n) := congrArg mk (funext closed)
    rw [e]
    linear_combination -X ^ 3 * gf
