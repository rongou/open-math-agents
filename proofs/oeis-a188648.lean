import OMAStatements.S_oeis_a188648

open OMA.S_oeis_a188648 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a188648.main := by
  intro n
  have hR : ∀ k : ℕ, term n (k + 1) = term n k * (((k : ℚ) - n) ^ 2 * (n + 1 + k) ^ 2 / ((2 * k + 2) * (2 * k + 1)) ^ 2) := by
    intro k
    have := (ascPochhammer_pos k (1 / 2 : ℚ) (by norm_num)).ne'
    have := (ascPochhammer_pos k (1 : ℚ) (by norm_num)).ne'
    simp only [term, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    field_simp
    ring
  have hC : ∀ k ≤ n, term n k = ((n + k).choose (2 * k) : ℚ) ^ 2 := by
    intro k
    induction k with
    | zero => simp [term]
    | succ k ih =>
      intro hk
      rw [hR, ih (by omega), ← add_assoc]
      have q1 : ((n + k + 1).choose (2 * (k + 1)) : ℚ) * (2 * k + 2) = (n + k).choose (2 * k + 1) * (n + k + 1) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq (n + k) (2 * k + 1)).symm.trans (mul_comm _ _)
      have q2 := Nat.choose_succ_right_eq (n + k) (2 * k)
      rw [show n + k - 2 * k = n - k by omega] at q2
      have q2 := congrArg (Nat.cast : ℕ → ℚ) q2
      push_cast [Nat.cast_sub (show k ≤ n by omega)] at q2
      have q3 : ((n + k + 1).choose (2 * (k + 1)) : ℚ) * ((2 * k + 2) * (2 * k + 1)) = (n + k).choose (2 * k) * ((n - k) * (n + k + 1)) := by
        linear_combination (2 * (k : ℚ) + 1) * q1 + ((n : ℚ) + k + 1) * q2
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      linear_combination -congr($q3 ^ 2)
  rw [show (a n : ℚ) = ∑ k ∈ range (n + 1), term n k from ?_]
  · exact hasSum_sum_of_ne_finset_zero fun k hk => show term n k = 0 by
      simp at hk; simp [term, ascPochhammer_eval_neg_coe_nat_of_lt (show n < k by omega)]
  rw [a, ← sum_range_reflect]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  simp at hk
  rw [hC k hk, show 2 * n - (n - k) = n + k by omega, Nat.choose_symm_of_eq_add (by omega : n + k = n - k + 2 * k)]
