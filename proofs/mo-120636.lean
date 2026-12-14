import OMAStatements.S_mo_120636

open Polynomial Finset
open scoped BigOperators Polynomial

noncomputable def P (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (f j) * bernsteinPolynomial ℝ n j

theorem OMA.solution : type_of% @OMA.S_mo_120636.main := by
  refine ⟨fun f n p => ?_, fun x => max 1 (x + 1), 1,
    fun x => zero_lt_one.trans_le (le_max_left _ _),
    (convexOn_const 1 convex_univ).sup ((convexOn_id convex_univ).add_const 1),
    fun p _ => by norm_num [sum_range_succ, bernsteinPolynomial]; ring⟩
  have hd : (P n f).derivative = (n : ℝ[X]) * P (n - 1) (fun j => f (j + 1) - f j) := by
    cases n with
    | zero => simp [P, bernsteinPolynomial]
    | succ n =>
      let B := bernsteinPolynomial ℝ n
      let c := ((n + 1 : ℕ) : ℝ[X])
      have sh : (∑ j ∈ range (n + 1), C (f (j + 1)) * B (j + 1)) + C (f 0) * B 0 =
          ∑ j ∈ range (n + 1), C (f j) * B j := by
        rw [← sum_range_succ' (fun j => C (f j) * B j) (n + 1),
          sum_range_succ (fun j => C (f j) * B j) (n + 1),
          show B (n + 1) = 0 from bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n), mul_zero, add_zero]
      have sp (j : ℕ) : C (f (j + 1)) * (c * (B j - B (j + 1))) =
          c * (C (f (j + 1)) * B j) - c * (C (f (j + 1)) * B (j + 1)) := by ring
      calc (P (n + 1) f).derivative
          = (∑ j ∈ range (n + 1), C (f (j + 1)) * (c * (B j - B (j + 1)))) + C (f 0) * (-c * B 0) := by
            unfold P
            rw [derivative_sum, sum_range_succ' fun j => derivative (C (f j) * bernsteinPolynomial ℝ (n + 1) j)]
            simp only [derivative_C_mul, bernsteinPolynomial.derivative_succ, bernsteinPolynomial.derivative_zero]
            rfl
        _ = c * ((∑ j ∈ range (n + 1), C (f (j + 1)) * B j) -
              ((∑ j ∈ range (n + 1), C (f (j + 1)) * B (j + 1)) + C (f 0) * B 0)) := by
            simp only [sp, sum_sub_distrib, ← mul_sum]; ring
        _ = _ := by
            rw [sh, ← sum_sub_distrib, Nat.succ_sub_one]; unfold P
            exact congrArg (c * ·) (sum_congr rfl fun j _ => by rw [map_sub, sub_mul])
  have h := (P n f).hasDerivAt p
  rw [hd] at h
  simpa only [P, eval_mul, eval_natCast, eval_C, eval_finsetSum] using h

