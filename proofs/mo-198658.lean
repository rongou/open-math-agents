import OMAStatements.S_mo_198658
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198658.main := by
  intro A _ _ _ a b h
  have key : ∀ n : ℕ, b * a ^ (n + 1) - a ^ (n + 1) * b = ((n : ℝ) + 1) • a ^ n := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have e : b * a ^ (n + 2) - a ^ (n + 2) * b =
          (b * a ^ (n + 1) - a ^ (n + 1) * b) * a + a ^ (n + 1) * (b * a - a * b) := by
        simp only [pow_succ, sub_mul, mul_sub, mul_assoc]; abel
      rw [e, ih, h, smul_mul_assoc, ← pow_succ, mul_one]
      push_cast
      rw [add_smul, add_smul, one_smul, add_smul, one_smul]
  have hne : ∀ n : ℕ, a ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have := key n
      rw [h0, mul_zero, zero_mul, sub_zero, eq_comm, smul_eq_zero] at this
      rcases this with h1 | h1
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · exact ih h1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have hpos : 0 < ‖a ^ n‖ := norm_pos_iff.2 (hne n)
  have h1 : ((n : ℝ) + 1) * ‖a ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by
    have := congrArg norm (key n)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this
    rw [← this]
    calc ‖b * a ^ (n + 1) - a ^ (n + 1) * b‖
        ≤ ‖b * a ^ (n + 1)‖ + ‖a ^ (n + 1) * b‖ := norm_sub_le _ _
      _ ≤ ‖b‖ * ‖a ^ (n + 1)‖ + ‖a ^ (n + 1)‖ * ‖b‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖b‖ * (‖a ^ n‖ * ‖a‖) + (‖a ^ n‖ * ‖a‖) * ‖b‖ := by
          have : ‖a ^ (n + 1)‖ ≤ ‖a ^ n‖ * ‖a‖ := by rw [pow_succ]; exact norm_mul_le _ _
          gcongr
      _ = 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by ring
  have := le_of_mul_le_mul_right h1 hpos
  linarith
