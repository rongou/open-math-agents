import OMAReductions.R_RamanujanTau_ramanujan_petersson_R2
-- Credit: @Oceanswave

/-!
From the integer bound `τ(p)^2 ≤ 4 * p^11`, casting to `ℝ` gives
`(τ(p) : ℝ)^2 ≤ (2 * p^(11 / 2))^2`, and taking nonnegative square roots via
`abs_le_of_sq_le_sq` yields `|τ(p)| ≤ 2 * p^(11 / 2)`.
-/

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R2.H1 := by
  intro h p hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hsq_int : (RamanujanTau.τ p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (11 : ℕ) := by
    have h' : ((RamanujanTau.τ p ^ 2 : ℤ) : ℝ) ≤ ((4 * (p : ℤ) ^ 11 : ℤ) : ℝ) :=
      Int.cast_le.mpr (h p hp)
    push_cast at h'
    exact h'
  have hrhs_sq : (2 * (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = 4 * (p : ℝ) ^ (11 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((11 : ℝ) / 2)) 2, ← Real.rpow_mul hp0,
      show ((11 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hrhs_nonneg : 0 ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hp0 _)
  rw [Int.cast_abs]
  exact abs_le_of_sq_le_sq (hsq_int.trans_eq hrhs_sq.symm) hrhs_nonneg
