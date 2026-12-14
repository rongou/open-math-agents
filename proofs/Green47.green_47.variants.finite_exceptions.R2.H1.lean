import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R2
import Mathlib

open Filter in
-- Bridge: n^2 * (Nat.log 2 X)^200 <= C X gives n <= sqrt C * 2^100 * sqrt X / (log X)^100 for X >= 8.
theorem OMA.solution : OMA.R_Green47_green_47_variants_finite_exceptions_R2.H1 := by
  intro h A hA
  rcases h A hA with ⟨C, N₀, hC⟩ | hP
  · left
    apply Asymptotics.IsBigO.of_bound (Real.sqrt C * 2 ^ 100)
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 8] with X hX h8
    have hX8 : (8 : ℝ) ≤ X := by exact_mod_cast h8
    have hX0 : (0 : ℝ) < X := by linarith
    set L := Real.log (X : ℝ) with hLdef
    have hL2 : 2 ≤ L := by
      have h1 : Real.log 8 ≤ L := Real.log_le_log (by norm_num) hX8
      have h2 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have hlt : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
    have hl : L / 2 ≤ (Nat.log 2 X : ℝ) := by
      have h1 : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by exact_mod_cast hlt
      have h2 := Real.log_lt_log hX0 h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_two_lt_d9
      have h4 : (0 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by positivity
      have h5 : ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) h4
      push_cast at h2 h5
      linarith
    have hb : (L / 2) ^ 100 ≤ ((Nat.log 2 X : ℝ)) ^ 100 :=
      pow_le_pow_left₀ (by linarith) hl 100
    have hbpos : 0 < (L / 2) ^ 100 := by positivity
    set n : ℝ := ((A ∩ Set.Iic X).ncard : ℝ) with hn
    have hn0 : 0 ≤ n := by rw [hn]; positivity
    have hmain : n ^ 2 * ((Nat.log 2 X : ℝ)) ^ 200 ≤ C * X := by
      have := hC X hX
      rw [hn]; exact_mod_cast this
    have hsq : (n * (Nat.log 2 X : ℝ) ^ 100) ^ 2 ≤ C * X := by
      rw [mul_pow, ← pow_mul]; exact hmain
    have h1 : n * (Nat.log 2 X : ℝ) ^ 100 ≤ Real.sqrt (C * X) := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (by positivity)] at h1
    have h2 : n * (L / 2) ^ 100 ≤ Real.sqrt C * Real.sqrt X :=
      (mul_le_mul_of_nonneg_left hb hn0).trans h1
    rw [Real.norm_of_nonneg hn0, Real.norm_of_nonneg (by positivity)]
    have hLpos : 0 < L ^ 100 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hLpos]
    have e : (L / 2) ^ 100 = L ^ 100 / 2 ^ 100 := by rw [div_pow]
    rw [e] at h2
    have h3 : n * L ^ 100 = n * (L ^ 100 / 2 ^ 100) * 2 ^ 100 := by field_simp
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 100)]
  · exact Or.inr hP
