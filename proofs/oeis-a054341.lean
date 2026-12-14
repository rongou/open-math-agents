import OMAStatements.S_oeis_a054341
import Mathlib.Tactic
open PowerSeries OMA.S_oeis_a054341
theorem OMA.solution : type_of% @OMA.S_oeis_a054341.main := by
  have ce : doubleCatalan ^ 2 * X ^ 2 + 1 = doubleCatalan := by
    simpa [doubleCatalan] using congrArg (fun p : PowerSeries ℕ => expand 2 (by decide) (map (Nat.castRingHom ℚ) p)) catalanSeries_sq_mul_X_add_one
  have si : (2 - 5 * X) * series = 2 - X * doubleCatalan := by
    rw [series, ← mul_assoc, show (2 - 5 * X) * doubleCatalan = (2 - X * doubleCatalan) * (1 - 2 * X * doubleCatalan) by linear_combination -2 * ce, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  have df (n : ℕ) : 2 * a (n + 1) - 5 * a n = -coeff n doubleCatalan := by
    have h : C (2 : ℚ) * series - C (5 : ℚ) * (series * X) = C (2 : ℚ) - doubleCatalan * X := by
      simp only [map_ofNat]; linear_combination si
    simpa [a, coeff_C_mul, coeff_C, coeff_succ_mul_X] using congrArg (coeff (n + 1)) h
  have cr (k : ℕ) : ((k : ℚ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
    have h := Nat.succ_mul_centralBinom_succ k
    simp [← succ_mul_catalan_eq_centralBinom] at h
    qify at h
    nlinarith
  have rc (t : ℕ) : ((t : ℚ) + 4) * coeff (t + 2) doubleCatalan = 4 * ((t : ℚ) + 1) * coeff t doubleCatalan := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
    · rw [show 2 * k + 2 = 2 * (k + 1) by omega]
      simp only [doubleCatalan, coeff_expand_mul, coeff_map, catalanSeries_coeff, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * cr k
    · simp [doubleCatalan, coeff_expand, show ¬ 2 ∣ 2 * k + 1 by omega, show ¬ 2 ∣ 2 * k + 1 + 2 by omega]
  intro t
  linear_combination ((t : ℚ) + 4) * df (t + 2) - 4 * ((t : ℚ) + 1) * df t - rc t

