import OMAStatements.S_mo_108131
import Mathlib
open OMA.S_mo_108131
theorem ci {R : Type*} [CommRing R] (t : Rˣ) (n : ℤ) :
    (1 - ↑t) * fibreChi t n = 1 - ↑(t^(n+1)) := by
  cases n with
  | ofNat n =>
    simp only [fibreChi, Int.ofNat_eq_natCast, ← Int.natCast_succ, zpow_natCast, Units.val_pow_eq_pow_val]
    have h := geom_sum_mul (t:R) n.succ
    linear_combination -h
  | negSucc n =>
    induction n with
    | zero => simp [fibreChi]
    | succ n ih =>
      have he : (Int.negSucc (n+1) + 1) = (Int.negSucc n + 1) - 1 := by omega
      rw [he, zpow_sub, zpow_one]
      simp only [fibreChi, Finset.sum_range_succ] at ih ⊢
      have hh : Int.negSucc n + 1 = -n := by omega
      rw [hh, zpow_neg, zpow_natCast] at ih ⊢
      simp only [← inv_pow, Units.val_pow_eq_pow_val, Units.val_mul] at ih ⊢
      simp only [pow_succ] at ih ⊢
      linear_combination ih + ((↑t⁻¹ : R)^n) * t.mul_inv

theorem OMA.solution : type_of% @OMA.S_mo_108131.main := by
  intro R _ t L q n
  dsimp only
  have h := ci t n
  have k := ci t (n-2)
  rw [zpow_add_one] at h
  rw [show n-2+1 = n-1 by omega, zpow_sub, zpow_one] at k
  simp only [Units.val_mul] at h k
  linear_combination L * (↑t⁻¹ : R) * h - q * L * k + (L * fibreChi t n - q * L * fibreChi t (n-2) - L * ↑(t^n)) * t.mul_inv

