import OMAStatements.S_mo_341788
import Mathlib
open OMA.S_mo_341788

theorem OMA.solution : type_of% @OMA.S_mo_341788.main := by
  constructor
  · intro k hk
    refine ⟨by simp [mode], by simp [mode, Real.sin_nat_mul_pi], ?_⟩
    intro x
    have h (y : ℝ) : HasDerivAt (fun z : ℝ => (k : ℝ)*z) (k : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (k : ℝ)
    have d : deriv (mode k) = fun y => Real.cos ((k : ℝ)*y) * k := by
      funext y
      exact (h y).sin.deriv
    rw [lap, d]
    rw [((h x).cos.mul_const (k : ℝ)).deriv]
    simp [mode, id_eq]; ring
  · intro s hs
    have hr : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
    have h := zeta_eq_tsum_one_div_nat_add_one_cpow hr
    rw [h]
    have hh := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hr)
    have he (n : ℕ) : (((n + 1 : ℂ)^2) ^ (-s)) = 1 / (n + 1 : ℂ)^(2*s) := by
      have e := Complex.cpow_mul_ofReal_nonneg (x := (n : ℝ)+1) (by positivity) (2 : ℝ) s
      norm_num at e
      rw [Complex.cpow_neg, one_div, e]
    simpa only [he, Nat.cast_add, Nat.cast_one] using hh.hasSum
