import OMAStatements.S_mo_116074
import Mathlib
open OMA.S_mo_116074 Complex

theorem OMA.solution : type_of% @OMA.S_mo_116074.main := by
  intro n hn
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · intro t
    rw [rot, ← exp_nat_mul]
    congr 1
    field_simp
  · intro z w hw c
    have hd (a : ℂ) : deriv (fun t => rot n t * a) 0 = I / n * a := by
      have hh := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).div_const (n : ℂ)).cexp).mul_const a
      simpa [rot] using hh.deriv
    rw [hd, hd]
    have hh : (star z * z + star w * w : ℂ) = 1 := by
      change (starRingEnd ℂ) z * z + (starRingEnd ℂ) w * w = 1
      rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self]
      exact_mod_cast hw
    have he : hopf z w (I / n * z) (I / n * w) = I / n := by
      unfold hopf
      calc
        _ = (star z * z + star w * w) * (I / n) := by ring
        _ = _ := by rw [hh, one_mul]
    rw [he]
    constructor
    · intro hc
      field_simp [h] at hc
      exact_mod_cast hc
    · intro hc
      subst c
      field_simp [h] <;> norm_cast
