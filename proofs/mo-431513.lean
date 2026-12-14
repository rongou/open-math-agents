import OMAStatements.S_mo_431513
import Mathlib

open OMA.S_mo_431513 in
theorem OMA.solution : type_of% @OMA.S_mo_431513.main := by
  intro y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : 1 < ‖x‖ := hx
    have hne : (1 : ℂ) - x * (starRingEnd ℂ) y ≠ 0 := by
      intro h0
      have : x * (starRingEnd ℂ) y = 1 := by linear_combination -h0
      have h2 := congrArg norm this
      rw [norm_mul, Complex.norm_conj, norm_one] at h2
      nlinarith
    have := (AnalyticAt.harmonicAt_log_norm (f := fun x => 1 - x * (starRingEnd ℂ) y)
      (z := x) (by fun_prop) hne).const_smul (c := -(1 / (2 * Real.pi)))
    convert this using 1
    funext z
    simp [h, smul_eq_mul]
  · intro x hx
    simp only [h]
    congr 2
    have hxx : x * (starRingEnd ℂ) x = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; simp
    have : (1 : ℂ) - x * (starRingEnd ℂ) y = x * (starRingEnd ℂ) (x - y) := by
      rw [map_sub]; linear_combination -hxx
    rw [this, norm_mul, Complex.norm_conj, hx, one_mul]
  · intro x _
    simp only [G, h]
    have e1 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    have e2 : ‖1 - x * (starRingEnd ℂ) y‖ = ‖1 - y * (starRingEnd ℂ) x‖ := by
      rw [← Complex.norm_conj]; simp [mul_comm]
    rw [e1, e2]
  · refine ⟨(1 / (2 * Real.pi)) * (Real.log 4 + Real.log (2 * (1 + ‖y‖))), 2 * ‖y‖, ?_⟩
    intro x hx
    have hy0 : 0 < ‖y‖ := by linarith
    have hx2 : 2 < ‖x‖ := by linarith
    set a := ‖1 - x * (starRingEnd ℂ) y‖ with ha
    set b := ‖x - y‖ with hb
    have hb1 : ‖x‖ / 2 ≤ b := by
      have := norm_sub_norm_le x y; rw [← hb] at this; linarith
    have hb2 : b ≤ 2 * ‖x‖ := by
      have := norm_sub_le x y; rw [← hb] at this; linarith
    have hxy : ‖x * (starRingEnd ℂ) y‖ = ‖x‖ * ‖y‖ := by rw [norm_mul, Complex.norm_conj]
    have ha1 : ‖x‖ * ‖y‖ - 1 ≤ a := by
      have := norm_sub_norm_le (x * (starRingEnd ℂ) y) 1
      rw [norm_sub_rev, hxy, norm_one] at this; linarith
    have ha2 : a ≤ 1 + ‖x‖ * ‖y‖ := by
      have := norm_sub_le (1 : ℂ) (x * (starRingEnd ℂ) y)
      rw [hxy, norm_one] at this; linarith
    have hxy1 : ‖x‖ ≤ ‖x‖ * ‖y‖ := by nlinarith
    have hapos : 0 < a := by nlinarith
    have hbpos : 0 < b := by linarith
    have hG : G x y = (1 / (2 * Real.pi)) * (Real.log a - Real.log b) := by
      simp only [G, h]; rw [← ha, ← hb]; ring
    rw [hG, abs_mul, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : Real.log a - Real.log b ≤ Real.log (2 * (1 + ‖y‖)) := by
      rw [← Real.log_div hapos.ne' hbpos.ne']
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hbpos]
      nlinarith
    have h2 : -Real.log 4 ≤ Real.log a - Real.log b := by
      rw [← Real.log_div hapos.ne' hbpos.ne', ← Real.log_inv]
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hbpos]
      nlinarith
    have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log (2 * (1 + ‖y‖)) := Real.log_nonneg (by nlinarith)
    rw [abs_le]; constructor <;> linarith
