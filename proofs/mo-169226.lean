import OMAStatements.S_mo_169226
import Mathlib.Tactic

open OMA.S_mo_169226

theorem OMA.solution : type_of% @OMA.S_mo_169226.main := by
  intro b x y z w
  constructor
  · intro h
    have hl : (content (|x|+1) y z w : ℤ) ∣ (Int.gcd (|x|+1) y : ℤ) := Int.gcd_dvd_left _ _
    have hr : (content (|x|+1) y z w : ℤ) ∣ (Int.gcd z w : ℤ) := Int.gcd_dvd_right _ _
    generalize hd : content (|x|+1) y z w = d at hl hr
    obtain ⟨m, hm⟩ := hl.trans (Int.gcd_dvd_left _ _)
    obtain ⟨n, rfl⟩ := hl.trans (Int.gcd_dvd_right _ _)
    obtain ⟨r, rfl⟩ := hr.trans (Int.gcd_dvd_left _ _)
    obtain ⟨s, rfl⟩ := hr.trans (Int.gcd_dvd_right _ _)
    rw [hm] at hd
    simp only [content, Int.gcd_mul_left, Int.natAbs_natCast, Nat.cast_mul] at hd
    have h0 : 0 < (d:ℤ) * m := by linarith [abs_nonneg x]
    have hm0 := pos_of_mul_pos_right h0 (by positivity)
    have hd0 := pos_of_mul_pos_left h0 hm0.le
    refine ⟨m, n, r, s, d, hm0, hd0, Nat.eq_of_mul_eq_mul_left (by exact_mod_cast hd0) (hd.trans (mul_one _).symm), ?_, by linarith, rfl, rfl, rfl⟩
    apply mul_left_cancel₀ hd0.ne'
    unfold quad at *
    rw [← sq_abs x, show |x| = d*m-1 by linarith] at h
    linear_combination h
  · rintro ⟨m, n, r, s, q, _, _, _, h, hx, rfl, rfl, rfl⟩
    unfold quad at h ⊢
    rw [← sq_abs x, hx]
    linear_combination q * h
