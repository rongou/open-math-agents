import OMAStatements.S_mo_185388
import Mathlib

namespace OMA.W214
open OMA.S_mo_185388

lemma hS (t : ℝ) : x1 t ^ 2 + y1 t ^ 2 = 5 + 4 * Real.cos t := by
  simp only [x1, y1, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (1 + 8 * Real.cos t + 16 * Real.cos t ^ 2) * Real.sin_sq_add_cos_sq t

lemma hD (t : ℝ) : x1 t * y2 t - x2 t * y1 t = 9 + 6 * Real.cos t := by
  simp only [x1, y1, x2, y2, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (1 + 12 * Real.cos t + 32 * Real.cos t ^ 2) * Real.sin_sq_add_cos_sq t

end OMA.W214

open OMA.S_mo_185388 in
theorem OMA.solution : type_of% @OMA.S_mo_185388.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, fun t => ?_⟩
  · have h2 := (hasDerivAt_id' t).const_mul 2
    have key := ((Real.hasDerivAt_cos t).add h2.cos).add_const 1
    exact key.congr_deriv (by simp only [x1]; ring)
  · have h2 := (hasDerivAt_id' t).const_mul 2
    have key := (Real.hasDerivAt_sin t).add h2.sin
    exact key.congr_deriv (by simp only [y1]; ring)
  · have h2 := (hasDerivAt_id' t).const_mul 2
    have key := (Real.hasDerivAt_sin t).neg.sub (h2.sin.const_mul 2)
    exact key.congr_deriv (by simp only [x2]; ring)
  · have h2 := (hasDerivAt_id' t).const_mul 2
    have key := (Real.hasDerivAt_cos t).add (h2.cos.const_mul 2)
    exact key.congr_deriv (by simp only [y2]; ring)
  · rw [OMA.W214.hS, OMA.W214.hD]
    have hc := Real.neg_one_le_cos t
    have hSpos : (0:ℝ) < 5 + 4 * Real.cos t := by linarith
    have hDpos : (0:ℝ) < 9 + 6 * Real.cos t := by linarith
    have hsq : 0 < Real.sqrt (5 + 4 * Real.cos t) := Real.sqrt_pos.mpr hSpos
    have hr : (5 + 4 * Real.cos t) ^ (3 / 2 : ℝ) =
        (5 + 4 * Real.cos t) * Real.sqrt (5 + 4 * Real.cos t) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hSpos, Real.rpow_one]
    rw [hr, abs_of_pos hDpos, div_eq_iff hDpos.ne']
    constructor
    · intro h
      have : (2 * (5 + 4 * Real.cos t) - (9 + 6 * Real.cos t)) * Real.sqrt (5 + 4 * Real.cos t) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    · intro h
      have : 2 * (5 + 4 * Real.cos t) = 9 + 6 * Real.cos t := by rw [h]; ring
      rw [← this]; ring


