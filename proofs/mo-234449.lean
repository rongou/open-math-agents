import OMAStatements.S_mo_234449
import Mathlib

/-!
Evaluate every square root explicitly (all arguments are nonnegative for 0 < t < 1),
then each of the three equations is a direct field identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t h0 h1 v₁ v₂ v₃
  have ht : t ≠ 0 := h0.ne'
  have hs : 0 < 1 - t := by linarith
  have e1 : Real.sqrt v₁ = 1 / (2 * t) := Real.sqrt_sq (by positivity)
  have e2 : Real.sqrt v₂ = Real.sqrt ((1 - t) / t) := Real.sqrt_sq (Real.sqrt_nonneg _)
  have e3 : Real.sqrt v₃ = 2 * (1 - t) := Real.sqrt_sq (by linarith)
  have p := div_pos hs h0
  have a1 : Real.sqrt (t * t) = t := Real.sqrt_mul_self h0.le
  have a2 : Real.sqrt (t / t) = 1 := by simp [ht]
  have a3 : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (mul_pos hs h0).le,
      show (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) by
        linear_combination (1 - t) ^ 2 * mul_inv_cancel₀ ht,
      Real.sqrt_mul_self hs.le]
  have a4 : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t :=
    Real.mul_self_sqrt p.le
  have a5 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self hs.le
  have a6 : Real.sqrt ((1 - t) / (1 - t)) = 1 := by simp [hs.ne']
  rw [e1, e2, e3, a1, a2, a3, a4, a5, a6]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    linear_combination mul_inv_cancel₀ ht
  · rw [eq_div_iff (by linarith)]
    linear_combination (1 - t) * mul_inv_cancel₀ ht
  · rw [eq_div_iff (by linarith)]
    ring
