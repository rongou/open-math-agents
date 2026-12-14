import OMAStatements.S_mo_237897
import Mathlib

open OMA.S_mo_237897

/-- Counterexample: `a = 0`, `b = σ = α = 1`, `v₀ = 0`, `w = 0`, and `v t = -log (1 + |t|)`,
which solves `v' = -e^v`. At `t = 1` the left side is `1/4`, the formula gives `1/√2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237897.main) := by
  intro h
  have hv : Continuous fun t : ℝ => -Real.log (1 + |t|) :=
    ((continuous_const.add continuous_abs).log fun t => (by positivity : (0:ℝ) < 1 + |t|).ne').neg
  have key := h 0 1 1 1 0 one_pos one_pos one_pos (fun _ => 0) (fun t => -Real.log (1 + |t|))
    continuous_const rfl hv (fun t ht => by
      have e : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          (0 - 1 * Real.exp (1 * -Real.log (1 + |s|))) = -(s + 1)⁻¹ := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        rw [abs_of_nonneg hs.1, one_mul, one_mul, Real.exp_neg,
          Real.exp_log (by linarith [hs.1]), add_comm, zero_sub]
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
        integral_inv_of_pos (by norm_num) (by linarith), abs_of_nonneg ht]
      simp [add_comm]) 1 zero_le_one
  have h1 : Real.exp (2 * -Real.log (1 + |(1 : ℝ)|)) = 1 / 4 := by
    rw [abs_one, mul_neg, Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  rw [h1] at key
  simp only [mul_zero, Real.exp_zero, zero_mul, add_zero, one_mul, Real.one_rpow,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at key
  have h2 : (1 + 1 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [h2] at key
  have hs : Real.sqrt 2 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 2 := by positivity
  rw [eq_div_iff hp.ne'] at key
  linarith
