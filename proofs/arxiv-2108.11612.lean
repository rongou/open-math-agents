import OMAStatements.S_arxiv_2108_11612
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  let f := fun x : ℝ => x ^ q * Real.exp (-(1/2) * x ^ (2 : ℝ))
  have he : (fun x : ℝ => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-x^2 / 2) * |x| ^ q) = fun x => (Real.sqrt (2*Real.pi))⁻¹ * f |x| := by
    funext x
    simp only [f, Real.rpow_two, sq_abs]
    rw [show -(1/2 : ℝ) * x^2 = -x^2 / 2 by ring]
    ring
  rw [he, integral_const_mul, integral_comp_abs]
  dsimp only [f]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num)]
  have hs : Real.sqrt (Real.pi * 2) = Real.sqrt Real.pi * Real.sqrt 2 := by
    rw [Real.sqrt_mul Real.pi_pos.le]
  rw [show (2 * Real.pi : ℝ) = Real.pi * 2 by ring, hs]
  have hp : (1 / 2 : ℝ) ^ (-(q + 1) / 2) = 2 ^ ((q + 1) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity)]
    rw [show (1 / 2 : ℝ) ^ ((q + 1) / 2) = (2 ^ ((q + 1) / 2))⁻¹ by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]]
    simp
  rw [hp]
  have htwo : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [htwo]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  congr 1
  ring
