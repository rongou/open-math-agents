import OMAStatements.S_mo_503383
import Mathlib

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  have hE : ∀ (Z : A) (t : ℝ), HasDerivAt (fun u : ℝ => exp (u • Z)) (exp (t • Z) * Z) t :=
    fun Z t => hasDerivAt_exp_smul_const Z t
  have hf : (fun t : ℝ => exp (t • X) * exp (t • Y) * exp ((-t) • X) * exp ((-t) • Y)) =
      (fun t : ℝ => exp (t • X) * exp (t • Y) * exp (t • (-X)) * exp (t • (-Y))) := by
    funext t; simp only [neg_smul, smul_neg]
  rw [hf]
  have h1 : deriv (fun t : ℝ => exp (t • X) * exp (t • Y) * exp (t • (-X)) * exp (t • (-Y))) =
      fun t : ℝ => (((exp (t • X) * X) * exp (t • Y) + exp (t • X) * (exp (t • Y) * Y))
        * exp (t • (-X)) + (exp (t • X) * exp (t • Y)) * (exp (t • (-X)) * (-X)))
        * exp (t • (-Y)) + (exp (t • X) * exp (t • Y) * exp (t • (-X))) * (exp (t • (-Y)) * (-Y)) := by
    funext t
    exact ((((hE X t).fun_mul (hE Y t)).fun_mul (hE (-X) t)).fun_mul (hE (-Y) t)).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1]
  have a := hE X 0
  have b := hE Y 0
  have c := hE (-X) 0
  have d := hE (-Y) 0
  have h2 := ((((((a.mul_const X).fun_mul b).fun_add (a.fun_mul (b.mul_const Y))).fun_mul c).fun_add
    ((a.fun_mul b).fun_mul (c.mul_const (-X)))).fun_mul d).fun_add
    (((a.fun_mul b).fun_mul c).fun_mul (d.mul_const (-Y)))
  rw [h2.deriv]
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
  rw [two_smul]
  noncomm_ring
