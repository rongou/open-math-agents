import OMAStatements.S_arxiv_2104_15128
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  set P := OMA.S_arxiv_2104_15128.normPolynomial b T N with hP
  have hev : ∀ r : A, P.eval r = (Matrix.of fun i j =>
      r * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j).det := by
    intro r
    rw [hP, OMA.S_arxiv_2104_15128.normPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    ring
  have h1 := congrArg (Polynomial.eval (-4)) (Polynomial.X_mul_divX_add P)
  simp only [eval_add, eval_mul, eval_X, eval_C] at h1
  rw [Polynomial.coeff_zero_eq_eval_zero, hev, hev] at h1
  have h2 : Algebra.norm A T ^ 2 = (Matrix.of fun i j =>
      0 * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j).det := by
    rw [← map_pow, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    simp
  have h3 : Algebra.leftMulMatrix b (T ^ 2 - 4 * N) = Matrix.of fun i j =>
      (-4) * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j := by
    ext i j
    have : (4 : B) * N = (4 : A) • N := by simp only [Algebra.smul_def, map_ofNat]
    rw [this, map_sub, map_smul]
    simp
    ring
  rw [Algebra.norm_eq_matrix_det b (T ^ 2 - 4 * N), h3, h2]
  linear_combination h1
