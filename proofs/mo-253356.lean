import OMAStatements.S_mo_253356

open OMA.S_mo_253356
open Matrix

private theorem real_obstruction (a b c d e f : ℝ)
    (h₁ : a * -a - b * c = 1)
    (h₂ : d * -d - e * f = 1)
    (h₃ : a * d + b * f + (c * e + -a * -d) = 0) : False := by
  have hb : b * c = -(1 + a ^ 2) := by nlinarith
  have he : e * f = -(1 + d ^ 2) := by nlinarith
  have hs : b * f + c * e = -2 * a * d := by linarith only [show -a * -d = a * d by ring, h₃]
  have hh : (b * f - c * e) ^ 2 = -4 * (1 + a ^ 2 + d ^ 2) := by
    calc
      _ = (b * f + c * e) ^ 2 - 4 * ((b * c) * (e * f)) := by ring
      _ = _ := by rw [hs, hb, he]; ring
  nlinarith [sq_nonneg (b * f - c * e), sq_nonneg a, sq_nonneg d]

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  intro R hR
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have ha : A.det = 1 := by simp [A, Matrix.det_fin_two_of, Complex.I_mul_I]
  have hb : B.det = 1 := by simp [B, Matrix.det_fin_two_of]
  have ta : A.trace = 0 := by simp [A, Matrix.trace_fin_two_of]
  have tb : B.trace = 0 := by simp [B, Matrix.trace_fin_two_of]
  have tab : (A * B).trace = 0 := by
    simp [A, B, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, B, ha, hb, ta ▸ R.zero_mem, tb ▸ R.zero_mem, tab ▸ R.zero_mem, ?_⟩
  rintro ⟨P, hx, hy⟩
  let U : Matrix (Fin 2) (Fin 2) ℂ := P
  let V : Matrix (Fin 2) (Fin 2) ℂ := (P⁻¹ : GL (Fin 2) ℂ)
  have huv : U * V = 1 := Units.mul_inv P
  have hvu : V * U = 1 := Units.inv_mul P
  let X := U * A * V
  let Y := U * B * V
  have xreal (i j : Fin 2) : (X i j).im = 0 := hR _ (hx i j)
  have yreal (i j : Fin 2) : (Y i j).im = 0 := hR _ (hy i j)
  have ht (M : Matrix (Fin 2) (Fin 2) ℂ) : (U * M * V).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, hvu, one_mul]
  have hd (M : Matrix (Fin 2) (Fin 2) ℂ) : (U * M * V).det = M.det := by
    rw [Matrix.det_mul_right_comm, huv, one_mul]
  have hxy : X * Y = U * (A * B) * V := by
    dsimp [X, Y]
    calc
      U * A * V * (U * B * V) = U * A * (V * U) * B * V := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hvu, mul_one, Matrix.mul_assoc]
  have tx : X.trace = 0 := (ht A).trans ta
  have ty : Y.trace = 0 := (ht B).trans tb
  have dx : X.det = 1 := (hd A).trans ha
  have dy : Y.det = 1 := (hd B).trans hb
  have txy : (X * Y).trace = 0 := by rw [hxy, ht, tab]
  rw [Matrix.trace_fin_two] at tx ty
  rw [Matrix.det_fin_two] at dx dy
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at txy
  have rx := congrArg Complex.re tx
  have ry := congrArg Complex.re ty
  simp only [Complex.add_re, Complex.zero_re] at rx ry
  have rx' : (X 1 1).re = -(X 0 0).re := by linarith
  have ry' : (Y 1 1).re = -(Y 0 0).re := by linarith
  have dxx := congrArg Complex.re dx
  have dyy := congrArg Complex.re dy
  have txyy := congrArg Complex.re txy
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
    xreal, yreal, zero_mul, sub_zero, rx', ry'] at dxx dyy txyy
  exact real_obstruction _ _ _ _ _ _ dxx dyy txyy
