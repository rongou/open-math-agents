import OMAStatements.S_mo_377575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377575.main := by
  rintro ⟨Q, U, hQ, hU, hM⟩
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  have hMQ : (!![2 * Complex.I, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * Q = Q * U := by
    rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
  have hU10 : U 1 0 = 0 := hU 1 0 (by decide)
  have e0 := congrFun (congrFun hMQ 0) 0
  have e1 := congrFun (congrFun hMQ 1) 0
  have e2 := congrFun (congrFun hQ' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, hU10] at e0 e1 e2
  set a := Q 0 0
  set c := Q 1 0
  set l := U 0 0
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    rw [e1, h0] at e2
    norm_num at e2
  have h2' : 2 * Complex.I * (c * l) + c = c * l * l := by
    rw [← e1]; linear_combination e0
  have hsq : (l - Complex.I) ^ 2 = 0 := by
    apply mul_left_cancel₀ hc
    linear_combination (-1) * h2' + c * hI
  have hl : l = Complex.I := sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hsq)
  have h4' : (c * Complex.I) ^ 2 + c ^ 2 = 1 := by
    rw [← hl, ← e1]; linear_combination e2
  have : (1 : ℂ) = 0 := by linear_combination -h4' + c ^ 2 * hI
  exact one_ne_zero this
