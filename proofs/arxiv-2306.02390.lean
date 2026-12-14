import OMAStatements.S_arxiv_2306_02390

-- Proof against a statement another account has sent (pull request 136692); not merged yet.

open OMA.S_arxiv_2306_02390

set_option maxHeartbeats 4000000 in
lemma OMA.arx230602390_det (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : (ybar F).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ybar, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add]
  repeat (rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_succ, Fin.succAbove])
  all_goals (try simp [h2])
  all_goals (try field_simp)
  all_goals (try simp [h2])
  all_goals (try ring_nf)
  all_goals (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma OMA.arx230602390_x2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    xbar F a ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

set_option maxHeartbeats 4000000 in
lemma OMA.arx230602390_y3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals (try simp [h2])
  all_goals (try field_simp)
  all_goals (try simp [h2])
  all_goals (try ring_nf)
  all_goals (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma OMA.arx230602390_xj (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

set_option maxHeartbeats 4000000 in
lemma OMA.arx230602390_yj (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, J, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals (try simp [h2])
  all_goals (try field_simp)
  all_goals (try simp [h2])
  all_goals (try ring_nf)
  all_goals (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma OMA.arx230602390_tr (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [xbar, ybar, Matrix.trace, Fin.sum_univ_succ]
  try field_simp
  try ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨OMA.arx230602390_x2 F h2 a ha, OMA.arx230602390_y3 F h2, OMA.arx230602390_det F h2,
    OMA.arx230602390_xj F h2 a ha, OMA.arx230602390_yj F h2, OMA.arx230602390_tr F h2 a ha⟩
