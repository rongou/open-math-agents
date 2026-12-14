import OMAStatements.S_mo_479612
import Mathlib
open OMA.S_mo_479612 Matrix
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_479612.main := by
  intro A h t
  have hd := congrArg Matrix.det h
  rw [det_mul, det_transpose, det_one] at hd
  have casesD : A.det = 1 ∨ A.det = -1 := by apply eq_or_eq_neg_of_sq_eq_sq; nlinarith
  have tr1 : (OMA.S_mo_479612.liftM A).trace = A.trace + 1 := by simp [OMA.S_mo_479612.liftM, trace, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc]
  have tr2 : (OMA.S_mo_479612.liftM A * OMA.S_mo_479612.liftM A).trace = A.trace^2 - 2*A.det + 1 := by simp [OMA.S_mo_479612.liftM, trace, mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, det_fin_two]; ring
  have hz (he : A.det = -1) : A.trace = 0 := by
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    have h2 := congrFun (congrFun h 0) 1
    simp [mul_apply, Fin.sum_univ_two] at h0 h1 h2
    rw [det_fin_two] at he
    simp [trace, Fin.sum_univ_two]
    nlinarith [sq_nonneg (A 0 1 - A 1 0)]
  rcases casesD with he|he
  · cases t <;> simp [char1,char2,expansion,spin,tr1,tr2,he,List.zipIdx,freq] <;> ring_nf <;> simp
  · have ht := hz he
    cases t <;> norm_num [char1,char2,expansion,spin,tr1,tr2,he,ht,List.zipIdx]
