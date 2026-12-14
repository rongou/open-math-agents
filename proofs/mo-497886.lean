import OMAStatements.S_mo_497886
open Real OMA.S_mo_497886

theorem OMA.solution : type_of% @OMA.S_mo_497886.main := by
  refine ⟨fun i j => ?_, fun a => ⟨!![1,0,0; 0,cos a,-sin a; 0,sin a,cos a], fun i x => by fin_cases i <;> simp [Fin.sum_univ_succ,h,cos_add,sin_add] <;> ring⟩, fun H => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [avg, h] <;> ring_nf <;> simp [integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁, mul_comm (cos _) (sin _), mul_assoc] <;> field_simp <;> simp [mul_comm π, sin_two_pi]
  · have q := H ![-1,-1,1] (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.prod_univ_succ]) 0 0 0
    norm_num [T,avg,h,Real.pi_ne_zero] at q
